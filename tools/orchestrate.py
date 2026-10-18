#!/usr/bin/env python3
"""Control the local proof scheduler. No GUI, account switch, or remote push."""
import argparse,json,os,plistlib,subprocess,sys,time
from pathlib import Path
from proof_orchestrator.core import Engine,atomic,run_job,now

def status_summary(state):
    """Human-readable status without dumping large proof receipts or CLI logs."""
    rows=[f"Scheduler: {'enabled' if state.get('enabled') else 'paused'}",
          f"Active jobs: {len(state.get('jobs',{}))}; accepted milestones: {len(state.get('milestones',[]))}",
          'Original Poincare theorem complete: false', 'Workers:']
    for name,worker in state.get('workers',{}).items():
        rows.append(f"  {name}: {worker.get('status','UNKNOWN')} — {worker.get('reason','')}")
    for job in state.get('jobs',{}).values():
        rows.append(f"  {job.get('worker_slot',job.get('agent','?'))}: {job.get('task','?')} ({job.get('kind','?')})")
    rows.append('Tasks:')
    for ident,task in state.get('tasks',{}).items():
        rows.append(f"  {ident}: {task.get('state','UNKNOWN')} ({task.get('owner','?')})")
    reports=[r for r in state.get('human_reports',[]) if r.get('status')=='OPEN']
    rows.append(f'Open human escalation reports: {len(reports)}')
    rows.extend(f"  {r.get('category','?')}: {r.get('subject','')}" for r in reports)
    rows.append('Details: coord/STATUS.md; use status --json for the full machine registry.')
    return '\n'.join(rows)

def main():
    p=argparse.ArgumentParser();p.add_argument('--config',default=str(Path(__file__).resolve().parents[1]/'coord/orchestrator/config.json'))
    sub=p.add_subparsers(dest='command',required=True)
    for c in ['tick','init','probe','enable','pause','install','uninstall']: sub.add_parser(c)
    s=sub.add_parser('status');s.add_argument('--json',action='store_true',dest='full_json')
    s=sub.add_parser('run-job');s.add_argument('job')
    s=sub.add_parser('register');s.add_argument('file')
    s=sub.add_parser('model-ok');s.add_argument('agent',choices=['codex','claude']);s.add_argument('receipt')
    s=sub.add_parser('desktop-claim');s.add_argument('--agent',default='claude',choices=['claude'])
    s=sub.add_parser('desktop-complete');s.add_argument('job');s.add_argument('answer')
    a=p.parse_args();e=Engine(a.config)
    if a.command=='run-job': run_job(e,a.job);return
    if a.command=='status':
        print(json.dumps(e.state,ensure_ascii=False,indent=2) if a.full_json else status_summary(e.state));return
    if a.command=='pause':
        # Durable stop intent even if a kernel check currently owns the scheduler lock.
        (e.runtime/'pause-request').write_text(now()+'\n')
    if a.command in {'install','uninstall'}:
        label='local.freedman4d.proof-orchestrator';pl=Path.home()/'Library/LaunchAgents'/f'{label}.plist'
        target=f'gui/{os.getuid()}'
        if a.command=='uninstall':
            subprocess.run(['launchctl','bootout',target,str(pl)],check=False)
            print('Service unloaded; files and active worker evidence retained. Use pause first for a drain.');return
        pl.parent.mkdir(parents=True,exist_ok=True)
        data={'Label':label,'ProgramArguments':[sys.executable,str(Path(__file__).resolve()),'--config',str(e.config_path),'tick'],
              'WorkingDirectory':str(e.root),'StartInterval':60,'RunAtLoad':True,
              'WatchPaths':[str(e.common/'refs/heads'),str(e.root/'coord/orchestrator/inbox')],
              'StandardOutPath':str(e.runtime/'launchd.stdout.log'),'StandardErrorPath':str(e.runtime/'launchd.stderr.log'),
              'ProcessType':'Background','LowPriorityIO':True,'Nice':10,
              'EnvironmentVariables':{'PATH':'/Users/zeng/.npm-global/bin:/usr/bin:/bin:/usr/sbin:/sbin'}}
        if pl.exists() and plistlib.loads(pl.read_bytes())!=data:
            raise RuntimeError('Existing service differs; preserve it and inspect before replacement')
        pl.write_bytes(plistlib.dumps(data))
        subprocess.run(['launchctl','bootstrap',target,str(pl)],check=True)
        print(str(pl));return
    with e.lock():
        if a.command=='init':
            tasks=json.loads((e.root/'coord/orchestrator/bootstrap-tasks.json').read_text())
            if isinstance(tasks,dict): tasks=tasks['tasks']
            for t in tasks:
                if t['id'] not in e.state['tasks']: e.add_task(t)
            e.probe();e.save()
        elif a.command=='probe': e.probe();e.save()
        elif a.command=='register':
            e.add_task(json.loads(Path(a.file).read_text()));e.save()
        elif a.command=='model-ok':
            r=json.loads(Path(a.receipt).read_text())
            if r.get('agent')!=a.agent or r.get('status')!='PASS' or r.get('auth_method')!='subscription':
                raise ValueError('A genuine subscription model probe receipt is required')
            if r.get('model')!=e.cfg['agents'][a.agent]['model']: raise ValueError('wrong model receipt')
            # Receipt must bind a real successful CLI transcript, not a label.
            from proof_orchestrator.core import digest
            log=Path(r['transcript_path'])
            if not log.resolve().is_relative_to(e.runtime) or digest(log)!=r['transcript_sha256'] or 'CAPABILITY_OK' not in log.read_text():
                raise ValueError('Unbound capability receipt')
            e.state['workers'][a.agent].update(status='AVAILABLE',reason='Authenticated model probe passed',model_receipt=r)
            e.event('worker_enabled',agent=a.agent);e.save()
        elif a.command=='enable':
            (e.runtime/'pause-request').unlink(missing_ok=True)
            e.state['enabled']=True;e.event('scheduler_enabled');e.save()
        elif a.command=='pause': e.state['enabled']=False;e.event('scheduler_draining');e.save()
        elif a.command=='tick': e.tick()
        elif a.command=='desktop-claim':
            # Explicit external pull transport; never starts or operates Desktop.
            e.preflight()
            if e.cfg.get('desktop_auto_claims_enabled',True) is False:
                print(json.dumps({'status':'NO_TASK','reason':'CLI is the automatic transport; existing Desktop work awaits its own handoff'}));return
            if e.busy('claude'): print(json.dumps({'status':'BUSY'}));return
            if len(e.state['jobs'])>=e.cfg['max_concurrency']: print(json.dumps({'status':'BUSY'}));return
            if not e.claiming_allowed() or not e.quota_ok('claude'): print(json.dumps({'status':'NO_TASK'}));return
            import uuid
            for t in e.state['tasks'].values():
                if not e.task_dispatch_allowed(t): continue
                kind='review' if t['state']=='SUBMITTED' and t['owner']=='codex' else 'proof' if t['state']=='READY' and t['owner']=='claude' else None
                if not kind: continue
                from proof_orchestrator.core import overlaps
                if kind=='proof' and not e.ready(t): continue
                if kind=='proof' and any(j['kind']=='proof' and overlaps(t['allowed_paths'],e.state['tasks'][j['task']]['allowed_paths']) for j in e.state['jobs'].values()): continue
                w=e.prepare_worktree('claude',t,kind);jid=t['id']+'-desktop-'+uuid.uuid4().hex[:10]
                out=e.runtime/'jobs'/jid;out.mkdir(parents=True)
                job={'id':jid,'task':t['id'],'kind':kind,'agent':'claude','cwd':str(w),'out':str(out),
                     'candidate_sha':t.get('candidate_sha'),'created':now(),'deadline':time.time()+e.cfg['worker_timeout_seconds'],
                     'transport':'desktop-pull','lease_token':uuid.uuid4().hex}
                from proof_orchestrator.core import git
                job['start_head']=git(w,'rev-parse','HEAD')
                atomic(out/'job.json',job);(out/'prompt.txt').write_text(e.prompt(t,kind,'claude'))
                e.state['jobs'][jid]=job
                day=now()[:10];d=e.state['daily_calls'].setdefault(day,{});d['claude']=d.get('claude',0)+1
                if kind=='proof':
                    from proof_orchestrator.core import transition
                    transition(t,'CLAIMED','Desktop pull lease');transition(t,'IN_PROGRESS','Desktop worker owns this task')
                e.event('desktop_claim',task=t['id'],job=jid);e.save()
                print(json.dumps({'status':'CLAIMED','job':job,'prompt':str(out/'prompt.txt')}));return
            print(json.dumps({'status':'NO_TASK'}))
        elif a.command=='desktop-complete':
            j=e.state['jobs'].get(a.job)
            if not j or j.get('transport')!='desktop-pull': raise ValueError('No matching external lease')
            r=json.loads(Path(a.answer).read_text())
            if r.pop('lease_token',None)!=j['lease_token']: raise ValueError('Wrong lease token')
            atomic(Path(j['out'])/'result.json',{'exit_code':0,'classification':'success','answer':r,'transport':'desktop-pull'})
            e.complete_jobs();e.save()
if __name__=='__main__':
    try: main()
    except BlockingIOError: print('Scheduler/worker already active; no duplicate work.');sys.exit(0)
