from pathlib import Path
import datetime,json,os,subprocess,sys
base=Path(__file__).resolve().parent.parent
name=sys.argv[1];d=base/name;assert d.is_dir()
cmd=['/Users/zeng/.npm-global/bin/codex','-c','forced_login_method="chatgpt"','-c','model_reasoning_effort="max"','-c','approval_policy="never"','exec','--model','gpt-6.1-sol','--sandbox','workspace-write','--skip-git-repo-check','--json','--color','never','--output-last-message',str(d/'FINAL.txt'),'-']
env=os.environ.copy()
for k in ['OPENAI_API_KEY','CODEX_API_KEY']:env.pop(k,None)
with (d/'events.jsonl').open('w') as out,(d/'stderr.log').open('w') as err,(d/'TASK.md').open() as inp:
 p=subprocess.Popen(cmd,cwd=d,env=env,stdin=inp,stdout=out,stderr=err)
 (d/'process.json').write_text(json.dumps({'pid':p.pid,'command':cmd,'cwd':str(d),'model':'gpt-6.1-sol','reasoning_effort':'max','started_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()},indent=2)+'\n')
 print('started',name,'pid',p.pid,flush=True)
 code=p.wait()
 (d/'exit.json').write_text(json.dumps({'exit_code':code,'finished_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()},indent=2)+'\n')
 print('finished',name,'exit',code,flush=True)
 sys.exit(code)
