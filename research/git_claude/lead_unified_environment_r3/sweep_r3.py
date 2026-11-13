#!/usr/bin/env python3
"""Item 4: sweep every ACCEPT/EXPECT_OK/ROOT_OK root of lead_accept/*/build/*.log that resolves in unified_r3.
A log batch is resolvable iff every import of its source snapshot is a module of unified_r3 (module_selections_r3.json).
Each batch = one probe: the snapshot's imports + walk.lean (unchanged) + checkRoots on the roots that the environment contains."""
import concurrent.futures,glob,json,re,subprocess,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parent
LA='/Users/zeng/Lean4D-worktrees/claude/research/git_claude/lead_accept'
ENV=ROOT/'environment/unified_r3.json'
def collect():
    sel=json.loads((ROOT/'environment/module_selections_r3.json').read_text()); batches=[]
    for log in sorted(glob.glob(LA+'/*/build/*.log')):
        roots=[]
        for line in open(log,errors='replace'):
            m=re.match(r'^(ACCEPT|EXPECT_OK|ROOT_OK)\t(\S+)',line)
            if m and (m.group(1),m.group(2)) not in roots: roots.append((m.group(1),m.group(2)))
        if not roots: continue
        src=Path(log[:-4]+'.source.lean.txt'); imports=[]
        for line in src.read_text().splitlines():
            m=re.match(r'^import\s+(\S+)',line)
            if m: imports.append(m.group(1))
        missing=[i for i in imports if i!='Lean' and i not in sel]
        gate=Path(log).parent.parent.name; tag=Path(log).stem
        batches.append({'gate':gate,'log':log,'tag':tag,'imports':imports,'missing_imports':missing,'roots':roots})
    return batches
def run(b):
    names=[]; [names.append(r) for _,r in b['roots'] if r not in names]
    walk=(ROOT/'walk.lean').read_text(); p=ROOT/'dev/probe'/('SweepR3_'+re.sub(r'\W','_',b['tag'])+'.lean')
    arr=',\n'.join('  `'+n for n in names)
    text=('\n'.join('import '+m for m in b['imports'] if m!='Lean')+'\n'+walk+
      '\nopen Lean Elab Command in\nrun_cmd do\n  let env ← getEnv\n  let all : Array Name := #[\n'+arr+'\n  ]\n'
      '  for r in all do\n    IO.println s!"RESOLVE\\t{r}\\t{(env.setExporting false).contains r}"\n'
      '  ClosureSweep.checkRoots (all.filter (env.setExporting false).contains)\n')
    p.write_text(text)
    out=subprocess.run(['python3',str(ROOT/'dev/probe/run.py'),str(p),'--environment',str(ENV)],cwd=ROOT,capture_output=True,text=True)
    meta=json.loads(out.stdout.strip().splitlines()[-1]); rec=json.loads(Path(meta['receipt']).read_text()); log=Path(rec['log']).read_text()
    res={};resolve={}
    for line in log.splitlines():
        if line.startswith('RESOLVE\t'): _,n,v=line.split('\t'); resolve[n]=(v=='true')
        else:
            try: r=json.loads(line)
            except Exception: continue
            if isinstance(r,dict) and 'root' in r: res[r['root']]=r
    errs=[l[:300] for l in log.splitlines() if 'error' in l][:5]
    row=dict(b,receipt=meta['receipt'],exit_code=rec['exit_code'],watchdog=rec['watchdog_kill'],resolve=resolve,results=res,errors=errs)
    print(b['tag'],'exit',rec['exit_code'],'roots',len(names),'resolved',sum(resolve.values()),'PASS',sum(r['status']=='PASS' for r in res.values()),'FAIL',sum(r['status']!='PASS' for r in res.values()),flush=True)
    return row
def main():
    batches=collect(); out=ROOT/'build/sweep_r3'; out.mkdir(parents=True,exist_ok=True)
    todo=[b for b in batches if not b['missing_imports']]
    print('logs with roots',len(batches),'resolvable batches',len(todo),flush=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool: rows=list(pool.map(run,todo))
    skipped=[dict(b,skipped='imports not in unified_r3') for b in batches if b['missing_imports']]
    (out/'results.json').write_text(json.dumps({'ran':rows,'skipped':skipped},indent=1)+'\n')
if __name__=='__main__': main()
