#!/usr/bin/env python3
"""Sweep the frozen accepted roots only through the scope-local probe runner."""
import concurrent.futures,json,subprocess,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parent

def prepare():
 inv=json.loads((ROOT/'inventory_r2.json').read_text());walk=(ROOT/'walk.lean').read_text();jobs=[]
 for g in inv['gates']:
  roots=[r['root'] for r in inv['records'] if g['gate'] in r['gates']]
  p=ROOT/'dev/probe'/('Sweep'+g['gate']+'.lean')
  text='\n'.join('import '+m for m in g['imports'] if m!='Lean')+'\n'+walk+'\nrun_cmd ClosureSweep.checkRoots #[\n'+',\n'.join('  `'+r for r in roots)+'\n]\n'
  p.write_text(text);jobs.append({'gate':g['gate'],'source':str(p),'roots':roots})
 return inv,jobs

def run_job(j):
 p=subprocess.run(['python3',str(ROOT/'dev/probe/run.py'),j['source']],cwd=ROOT,capture_output=True,text=True)
 try:
  meta=json.loads(p.stdout.strip().splitlines()[-1]);receipt=json.loads(Path(meta['receipt']).read_text());log=Path(receipt['log']).read_text()
 except Exception:
  return dict(j,runner_error=(p.stdout+p.stderr)[-3000:])
 results=[]
 for line in log.splitlines():
  try:r=json.loads(line)
  except Exception:continue
  if isinstance(r,dict) and 'root' in r:results.append(r)
 row=dict(j,receipt=meta['receipt'],exit_code=receipt['exit_code'],results=results,diagnostic=log[-4000:] if receipt['exit_code'] else '')
 (ROOT/'build/sweep'/('result-'+j['gate']+'.json')).write_text(json.dumps(row,indent=2)+'\n')
 print(j['gate'],'exit',receipt['exit_code'],'roots',len(results),'PASS',sum(r['status']=='PASS' for r in results),'FAIL',sum(r['status']=='FAIL' for r in results),flush=True)
 return row

def main():
 inv,jobs=prepare();data=ROOT/'build/sweep';data.mkdir(parents=True,exist_ok=True)
 requested=set(sys.argv[1:]);jobs=[j for j in jobs if not requested or j['gate'] in requested]
 with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:rows=list(pool.map(run_job,jobs))
 (data/'latest-batch.json').write_text(json.dumps(rows,indent=2)+'\n')
 with (ROOT/'HANDOFF.md').open('a') as f:f.write('\nSweep step: '+str(len(rows))+' gate batches archived under build/sweep. Results and any import failures require report aggregation. Rebuilds remain 0.\n')
if __name__=='__main__':main()
