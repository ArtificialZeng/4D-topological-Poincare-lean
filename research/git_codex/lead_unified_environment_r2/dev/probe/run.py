#!/usr/bin/env python3
"""Scope-local Lean 4.35.0 probe runner; 240 s / 8 GiB; archived evidence."""
import argparse,datetime,hashlib,json,os,signal,subprocess,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def main():
 parser=argparse.ArgumentParser();parser.add_argument('source');parser.add_argument('--environment',default=str(ROOT/'environment/unified_r2.json'));a=parser.parse_args()
 src=Path(a.source).resolve();src.relative_to(ROOT)
 cfgpath=Path(a.environment).resolve();cfgpath.relative_to(ROOT);cfg=json.loads(cfgpath.read_text())
 assert 'lean-4.35.0-darwin_aarch64/bin/lean' in cfg['lean']
 runs=ROOT/'dev/probe/runs';runs.mkdir(parents=True,exist_ok=True)
 n=1
 while (runs/f'{n:03d}-{src.stem}').exists():n+=1
 d=runs/f'{n:03d}-{src.stem}';d.mkdir();(d/'source.lean.txt').write_bytes(src.read_bytes());(d/'environment.json').write_bytes(cfgpath.read_bytes())
 cmd=[cfg['lean'],'-DautoImplicit=false','-DmaxHeartbeats=8000000',str(src)]
 env=dict(os.environ,LEAN_PATH=cfg['LEAN_PATH'],TMPDIR=str(ROOT/'tmp'))
 (ROOT/'tmp').mkdir(exist_ok=True)
 for k in ['LEAN_SYSROOT','LEAN_SRC_PATH']:env.pop(k,None)
 start=time.monotonic();peak=0;killed=None
 with (d/'log.txt').open('w') as f:
  p=subprocess.Popen(cmd,cwd=ROOT,env=env,stdout=f,stderr=subprocess.STDOUT,start_new_session=True)
  while p.poll() is None:
   try:rss=int(subprocess.run(['ps','-o','rss=','-p',str(p.pid)],capture_output=True,text=True).stdout.strip() or 0)
   except Exception:rss=0
   peak=max(peak,rss)
   if rss>8*1048576:killed='RSS'
   elif time.monotonic()-start>240:killed='TIME'
   if killed:
    os.killpg(p.pid,signal.SIGTERM)
    try:p.wait(timeout=3)
    except subprocess.TimeoutExpired:os.killpg(p.pid,signal.SIGKILL)
    break
   time.sleep(0.25)
  code=p.wait()
 receipt={'command':cmd,'source':str(src),'source_sha256':sha(src),'source_snapshot':str(d/'source.lean.txt'),'environment':str(cfgpath),'environment_sha256':sha(d/'environment.json'),'exit_code':code if not killed else 124,'watchdog_kill':killed,'peak_rss_kb':peak,'elapsed_seconds':round(time.monotonic()-start,3),'finished_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'log':str(d/'log.txt'),'log_sha256':sha(d/'log.txt')}
 (d/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps({'exit_code':receipt['exit_code'],'peak_rss_kb':peak,'elapsed_seconds':receipt['elapsed_seconds'],'receipt':str(d/'receipt.json')}))
 return 0 if receipt['exit_code']==0 else 1
if __name__=='__main__':raise SystemExit(main())
