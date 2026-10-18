from pathlib import Path
import subprocess,os,json,time,hashlib
ROOT=Path(__file__).resolve().parents[2];W=ROOT/'research/mathlib_first_pr';repo=ROOT/'research/mathlib_upstream';tools=ROOT/'toolchains/lean-4.36.0-rc1-darwin_aarch64/bin'
env=os.environ.copy();env['PATH']=str(tools)+os.pathsep+env['PATH'];records=[]
def run(name,args):
 cmd=[str(tools/'lake'),'env']+args;st=time.time();p=subprocess.run(cmd,cwd=repo,env=env,capture_output=True,text=True);log=p.stdout+p.stderr;(W/(name+'.log')).write_text(log);d=dict(stage=name,command=cmd,exit_code=p.returncode,diagnostic_bytes=len(log.encode()),seconds=time.time()-st);records.append(d);(W/'checks.json').write_text(json.dumps(records,indent=2)+'\n');print(name,p.returncode,len(log.encode()),flush=True)
 if p.returncode:print(log,flush=True);raise SystemExit(p.returncode)
 return log
src='Mathlib/Analysis/Normed/Module/FiniteDimension.lean';out=repo/'.lake/build/lib/lean/Mathlib/Analysis/Normed/Module/FiniteDimension.olean'
run('standard-linters',['lean','-DautoImplicit=false','-DmaxSynthPendingDepth=3','-Dlinter.mathlibStandardSet=true','-Dlinter.style.header=true',src,'-o',str(out)])
run('smoke',['lean',str(W/'Smoke.lean')])
run('style',['lean','--run','scripts/lint-style.lean','Mathlib.Analysis.Normed.Module.FiniteDimension'])
