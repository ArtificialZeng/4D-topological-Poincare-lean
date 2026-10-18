from pathlib import Path
import os,subprocess,json
w=Path(__file__).resolve().parent
root=w.parents[1];project=root/'stable435/formal';tool=root/'toolchains/lean-4.35.0-darwin_aarch64/bin'
env=os.environ.copy();env['PATH']=str(tool)+':'+env['PATH']
base=subprocess.check_output([str(tool/'lake'),'env','printenv','LEAN_PATH'],cwd=project,env=env,text=True).strip()
env['LEAN_PATH']=str(w)+':'+base
name=os.environ.get('CHECK_MODULE','PeriodicTubeSideHalfSpace')
cmd=[str(tool/'lean'),'--root='+str(w),str(w/(name+'.lean')),'-o',str(w/(name+'.olean'))]
p=subprocess.run(cmd,cwd=project,env=env,capture_output=True,text=True)
(w/(name+'-direct.log')).write_text(p.stdout+p.stderr)
(w/(name+'-direct.json')).write_text(json.dumps({'command':cmd,'exit_code':p.returncode,'LEAN_PATH':env['LEAN_PATH']},indent=2)+'\n')
print(p.stdout+p.stderr,flush=True)
raise SystemExit(p.returncode)
