from pathlib import Path
import os,subprocess
root=Path(__file__).resolve().parents[2]
work=Path(__file__).resolve().parent
project=root/'stable435/formal'
tool=root/'toolchains/lean-4.35.0-darwin_aarch64/bin'
env=os.environ.copy()
env['PATH']=str(tool)+':'+env['PATH']
env['LEAN_PATH']=subprocess.check_output([str(tool/'lake'),'env','printenv','LEAN_PATH'],cwd=project,env=env,text=True).strip()
env['LEAN_PATH']=str(root/'research/global_plumbing_push_off/objects')+':'+str(root/'research/plumbing_push_off_local_signs')+':'+env['LEAN_PATH']
p=work/'GlobalPushOffCoordinates.lean'
r=subprocess.run([str(tool/'lean'),'--root='+str(work),str(p),'-o',str(work/'GlobalPushOffCoordinates.olean')],cwd=project,env=env,capture_output=True,text=True)
(work/'check.log').write_text(r.stdout+r.stderr)
print(r.stdout+r.stderr)
raise SystemExit(r.returncode)
