from pathlib import Path
import os, subprocess
work=Path(__file__).resolve().parent
root=work.parents[1]
project=root/'stable435/formal'
tool=root/'toolchains/lean-4.35.0-darwin_aarch64/bin'
env=os.environ.copy()
env['PATH']=str(tool)+':'+env['PATH']
base=subprocess.check_output([str(tool/'lake'),'env','printenv','LEAN_PATH'],cwd=project,env=env,text=True).strip()
env['LEAN_PATH']=':'.join([str(work),str(root/'research/finite_normal_germs'),str(root/'research/finite_normal_push_off/objects'),base])
p=work/'FiniteSignedCount.lean'
r=subprocess.run([str(tool/'lean'),'--root='+str(work),str(p),'-o',str(p.with_suffix('.olean'))],cwd=project,env=env,text=True,capture_output=True)
(work/'check.log').write_text(r.stdout+r.stderr)
print(r.stdout+r.stderr)
raise SystemExit(r.returncode)
