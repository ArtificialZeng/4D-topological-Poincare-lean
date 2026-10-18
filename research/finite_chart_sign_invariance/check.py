from pathlib import Path
import os, subprocess, sys
work=Path(__file__).resolve().parent
root=work.parents[1];project=root/'stable435/formal';tool=root/'toolchains/lean-4.35.0-darwin_aarch64/bin'
env=os.environ.copy();env['PATH']=str(tool)+':'+env['PATH']
base=subprocess.check_output([str(tool/'lake'),'env','printenv','LEAN_PATH'],cwd=project,env=env,text=True).strip()
env['LEAN_PATH']=':'.join([str(work),str(root/'research/finite_orientation_transitions/evidence/objects'),str(root/'research/finite_signed_count/objects'),base])
for name in sys.argv[1:]:
 p=work/(name+'.lean');q=subprocess.run([str(tool/'lean'),'--root='+str(work),str(p),'-o',str(p.with_suffix('.olean'))],cwd=project,env=env,text=True,capture_output=True)
 (work/(name+'-check.log')).write_text(q.stdout+q.stderr);print(name,q.returncode);print(q.stdout+q.stderr)
 if q.returncode:raise SystemExit(q.returncode)
