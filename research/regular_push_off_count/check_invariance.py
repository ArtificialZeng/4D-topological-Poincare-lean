from pathlib import Path
import os,subprocess
root=Path(__file__).resolve().parents[2]
work=Path(__file__).resolve().parent
project=root/'stable435/formal'
tool=root/'toolchains/lean-4.35.0-darwin_aarch64/bin'
env=os.environ.copy()
env['PATH']=str(tool)+':'+env['PATH']
base=subprocess.check_output([str(tool/'lake'),'env','printenv','LEAN_PATH'],cwd=project,env=env,text=True).strip()
prefix=[work]+[root/'research'/p for p in ['regular_normal_push_off/objects','normal_frame_index/objects','complex_normal_index/evidence/objects','corrected_normal_index/objects']]
env['LEAN_PATH']=':'.join(map(str,prefix))+':'+base
source=work/'RegularPushOffInvariance.lean'
command=[str(tool/'lean'),'--root='+str(work),str(source),'-o',str(work/'RegularPushOffInvariance.olean')]
result=subprocess.run(command,cwd=project,env=env,text=True,capture_output=True)
log=result.stdout+result.stderr
(work/'check_invariance.log').write_text(log)
print(log)
raise SystemExit(result.returncode)
