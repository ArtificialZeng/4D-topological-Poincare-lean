from pathlib import Path
import os,subprocess
work=Path(__file__).resolve().parent;root=work.parents[1];tool=root/'toolchains/lean-4.35.0-darwin_aarch64/bin'
env=os.environ.copy();env['PATH']=str(tool)+':'+env['PATH'];env['LEAN_PATH']=subprocess.check_output([str(tool/'lake'),'env','printenv','LEAN_PATH'],cwd=root/'stable435/formal',env=env,text=True).strip()
p=subprocess.run([str(tool/'lean'),'--root='+str(work),str(work/'TwoSidedCollarGlue.lean'),'-o',str(work/'TwoSidedCollarGlue.olean')],cwd=root/'stable435/formal',env=env,text=True,capture_output=True)
(work/'direct.log').write_text(p.stdout+p.stderr);print(p.stdout+p.stderr);print('EXIT',p.returncode)
