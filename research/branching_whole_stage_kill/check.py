from pathlib import Path
import os,subprocess,sys
w=Path(__file__).resolve().parent;r=w.parents[1];t=r/'toolchains/lean-4.35.0-darwin_aarch64/bin';p=r/'stable435/formal';e=os.environ.copy();e['PATH']=str(t)+':'+e['PATH'];base=subprocess.check_output([str(t/'lake'),'env','printenv','LEAN_PATH'],cwd=p,env=e,text=True).strip();e['LEAN_PATH']=str(w)+':'+str(r/'research/finite_adjunction_group_generation_consumers')+':'+str(r/'research/finite_adjunction_group_generation')+':'+str(r/'research/finite_span_open_cover')+':'+str(r/'research/span_middle_coordinates')+':'+base
for name in sys.argv[1:]:
 q=subprocess.run([str(t/'lean'),'--root='+str(w),str(w/(name+'.lean')),'-o',str(w/(name+'.olean'))],cwd=p,env=e,text=True,capture_output=True);(w/(name+'-check.log')).write_text(q.stdout+q.stderr);print(name,q.returncode);print(q.stdout+q.stderr)
 if q.returncode:sys.exit(q.returncode)
