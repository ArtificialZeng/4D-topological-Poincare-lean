from pathlib import Path
import os,subprocess,sys
w=Path(__file__).resolve().parent;r=w.parents[1];p=r/'stable435/formal';t=r/'toolchains/lean-4.35.0-darwin_aarch64/bin';e=os.environ.copy();e['PATH']=str(t)+':'+e['PATH'];base=subprocess.check_output([str(t/'lake'),'env','printenv','LEAN_PATH'],cwd=p,env=e,text=True).strip()
e['LEAN_PATH']=':'.join(map(str,[w,r/'research/finite_normal_germs/objects',r/'research/finite_normal_push_off/objects']))+':'+base
for name in sys.argv[1:]:
 q=subprocess.run([str(t/'lean'),'--root='+str(w),str(w/(name+'.lean')),'-o',str(w/(name+'.olean'))],cwd=p,env=e,text=True,capture_output=True);log=q.stdout+q.stderr;(w/(name+'-check.log')).write_text(log);print(name,q.returncode,flush=True);print(log,flush=True)
 if q.returncode:raise SystemExit(q.returncode)
