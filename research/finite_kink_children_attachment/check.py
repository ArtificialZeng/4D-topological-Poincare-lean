from pathlib import Path
import os,subprocess,sys
w=Path(__file__).resolve().parent;r=w.parents[1];tool=r/'toolchains/lean-4.35.0-darwin_aarch64/bin';proj=r/'stable435/formal'
e=os.environ.copy();e['PATH']=str(tool)+':'+e['PATH'];base=subprocess.check_output([str(tool/'lake'),'env','printenv','LEAN_PATH'],cwd=proj,env=e,text=True).strip()
e['LEAN_PATH']=':'.join([str(w/'objects'),str(r/'research/finite_kink_generator_tubes_peer_review/objects'),str(r/'research/finite_kink_tube_generators_peer_review/objects'),base])
for name in sys.argv[1:]:
 f=w/(name+'.lean');q=subprocess.run([str(tool/'lean'),'--root='+str(w),str(f),'-o',str(w/'objects'/(name+'.olean'))],cwd=proj,env=e);print(name,q.returncode,flush=True)
 if q.returncode:raise SystemExit(q.returncode)
