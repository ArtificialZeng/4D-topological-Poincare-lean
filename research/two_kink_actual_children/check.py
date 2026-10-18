from pathlib import Path
import subprocess,os,sys
r=Path(__file__).resolve().parents[2];w=Path(__file__).resolve().parent
env=os.environ.copy();env['LEAN_PATH']=':'.join(map(str,[w,r/'research/two_kink_based_tube_generators/evidence/objects',r/'research/two_kink_fundamental_group/evidence/objects',r/'research/two_kink_tube_generators/evidence/objects']))
for n in sys.argv[1:]:
 p=subprocess.run([str(r/'toolchains/lean-4.35.0-darwin_aarch64/bin/lake'),'env','lean','--root='+str(w),'-o',str(w/(n+'.olean')),str(w/(n+'.lean'))],cwd=r/'stable435/formal',env=env,capture_output=True,text=True)
 s=p.stdout+p.stderr;(w/(n+'-check.log')).write_text(s);print(n,p.returncode,s,flush=True)
 if p.returncode:sys.exit(p.returncode)
