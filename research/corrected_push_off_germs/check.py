from pathlib import Path
import os,subprocess,sys
r=Path(__file__).resolve().parents[2];w=Path(__file__).resolve().parent
paths=[w]+[r/'research'/n for n in ['normal_section_local_indices','normal_section_zeros','normal_section_construction','corrected_plumbing_push_off','variable_plumbing_push_off','global_push_off_coordinates','plumbing_push_off_local_signs','global_plumbing_push_off']]
env=os.environ.copy();env['LEAN_PATH']=':'.join(map(str,paths))
for n in sys.argv[1:]:
 p=subprocess.run([str(r/'toolchains/lean-4.35.0-darwin_aarch64/bin/lake'),'env','lean','--root='+str(w),'-o',str(w/(n+'.olean')),str(w/(n+'.lean'))],cwd=r/'stable435/formal',env=env,capture_output=True,text=True)
 s=p.stdout+p.stderr;(w/(n+'-check.log')).write_text(s);print(n,p.returncode,s,flush=True)
 if p.returncode:sys.exit(p.returncode)
