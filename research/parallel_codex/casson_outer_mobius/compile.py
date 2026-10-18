from pathlib import Path
import os,json,subprocess
w=Path(__file__).resolve().parent
root=w.parents[2]
cfg=json.loads((w.with_name('casson_whole_cover_peer_review')/'evidence/environment.json').read_text())
env=os.environ.copy()
env['LEAN_PATH']=cfg['LEAN_PATH']
src=w.with_name('casson_normal_product')/'OuterMobius.lean'
tool=root/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
r=subprocess.run([str(tool),'--root='+str(src.parent),str(src),'-o',str(w/'OuterMobius.olean')],env=env,text=True,capture_output=True)
log=r.stdout+r.stderr
(w/'direct.log').write_text(log)
print(log,end='')
print('exit',r.returncode)
raise SystemExit(r.returncode)
