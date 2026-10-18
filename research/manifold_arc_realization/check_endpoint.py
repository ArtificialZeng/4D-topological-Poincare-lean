from pathlib import Path
import os,json,subprocess,sys
ROOT=Path(__file__).resolve().parents[2];S=Path(__file__).resolve().parent
cache=ROOT/'stable435/differential-geometry/.lake/build/lib/lean'
obj=S/'reference_objects'
for src in (cache/'DifferentialGeometry').rglob('*.olean'):
 dst=obj/src.relative_to(cache)
 if (S/'compat'/src.relative_to(cache).with_suffix('.lean')).exists():continue
 dst.parent.mkdir(parents=True,exist_ok=True)
 if not dst.exists():
  if dst.is_symlink():dst.unlink()
  dst.symlink_to(src)
p=S/sys.argv[1];env=os.environ.copy();env.update(json.loads((S/'development-environment.json').read_text()))
env['LEAN_PATH']=':'.join([str(S),str(ROOT/'research/ordinary_endpoint_source'),str(ROOT/'research/clean_arc_realization/evidence-current/objects'),str(ROOT/'research/clean_arc_realization'),str(ROOT/'research/core_reembedding'),str(ROOT/'research/core_whitney_framing'),str(ROOT/'research/core_normal_immersion_atlas'),str(ROOT/'research/core_complement_meridians'),env['LEAN_PATH']])
log=p.with_suffix('.check.log')
with log.open('w') as f:r=subprocess.run([str(ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'),'--root='+str(S),'-o',str(p.with_suffix('.olean')),str(p)],cwd=ROOT/'stable435/formal',env=env,stdout=f,stderr=subprocess.STDOUT)
print('exit',r.returncode);print(log.read_text());raise SystemExit(r.returncode)
