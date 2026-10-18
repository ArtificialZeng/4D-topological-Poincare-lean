from pathlib import Path
import os,re,json,subprocess,hashlib
ROOT=Path(__file__).resolve().parents[2];S=Path(__file__).resolve().parent
OBJ=S/'reference_objects';OBJ.mkdir(exist_ok=True)
raw=(S/'lake-lean-path.txt').read_text().strip()
paths=[str(S)]+[str((ROOT/'stable435/formal'/x).resolve()) if not Path(x).is_absolute() else x for x in raw.split(':')]
env=os.environ.copy();env['LEAN_PATH']=':'.join([str(OBJ)]+paths)
lean=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
# Lean resolves a package root as a whole: mirror existing unchanged objects
# by symlink, rather than creating a sparse package overlay.
cache=ROOT/'stable435/differential-geometry/.lake/build/lib/lean'
for src in (cache/'DifferentialGeometry').rglob('*.olean'):
 dst=OBJ/src.relative_to(cache)
 if (S/'compat'/src.relative_to(cache).with_suffix('.lean')).exists():continue
 dst.parent.mkdir(parents=True,exist_ok=True)
 if not dst.exists():dst.symlink_to(src)
built=[];visiting=set()
def build(m):
 rel=Path(*m.split('.'));o=OBJ/rel.with_suffix('.olean')
 if o.exists():return
 if any((Path(p)/rel.with_suffix('.olean')).exists() for p in paths):return
 if m in visiting:raise RuntimeError('cycle '+m)
 visiting.add(m)
 src=S/'compat'/rel.with_suffix('.lean');srcroot=S/'compat';compat=src.exists()
 if not compat:
  own=S/rel.with_suffix('.lean')
  if own.exists():src=own;srcroot=S
  else:src=ROOT/'stable435/differential-geometry'/rel.with_suffix('.lean');srcroot=ROOT/'stable435/differential-geometry'
 if not src.exists():
  if m.startswith('Mathlib.'):
   log=S/('dependency-'+m.replace('.','_')+'.log')
   with log.open('w') as f:r=subprocess.run([str(ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lake'),'build',m],cwd=ROOT/'stable435/formal',stdout=f,stderr=subprocess.STDOUT)
   if r.returncode:print(log.read_text(),flush=True);raise SystemExit(r.returncode)
   visiting.remove(m);return
  raise RuntimeError('missing source '+m)
 txt=src.read_text()
 deps=[]
 for l in txt.splitlines():
  z=re.match(r'^\s*(?:public\s+)?import\s+(.+)',l)
  if z:deps+=z.group(1).split('--')[0].split()
 for d in deps:build(d)
 o.parent.mkdir(parents=True,exist_ok=True);log=OBJ/rel.with_suffix('.log')
 with log.open('w') as f:r=subprocess.run([str(lean),'-DmaxHeartbeats=2000000','-Dbackward.isDefEq.respectTransparency=false','--root='+str(srcroot),'-o',str(o),str(src)],cwd=ROOT/'stable435/formal',env=env,stdout=f,stderr=subprocess.STDOUT)
 rec={'module':m,'source':str(src.relative_to(ROOT)),'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'exit_code':r.returncode,'log_bytes':log.stat().st_size,'compatibility_copy':compat};built.append(rec)
 (S/'reference-local-exponential-progress.json').write_text(json.dumps(built,indent=2)+'\n')
 print(m,r.returncode,flush=True)
 if r.returncode:print(log.read_text(),flush=True);raise SystemExit(r.returncode)
 visiting.remove(m)
for m in ['DifferentialGeometry.Geometry.Exponential.FiniteMetric','DifferentialGeometry.Geometry.Exponential.FiniteMetric.DerivativeAtZero']:build(m)
(S/'reference-build-local-exponential.json').write_text(json.dumps({'pass':True,'built':built,'olean_search':env['LEAN_PATH']},indent=2)+'\n')
(S/'development-environment.json').write_text(json.dumps({'LEAN_PATH':str(S)+':'+env['LEAN_PATH']},indent=2)+'\n')
