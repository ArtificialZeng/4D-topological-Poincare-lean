from pathlib import Path
import json,subprocess,os,hashlib,time,shutil,sys,difflib
p=Path(__file__).resolve().parent;e=json.loads((p/'environment.json').read_text());base=Path(e['reference_source_root'])
# Lean resolves a namespace from its first object-root directory. Build a
# read-only leaf-link overlay for already verified reference objects, then
# replace only this task's three missing direct reference modules by fresh
# locally compiled objects. This never writes through links or changes oldbanks.
bank=p/'dependency_objects'
for root in e['LEAN_PATH'].split(':')[2:]:
 srcroot=Path(root)/'DifferentialGeometry'
 if not srcroot.is_dir():continue
 for d,ds,fs in os.walk(srcroot,followlinks=True):
  for f in fs:
   if not f.endswith(('.olean','.ilean','.olean.private','.olean.server')):continue
   x=Path(d)/f;y=bank/'DifferentialGeometry'/x.relative_to(srcroot)
   if y.exists() or y.is_symlink():continue
   y.parent.mkdir(parents=True,exist_ok=True);y.symlink_to(x)
for m in (sys.argv[1:] or e['missing_direct_dependency_order']):
 rel=Path(m.replace('.','/')+'.lean');src=base/rel;copy=p/'dependency_sources'/rel;out=p/'dependency_objects'/rel.with_suffix('.olean');copy.parent.mkdir(parents=True,exist_ok=True);out.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(src,copy)
 if m.endswith('CellAttachmentFundamentalGroup'):
  old=copy.read_text();new=old.replace('(F.mapIso α).conj (F.map g) = F.map (α.conj g)','(F.mapIso α).conj (F.mapEnd _ g) = F.mapEnd _ (α.conj g)')
  new=new.replace('  exact (F.map_conj α g).symm','  apply CategoryTheory.End.ext\n  exact (F.map_conj α g).symm')
  assert new!=old
  copy.write_text(new)
  (p/'reference-lean435-compat.patch').write_text(''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile=str(src),tofile=str(copy.relative_to(p)))))
 if out.is_symlink():out.unlink()
 cmd=[e['lean'],'--root='+str(p/'dependency_sources'),str(copy),'-o',str(out)]
 t=time.monotonic();r=subprocess.run(cmd,cwd=p,env=dict(os.environ,LEAN_PATH=e['LEAN_PATH']),capture_output=True,text=True)
 stem=p/'build'/('reference-'+m.split('.')[-1]);stem.parent.mkdir(exist_ok=True)
 stem.with_suffix('.txt').write_text(r.stdout+r.stderr);stem.with_suffix('.json').write_text(json.dumps({'module':m,'original_source':str(src),'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'copied_source':str(copy.relative_to(p)),'copy_sha256':hashlib.sha256(copy.read_bytes()).hexdigest(),'command':cmd,'exit_code':r.returncode,'seconds':time.monotonic()-t},indent=2)+'\n')
 print(m,'EXIT',r.returncode,flush=True);print(r.stdout+r.stderr,flush=True)
 if r.returncode:raise SystemExit(r.returncode)
