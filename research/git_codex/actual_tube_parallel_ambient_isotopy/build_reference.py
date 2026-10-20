from pathlib import Path
import json,subprocess,os,hashlib,time,shutil
p=Path(__file__).resolve().parent
e=json.loads((p/'environment.json').read_text());root=Path(e['reference_source_root'])
plan=json.loads((p/'reference_build_plan.json').read_text())
owned={Path(*m.split('.')).with_suffix('.olean') for m in plan}
# Lean picks a namespace root. Reuse unchanged LEAF objects only: never a
# directory alias through which a later private build could write upstream.
def merge(src,dst,rel):
    if dst.is_symlink():
        if dst.is_dir():
            original=dst.resolve();dst.unlink();dst.mkdir(parents=True)
            for q in original.iterdir():merge(q,dst/q.name,rel/q.name)
        elif rel in owned:
            original=dst.resolve();dst.unlink();shutil.copy2(original,dst)
        return
    if dst.exists():
        if src.is_dir() and dst.is_dir():
            for q in src.iterdir():merge(q,dst/q.name,rel/q.name)
        return
    if src.is_dir():
        dst.mkdir(parents=True)
        for q in src.iterdir():merge(q,dst/q.name,rel/q.name)
    elif rel in owned:shutil.copy2(src,dst)
    else:dst.symlink_to(src)
merge(Path(e['reference_namespace_reuse']),p/'dependency_objects'/'DifferentialGeometry',Path('DifferentialGeometry'))
for m in plan:
    rel=Path(*m.split('.'));src=root/rel.with_suffix('.lean');dst=p/'dependency_objects'/rel.with_suffix('.olean');dst.parent.mkdir(parents=True,exist_ok=True)
    assert not any(q.is_symlink() for q in [dst,*dst.parents] if q!=p.parent),dst
    cmd=[e['lean'],'--root='+str(root),str(src),'-o',str(dst)];t=time.monotonic();r=subprocess.run(cmd,cwd=root,env=dict(os.environ,LEAN_PATH=e['LEAN_PATH']),capture_output=True,text=True)
    stem=p/'build'/('Reference-'+rel.name+'-'+str(len(list((p/'build').glob('Reference-'+rel.name+'-*.json')))+1).zfill(3));stem.with_suffix('.txt').write_text(r.stdout+r.stderr);stem.with_suffix('.json').write_text(json.dumps({'module':m,'source':str(src),'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'command':cmd,'exit_code':r.returncode,'seconds':time.monotonic()-t},indent=2)+'\n');print(m,r.returncode,flush=True);print(r.stdout+r.stderr,flush=True)
    if r.returncode:raise SystemExit(r.returncode)
