from pathlib import Path
import hashlib,importlib.util,json,os,re,subprocess,time
work=Path(__file__).resolve().parent
root=work.parents[1]
project=root/'stable435/formal'
ref=root/'stable435/differential-geometry'
tool=root/'toolchains/lean-4.35.0-darwin_aarch64/bin'
ev=work/'evidence';ev.mkdir(exist_ok=True)
target='DifferentialGeometry.Topology.InvarianceOfDomainManifold'
spec=importlib.util.spec_from_file_location('parser',root/'research/build435stable/verify-current.py')
parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
packages=sorted(p for p in (project/'.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.'))
search=[project,ref]+packages+[tool.parent/'src/lean',tool.parent/'src/lean/lake']
seen=set();unresolved=set();modules={}
def visit(mod):
    rel=Path(*mod.split('.')).with_suffix('.lean')
    p=next((base/rel for base in search if (base/rel).is_file()),None)
    if p is None:unresolved.add(mod);return
    p=p.resolve();modules[mod]=p
    if p in seen:return
    seen.add(p)
    for line in parser.without_comments(p.read_text()).splitlines():
        line=line.strip()
        if not line or line in ('module','prelude'):continue
        m=re.fullmatch(r'(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
        if not m:break
        for dep in m[1].split():visit(dep)
visit(target)
headercount=len(seen)
for folder in [project,ref]+packages:
    for cfg in ('lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain'):
        if (folder/cfg).is_file():seen.add((folder/cfg).resolve())
for p in (Path(__file__),root/'research/build435stable/main-verification.json',root/'research/build435stable/verify-current.py'):seen.add(p.resolve())
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def hashes():return {str(p.relative_to(root)):sha(p) for p in sorted(seen)}
before=hashes();(ev/'hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
(ev/'closure.json').write_text(json.dumps({'target':target,'actual_header_count':headercount,'modules':{m:str(p.relative_to(root)) for m,p in sorted(modules.items())},'unresolved':sorted(unresolved),'search_paths':list(map(str,search))},indent=2)+'\n')
env=os.environ.copy();env['PATH']=str(tool)+':'+env['PATH']
cmd=[str(tool/'lake'),'build',target]
(ev/'command.json').write_text(json.dumps({'cwd':str(project),'command':cmd,'baseline':{'canonical_modules':463,'axiom_queries':7878},'reference_source_changes_allowed':False},indent=2)+'\n')
start=time.monotonic()
with (ev/'build.log').open('w') as log:
    result=subprocess.run(cmd,cwd=project,env=env,stdout=log,stderr=subprocess.STDOUT)
after=hashes();(ev/'hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
record={'phase':'reference normal-cache target build','exit_code':result.returncode,'elapsed_seconds':time.monotonic()-start,'actual_header_count':headercount,'tracked_hash_count':len(before),'hashes_unchanged':before==after,'unresolved':sorted(unresolved),'pass':result.returncode==0 and before==after and not unresolved}
(ev/'build-verification.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps(record,indent=2),flush=True)
