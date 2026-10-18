from pathlib import Path
import hashlib,importlib.util,json,os,re,subprocess
work=Path(__file__).resolve().parent;root=work.parents[1]
project=root/'stable435/formal';ref=root/'stable435/differential-geometry';tool=root/'toolchains/lean-4.35.0-darwin_aarch64/bin';ev=work/'evidence'
spec=importlib.util.spec_from_file_location('parser',root/'research/build435stable/verify-current.py');parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
packages=sorted(p for p in (project/'.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.'))
search=[work,project,ref]+packages+[tool.parent/'src/lean',tool.parent/'src/lean/lake']
seen=set();unresolved=set()
def visit(p):
 p=p.resolve()
 if p in seen:return
 seen.add(p)
 for line in parser.without_comments(p.read_text()).splitlines():
  line=line.strip()
  if not line or line in ('module','prelude'):continue
  m=re.fullmatch(r'(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
  if not m:break
  for mod in m[1].split():
   rel=Path(*mod.split('.')).with_suffix('.lean');dep=next((b/rel for b in search if (b/rel).is_file()),None)
   if dep:visit(dep)
   else:unresolved.add(mod)
visit(work/'Probe.lean');headers=len(seen)
for folder in [project,ref]+packages:
 for cfg in ('lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain'):
  if (folder/cfg).is_file():seen.add((folder/cfg).resolve())
for p in (Path(__file__),work/'build_probe.py',root/'research/build435stable/main-verification.json',root/'research/build435stable/verify-current.py'):seen.add(p.resolve())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def hashes():return {str(p.relative_to(root)):sha(p) for p in sorted(seen)}
before=hashes();(ev/'probe-hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
env=os.environ.copy();env['PATH']=str(tool)+':'+env['PATH']
base=subprocess.check_output([str(tool/'lake'),'env','printenv','LEAN_PATH'],cwd=project,env=env,text=True).strip();env['LEAN_PATH']=base
cmd=[str(tool/'lean'),'--root='+str(work),str(work/'Probe.lean'),'-o',str(ev/'Probe.olean')]
r=subprocess.run(cmd,cwd=project,env=env,capture_output=True,text=True);log=r.stdout+r.stderr;(ev/'probe.log').write_text(log)
reported=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
axiom_blocks=re.findall(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log, re.M)
found_axioms=[x.strip() for _, block in axiom_blocks for x in block.split(',') if x.strip()]
allowed={'propext','Classical.choice','Quot.sound'}
after=hashes();(ev/'probe-hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
cachemods=['DifferentialGeometry.External.ClassificationOfSurfaces.Topology.InvarianceOfDomain','DifferentialGeometry.Topology.FixedPoint.Brouwer','DifferentialGeometry.Topology.InvarianceOfDomainManifold']
cache={m:ref/'.lake/build/lib/lean'/Path(*m.split('.')).with_suffix('.olean') for m in cachemods}
record={'scope':'normal-cache reference reuse plus S3 model/instance typing and transitive axioms; no new dumbbell consumer','command':cmd,'cwd':str(project),'LEAN_PATH':base,'exit_code':r.returncode,'warnings':log.count('warning:'),'actual_header_count':headers,'tracked_hash_count':len(before),'hashes_unchanged':before==after,'unresolved':sorted(unresolved),'all_public_queries':reported,'expected_query_count':11,'actual_query_count':len(reported),'axioms_by_declaration':{name:[x.strip() for x in block.split(',') if x.strip()] for name,block in axiom_blocks},'axioms':sorted(set(found_axioms)),'unexpected_axioms':sorted(set(found_axioms)-allowed),'normal_cache_objects':{m:{'path':str(p.relative_to(root)),'exists':p.is_file(),**({'sha256':sha(p)} if p.is_file() else {})} for m,p in cache.items()}}
record['pass']=r.returncode==0 and len(reported)==11 and not(set(found_axioms)-allowed) and before==after and not unresolved and all(p.is_file() for p in cache.values())
(ev/'verification.json').write_text(json.dumps(record,indent=2)+'\n');print(json.dumps({k:v for k,v in record.items() if k not in ('LEAN_PATH','normal_cache_objects','all_public_queries')},indent=2));print(log)
