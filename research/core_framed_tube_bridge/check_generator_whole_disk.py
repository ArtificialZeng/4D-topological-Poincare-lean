"""Reproducible author gate of the entire marked compression-disk recognition batch.
Fresh objects for all 28 declared author sources; actual recursive import-header
and configuration hashing; complete public declaration and structure query list.
No canonical, reference, or configuration source is modified.
"""
from pathlib import Path
import datetime,hashlib,importlib.util,json,os,re,subprocess
ROOT=Path(__file__).resolve().parents[2]
W=Path(__file__).resolve().parent
FORMAL=ROOT/'stable435/formal'
TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin'
EV=W/'generator_whole_disk_evidence'
OBJ=W/'generator_whole_disk_objects'
EV.mkdir(exist_ok=True);OBJ.mkdir(exist_ok=True)
for p in OBJ.glob('*.olean*'):p.unlink()
freeze_path=W/'GeneratorWholeDisk-freeze.json'
freeze=json.loads(freeze_path.read_text())
names=freeze['source_order']
sources=[W/(n+'.lean') for n in names]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert len(names)==28 and all(sha(ROOT/p)==h for p,h in freeze['sources'].items())
spec=importlib.util.spec_from_file_location('canonicalverify',ROOT/'research/build435stable/verify-current.py')
parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
clean=parser.without_comments
base=json.loads((ROOT/'research/core_reference_cancellation/finite-environment.json').read_text())['LEAN_PATH']
env=os.environ.copy();env['PATH']=str(TOOL)+':'+env['PATH'];env['LEAN_PATH']=str(OBJ)+':'+base
# Resolve actual flat research modules in the SAME order as the runtime overlay,
# then normal canonical/reference/package source roots. Exclude hidden packages.
search=[]
for path in base.split(':'):
 p=Path(path)
 if str(p).endswith('/.lake/build/lib/lean'):
  q=Path(str(p)[:-len('/.lake/build/lib/lean')])
 elif p==TOOL.parent/'lib/lean':continue
 elif p.name in ['objects','generator_surface_objects','generator_compression_objects']:
  q=p.parent
 else:q=p
 if q.is_dir() and q not in search:search.append(q)
for q in [FORMAL,ROOT/'stable435/differential-geometry']+sorted(p for p in (FORMAL/'.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.'))+[TOOL.parent/'src/lean',TOOL.parent/'src/lean/lake']:
 if q not in search:search.append(q)
seen=set();unresolved=set()
def visit(p):
 p=p.resolve()
 if p in seen:return
 seen.add(p)
 for line in clean(p.read_text()).splitlines():
  line=line.strip()
  if not line or line in ['module','prelude']:continue
  m=re.fullmatch(r'(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
  if not m:break
  for mod in m[1].split():
   rel=Path(*mod.split('.')).with_suffix('.lean')
   found=next((d/rel for d in search if (d/rel).is_file()),None)
   if found:visit(found)
   else:unresolved.add(mod)
for p in sources:visit(p)
header_count=len(seen)
for d in [FORMAL,ROOT/'stable435/differential-geometry']+sorted(p for p in (FORMAL/'.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')):
 for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
  if (d/n).is_file():seen.add((d/n).resolve())
for p in [freeze_path,Path(__file__).resolve(),ROOT/'research/build435stable/verify-current.py',ROOT/'research/core_reference_cancellation/finite-environment.json']:
 seen.add(p.resolve())
# Explicit top-level declarations, including named instances, abbrevs, and Quad.
# Track nested namespaces correctly, rather than silently dropping Quad members.
queries=[];by_file={};structures=[]
for p in sources:
 stack=[];local=[]
 for line in clean(p.read_text()).splitlines():
  line=line.strip()
  if m:=re.match(r'^namespace\s+(\S+)',line):stack.append(m[1]);continue
  if re.match(r'^end(?:\s|$)',line):
   if stack:stack.pop()
   continue
  m=re.match(r'^(?:@\[[^\n]+\]\s*)?(?:noncomputable\s+)?(theorem|lemma|def|abbrev|instance|structure|inductive)\s+([^\s({:]+)',line)
  if m:
   assert stack,(p,line)
   name='.'.join(stack+[m[2]])
   local.append(name)
   if m[1]=='structure':structures.append(name)
 by_file[p.name]=local;queries+=local
assert len(set(queries))==len(queries)
# Query the sole structure's public projections as an additional explicit audit.
extra=[]
for n in structures:
 assert n.endswith('.Quad'),n
 extra += [n+'.'+field for field in ['f','g','h','k','fi','gi','hi','ki','fg','gh','hk','kf','fh','gk']]
audit=EV/'AxiomAudit.lean'
audit.write_text('import GeneratorFiniteSpanningDisk\n\n'+''.join('#print axioms '+n+'\n' for n in queries+extra))
(EV/'declarations.json').write_text(json.dumps(by_file,indent=2)+'\n')
(EV/'extra-structure-projection-queries.json').write_text(json.dumps(extra,indent=2)+'\n')
seen.add(audit.resolve())
def hashes():return {str(p.relative_to(ROOT)):sha(p) for p in sorted(seen)}
before=hashes();(EV/'source-hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
(EV/'environment.json').write_text(json.dumps({'LEAN_PATH':env['LEAN_PATH'],'source_search_paths':list(map(str,search))},indent=2)+'\n')
runs=[]
for p in sources+[audit]:
 stage=p.stem if p!=audit else 'all-public-axioms'
 cmd=[str(TOOL/'lean'),'--root='+str(p.parent),str(p)]
 if p!=audit:cmd+=['-o',str(OBJ/(p.stem+'.olean'))]
 r=subprocess.run(cmd,cwd=FORMAL,env=env,text=True,capture_output=True)
 log=r.stdout+r.stderr;(EV/(stage+'.log')).write_text(log)
 runs.append({'stage':stage,'command':cmd,'exit_code':r.returncode,'diagnostic_bytes':len(log.encode()),'warnings':log.count('warning:')})
 print(stage,r.returncode,'bytes',len(log.encode()),flush=True)
 if r.returncode:
  print(log,flush=True);break
log=(EV/'all-public-axioms.log').read_text() if (EV/'all-public-axioms.log').is_file() else ''
reported=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
axs=sorted({x.strip() for a in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log) for x in a.split(',') if x.strip()})
forbidden=[{'source':str(p.relative_to(ROOT)),'token':x} for p in sources for x in re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe)\b',clean(p.read_text()))]
after=hashes();(EV/'source-hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
freeze_ok=all(sha(ROOT/p)==h for p,h in freeze['sources'].items())
passed=len(runs)==len(sources)+1 and all(r['exit_code']==0 and r['warnings']==0 for r in runs) and all(r['diagnostic_bytes']==0 for r in runs[:-1]) and reported==queries+extra and set(axs)<={'propext','Classical.choice','Quot.sound'} and not unresolved and not forbidden and before==after and freeze_ok
res={'pass':passed,'scope':'Author review: 28 fresh complete source objects and all explicit public declarations plus all Quad projections. Entire actual import-header closure and package/canonical configuration bytes are hashed before and after; no canonical/reference sources changed. Earlier frozen raw prerequisites are dependencies, not freshly recompiled by this gate.','official_toolchain':subprocess.check_output([str(TOOL/'lean'),'--version'],text=True).strip(),'sources':freeze['sources'],'source_count':len(sources),'source_order':names,'all_public_queries':len(queries),'public_counts_by_file':{p:len(v) for p,v in by_file.items()},'additional_structure_projection_queries':len(extra),'total_axiom_queries':len(reported),'axioms':axs,'forbidden_tokens':forbidden,'unresolved_imports':sorted(unresolved),'actual_import_header_sources':header_count,'transitive_source_hash_count':len(before),'hashes_unchanged':before==after,'freeze_matches':freeze_ok,'runs':runs,'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
(EV/'fresh-object-hashes.json').write_text(json.dumps({str(p.relative_to(ROOT)):sha(p) for p in sorted(OBJ.glob('*.olean'))},indent=2)+'\n')
(EV/'verification.json').write_text(json.dumps(res,indent=2)+'\n')
print(json.dumps({k:v for k,v in res.items() if k not in ['runs','sources','source_order','scope']},indent=2),flush=True)
raise SystemExit(0 if passed else 1)
