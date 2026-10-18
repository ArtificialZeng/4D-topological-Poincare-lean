"""Independent fresh-source and mathematical review of actual relative self-position.
Seven frozen direct prerequisite modules are also recompiled; my two bridge
modules are dependencies only, and are not counted as independently reviewed.
Author and canonical/reference/configuration sources are read-only.
"""
from pathlib import Path
import datetime,hashlib,importlib.util,json,os,re,subprocess
W=Path(__file__).resolve().parent;ROOT=W.parents[1]
AUTHOR=ROOT/'research/core_reembedding';FORMAL=ROOT/'stable435/formal'
TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin'
EV=W/'evidence';OBJ=W/'objects';EV.mkdir(exist_ok=True);OBJ.mkdir(exist_ok=True)
for p in OBJ.glob('*.olean*'):p.unlink()
names=['WhitneySelfPosition','FiniteWhitneySelfPosition']
prereqs=['WhitneyGeneralPosition','WhitneyFinitePatchPosition','WhitneyImmersionApproximation','RelativeWhitneyImmersion','RelativeWhitneyFilling','CompactImmersionSeparation','FiniteSelfExceptionSet']
sources=[AUTHOR/(n+'.lean') for n in names];build=[(ROOT/'research/whitney_self_position_bridge' if n in ['CompactImmersionSeparation','FiniteSelfExceptionSet'] else AUTHOR)/(n+'.lean') for n in prereqs]+sources
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
freeze={str(p.relative_to(ROOT)):sha(p) for p in sources}
(EV/'reviewed-source-freeze.json').write_text(json.dumps(freeze,indent=2)+'\n')
spec=importlib.util.spec_from_file_location('canonicalverify',ROOT/'research/build435stable/verify-current.py')
parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser);clean=parser.without_comments
base=json.loads((AUTHOR/'self-position-environment.json').read_text())['LEAN_PATH']
env=os.environ.copy();env['PATH']=str(TOOL)+':'+env['PATH'];env['LEAN_PATH']=str(OBJ)+':'+base
search=[]
for x in base.split(':'):
 p=Path(x)
 if str(p).endswith('/.lake/build/lib/lean'):q=Path(str(p)[:-len('/.lake/build/lib/lean')])
 elif p==TOOL.parent/'lib/lean':continue
 elif p.name in ['objects','reference_objects']:q=p.parent
 else:q=p
 if q.is_dir() and q not in search:search.append(q)
for p in [FORMAL,ROOT/'stable435/differential-geometry']+sorted(p for p in (FORMAL/'.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.'))+[TOOL.parent/'src/lean',TOOL.parent/'src/lean/lake']:
 if p not in search:search.append(p)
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
   rel=Path(*mod.split('.')).with_suffix('.lean');found=next((d/rel for d in search if (d/rel).is_file()),None)
   if found:visit(found)
   else:unresolved.add(mod)
for p in sources:visit(p)
header_count=len(seen)
for d in [FORMAL,ROOT/'stable435/differential-geometry']+sorted(p for p in (FORMAL/'.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')):
 for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
  if (d/n).is_file():seen.add((d/n).resolve())
for p in [AUTHOR/'self-position-environment.json',Path(__file__).resolve(),ROOT/'research/build435stable/verify-current.py',EV/'reviewed-source-freeze.json']:seen.add(p.resolve())
queries=[];by_file={}
for p in sources:
 ns='';local=[]
 for line in clean(p.read_text()).splitlines():
  line=line.strip()
  if m:=re.match(r'^namespace (\S+)',line):ns=m[1]
  if m:=re.match(r'^(?:@\[[^\n]+\]\s*)?(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev|instance|structure|inductive)\s+([^\s({:]+)',line):local.append(ns+'.'+m[1])
 by_file[p.name]=local;queries+=local
assert len(set(queries))==len(queries)
audit=EV/'AxiomAudit.lean';audit.write_text('import FiniteWhitneySelfPosition\n\n'+''.join('#print axioms '+n+'\n' for n in queries));seen.add(audit.resolve())
(EV/'declarations.json').write_text(json.dumps(by_file,indent=2)+'\n')
def hashes():return {str(p.relative_to(ROOT)):sha(p) for p in sorted(seen)}
before=hashes();(EV/'source-hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
(EV/'environment.json').write_text(json.dumps({'LEAN_PATH':env['LEAN_PATH'],'source_search_paths':list(map(str,search))},indent=2)+'\n')
runs=[]
for p in build+[audit]:
 stage=p.stem if p!=audit else 'all-public-axioms'
 cmd=[str(TOOL/'lean'),'--root='+str(p.parent),str(p)]
 if p!=audit:cmd+=['-o',str(OBJ/(p.stem+'.olean'))]
 r=subprocess.run(cmd,cwd=FORMAL,env=env,text=True,capture_output=True)
 log=r.stdout+r.stderr;(EV/(stage+'.log')).write_text(log)
 runs.append({'stage':stage,'role':'direct-dependency' if p.stem in prereqs else 'reviewed-source' if p!=audit else 'axioms','command':cmd,'exit_code':r.returncode,'diagnostic_bytes':len(log.encode()),'warnings':log.count('warning:')})
 print(stage,r.returncode,'bytes',len(log.encode()),flush=True)
 if r.returncode:print(log,flush=True);break
log=(EV/'all-public-axioms.log').read_text() if (EV/'all-public-axioms.log').is_file() else ''
reported=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
axs=sorted({x.strip() for a in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log) for x in a.split(',') if x.strip()})
forbidden=[{'source':str(p.relative_to(ROOT)),'token':x} for p in sources for x in re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe)\b',clean(p.read_text()))]
after=hashes();(EV/'source-hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
freeze_ok=all(sha(ROOT/p)==h for p,h in freeze.items())
passed=len(runs)==10 and all(r['exit_code']==0 and r['warnings']==0 for r in runs) and all(r['diagnostic_bytes']==0 for r in runs[:-1]) and reported==queries and set(axs)<={'propext','Classical.choice','Quot.sound'} and not unresolved and not forbidden and before==after and freeze_ok
res={'pass':passed,'reviewer':'cell_stretching, independent of both root self-position source bodies; own bridge is recompiled dependency only','scope':'Two reviewed complete sources, all 13 explicit public declarations; seven frozen proof prerequisites additionally freshly rebuilt. Own two bridge sources are dependency-only, not a self-peer claim. Actual import headers/configuration hashes before and after. No author object for the reviewed two or rebuilt seven is used. Other raw prerequisites remain recorded cached dependencies.','official_toolchain':subprocess.check_output([str(TOOL/'lean'),'--version'],text=True).strip(),'sources':freeze,'source_count':2,'fresh_dependency_count':7,'all_public_queries':len(queries),'public_counts_by_file':{k:len(v) for k,v in by_file.items()},'axioms':axs,'forbidden_tokens':forbidden,'unresolved_imports':sorted(unresolved),'actual_import_header_sources':header_count,'transitive_source_hash_count':len(before),'hashes_unchanged':before==after,'freeze_matches':freeze_ok,'runs':runs,'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
(EV/'fresh-object-hashes.json').write_text(json.dumps({str(p.relative_to(ROOT)):sha(p) for p in OBJ.glob('*.olean')},indent=2)+'\n')
(EV/'verification.json').write_text(json.dumps(res,indent=2)+'\n')
print(json.dumps({k:v for k,v in res.items() if k not in ['sources','runs','scope']},indent=2),flush=True)
raise SystemExit(0 if passed else 1)
