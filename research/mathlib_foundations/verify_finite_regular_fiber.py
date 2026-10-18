"""Strict Mathlib-only author gate for FiniteRegularFiber; no project imports."""
from pathlib import Path
import datetime,hashlib,importlib.util,json,os,re,subprocess
W=Path(__file__).resolve().parent;ROOT=W.parents[1];FORMAL=ROOT/'stable435/formal'
TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin';EV=W/'finite_regular_fiber_evidence';OBJ=W/'finite_regular_fiber_objects'
EV.mkdir(exist_ok=True);OBJ.mkdir(exist_ok=True)
for p in OBJ.glob('*.olean*'):p.unlink()
source=W/'FiniteRegularFiber.lean';manifest=W/'FiniteRegularFiber-freeze.json'
freeze=json.loads(manifest.read_text());queries=freeze['all_public_queries']
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert all(sha(ROOT/p)==h for p,h in freeze['sources'].items())
spec=importlib.util.spec_from_file_location('canonicalverify',ROOT/'research/build435stable/verify-current.py')
parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser);clean=parser.without_comments
actual=re.findall(r'^theorem\s+([^\s({:]+)',clean(source.read_text()),re.M)
assert queries==actual and len(queries)==6
base=json.loads((W/'environment.json').read_text())['LEAN_PATH']
assert 'Poincare4D' not in base and 'differential-geometry' not in base
assert all('/.lake/packages/' in p or p==str(W) or p==str(TOOL.parent/'lib/lean') for p in base.split(':'))
env=os.environ.copy();env['PATH']=str(TOOL)+':'+env['PATH'];env['LEAN_PATH']=str(OBJ)+':'+base
packages=sorted(p for p in (FORMAL/'.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.'))
search=[W]+packages+[TOOL.parent/'src/lean',TOOL.parent/'src/lean/lake']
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
visit(source);header_count=len(seen)
assert not any('/Poincare4D/' in str(p) or '/DifferentialGeometry/' in str(p) for p in seen)
for d in packages:
 for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
  if (d/n).is_file():seen.add((d/n).resolve())
for p in [manifest,W/'environment.json',Path(__file__).resolve(),ROOT/'research/build435stable/verify-current.py']:seen.add(p.resolve())
audit=EV/'AxiomAudit.lean';audit.write_text('import FiniteRegularFiber\n\n'+''.join('#print axioms '+n+'\n' for n in queries));seen.add(audit.resolve())
def hashes():return {str(p.relative_to(ROOT)):sha(p) for p in sorted(seen)}
before=hashes();(EV/'source-hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
(EV/'environment.json').write_text(json.dumps({'LEAN_PATH':env['LEAN_PATH'],'source_search_paths':list(map(str,search))},indent=2)+'\n')
runs=[]
for p in [source,audit]:
 cmd=[str(TOOL/'lean'),'--root='+str(p.parent),str(p)]
 if p==source:cmd+=['-o',str(OBJ/'FiniteRegularFiber.olean')]
 r=subprocess.run(cmd,cwd=FORMAL,env=env,text=True,capture_output=True);log=r.stdout+r.stderr
 stage='whole-source' if p==source else 'all-public-axioms';(EV/(stage+'.log')).write_text(log)
 runs.append({'stage':stage,'command':cmd,'exit_code':r.returncode,'diagnostic_bytes':len(log.encode()),'warnings':log.count('warning:')})
 print(stage,r.returncode,'bytes',len(log.encode()),flush=True)
 if r.returncode:print(log,flush=True);break
log=(EV/'all-public-axioms.log').read_text() if (EV/'all-public-axioms.log').is_file() else ''
reported=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
axioms=sorted({x.strip() for a in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log) for x in a.split(',') if x.strip()})
forbidden=re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe|set_option)\b',clean(source.read_text()))
after=hashes();(EV/'source-hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
freeze_ok=all(sha(ROOT/p)==h for p,h in freeze['sources'].items())
passed=len(runs)==2 and all(r['exit_code']==0 and r['warnings']==0 for r in runs) and runs[0]['diagnostic_bytes']==0 and reported==queries and set(axioms)<={'propext','Classical.choice','Quot.sound'} and before==after and freeze_ok and not forbidden and not unresolved
res={'pass':passed,'source_count':1,'sources':freeze['sources'],'all_public_queries':queries,'public_count':len(queries),'axioms':axioms,'strict_mathlib_only_environment':True,'project_specific_source_imports':[],'special_options':[],'forbidden_tokens':forbidden,'unresolved_imports':sorted(unresolved),'actual_import_header_sources':header_count,'transitive_source_hash_count':len(before),'hashes_unchanged':before==after,'freeze_matches':freeze_ok,'runs':runs,'official_toolchain':subprocess.check_output([str(TOOL/'lean'),'--version'],text=True).strip(),'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
(EV/'verification.json').write_text(json.dumps(res,indent=2)+'\n');(EV/'fresh-object-hashes.json').write_text(json.dumps({str(p.relative_to(ROOT)):sha(p) for p in OBJ.glob('*.olean')},indent=2)+'\n')
print(json.dumps({k:v for k,v in res.items() if k not in ['runs','sources']},indent=2),flush=True)
raise SystemExit(0 if passed else 1)
