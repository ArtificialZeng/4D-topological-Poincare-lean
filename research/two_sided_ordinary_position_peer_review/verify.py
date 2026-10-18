"""Independent 4.35 whole-source/all-public review, explicit direct dependency scope."""
from pathlib import Path
import datetime,hashlib,importlib.util,json,os,re,subprocess
W=Path(__file__).resolve().parent;ROOT=W.parents[1];EV=W/'evidence';OBJ=W/'objects';EV.mkdir(exist_ok=True);OBJ.mkdir(exist_ok=True)
for p in OBJ.glob('*'):p.unlink()
SOURCE=ROOT/'research/core_reembedding/TwoSidedOrdinaryPosition.lean';ENV=ROOT/'research/core_reembedding/mixed-triple-environment.json'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
source_sha=sha(SOURCE)
spec=importlib.util.spec_from_file_location('headerparser',ROOT/'research/build435stable/verify-current.py');parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser);clean=parser.without_comments
body=clean(SOURCE.read_text());prefix='Poincare4D.CoreReembedding.TwoSidedOrdinaryPosition.'
public=re.findall(r'^\s*(?:def|theorem|abbrev|instance)\s+([^\s({:]+)',body,re.M)
queries=[prefix+n for n in public]
expected=['exists_small_preserving_disk_ordinary_position','exists_relative_two_sided_ordinary_position']
assert public==expected
private=re.findall(r'^\s*private\s+(?:def|theorem)\s+([^\s({:]+)',body,re.M);assert private==[]
forbidden=re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe)\b',body);assert not forbidden
base=json.loads(ENV.read_text())['LEAN_PATH'].split(':')
# Preserve the already independently compiled DoubleCutoff dependency environment.
double_env=ROOT/'research/double_cutoff_perturbation_peer_review/evidence/environment.json'
extra=[str(ROOT/'research/mixed_triple_position_peer_review/ordinary-objects'),str(ROOT/'research/mixed_triple_position_peer_review/objects'),str(ROOT/'research/finite_point_avoidance/objects'),str(ROOT/'research/mathlib_foundations/proper-self-intersections-435/objects'),str(ROOT/'research/mathlib_foundations/verification-435-triple/objects'),str(ROOT/'research/double_cutoff_perturbation_peer_review/evidence/objects'),str(ROOT/'research/mathlib_foundations_peer_review_countable_image/objects')]
extra+=json.loads(double_env.read_text())['LEAN_PATH'].split(':')
paths=list(dict.fromkeys([str(OBJ)]+extra+base));env=os.environ.copy();env['LEAN_PATH']=':'.join(paths)
tracked=[SOURCE,ENV,double_env,Path(__file__).resolve(),ROOT/'research/build435stable/verify-current.py']
imports=re.findall(r'^import\s+([\w.]+)',body,re.M);assert imports==['OrdinaryDiskPosition','FinitePointAvoidance','ProperSelfIntersections']
direct={}
for mod in imports:
 p=next(Path(p)/(mod+'.olean') for p in paths if (Path(p)/(mod+'.olean')).is_file())
 direct[mod]=str(p.relative_to(ROOT))
 for ext in ['.olean','.olean.private','.olean.server','.ir','.ir.sig']:
  q=p.with_name(mod+ext)
  if q.is_file():tracked.append(q)
 source=ROOT/('research/core_reembedding/'+mod+'.lean')
 if not source.is_file():source=ROOT/('research/mathlib_foundations/'+mod+'.lean')
 tracked.append(source)
# Explicitly hash the major cached immediate geometric source/object, without claiming closure.
p=next(Path(p)/'SimultaneousWhitneyPosition.olean' for p in paths if (Path(p)/'SimultaneousWhitneyPosition.olean').is_file())
tracked.extend([ROOT/'research/core_reembedding/SimultaneousWhitneyPosition.lean',p])
audit=EV/'AxiomAudit.lean';audit.write_text('import TwoSidedOrdinaryPosition\n\n'+''.join('#print axioms '+q+'\n' for q in queries));tracked.append(audit)
config=EV/'environment.json';config.write_text(json.dumps({'LEAN_PATH':env['LEAN_PATH'],'direct_import_objects':direct,'scope':'Normal existing cached geometry plus prior independent dependency objects; no closure rebuild.'},indent=2)+'\n');tracked.append(config)
freeze=W/'source-snapshot.json';freeze.write_text(json.dumps({'source':str(SOURCE.relative_to(ROOT)),'sha256':source_sha,'public_count':2,'all_public_queries':queries,'private_helpers':private},indent=2)+'\n');tracked.append(freeze)
tracked=list(dict.fromkeys(p.resolve() for p in tracked))
hashes=lambda:{str(p.relative_to(ROOT)):sha(p) for p in tracked}
before=hashes();(EV/'scope-hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
lean=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean';runs=[]
for stage,p in [('whole-source',SOURCE),('all-public-axioms',audit)]:
 cmd=[str(lean),'--root='+str(p.parent),str(p)]
 if p==SOURCE:cmd+=['-o',str(OBJ/'TwoSidedOrdinaryPosition.olean')]
 r=subprocess.run(cmd,cwd=ROOT/'stable435/formal',env=env,text=True,capture_output=True);text=r.stdout+r.stderr;(EV/(stage+'.log')).write_text(text)
 runs.append({'stage':stage,'command':cmd,'exit_code':r.returncode,'diagnostic_bytes':len(text.encode()),'warnings':text.count('warning:')});print(stage,r.returncode,'bytes',len(text.encode()),flush=True)
 if r.returncode:print(text,flush=True);break
log=(EV/'all-public-axioms.log').read_text() if (EV/'all-public-axioms.log').is_file() else ''
reported=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
axioms=sorted({a.strip() for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log) for a in group.split(',') if a.strip()})
after=hashes();(EV/'scope-hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
passed=len(runs)==2 and all(r['exit_code']==0 and r['warnings']==0 for r in runs) and runs[0]['diagnostic_bytes']==0 and reported==queries and set(axioms)<={'propext','Classical.choice','Quot.sound'} and before==after and sha(SOURCE)==source_sha
v={'pass':passed,'reviewer':'cell_stretching, independent of author root','source_count':1,'sources':{str(SOURCE.relative_to(ROOT)):sha(SOURCE)},'public_count':2,'all_public_queries':queries,'private_helpers_read':private,'axioms':axioms,'scope_hash_count':len(tracked),'hashes_unchanged':before==after,'forbidden_tokens':forbidden,'scope':'Fresh reviewed whole source/all-public queries; explicit direct source/object/config hashes; cached historical geometry, not a recursive closure rebuild.','direct_import_objects':direct,'runs':runs,'official_toolchain':subprocess.check_output([str(lean),'--version'],text=True).strip(),'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
(EV/'verification.json').write_text(json.dumps(v,indent=2)+'\n');print(json.dumps({k:v for k,v in v.items() if k not in ['runs','direct_import_objects','all_public_queries']},indent=2),flush=True)
raise SystemExit(0 if passed else 1)
