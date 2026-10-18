"""Independent fresh producer review with explicitly scoped cached inputs."""
from pathlib import Path
import datetime, hashlib, json, os, re, subprocess

WORK = Path(__file__).resolve().parent
ROOT = WORK.parents[1]
AUTHOR = ROOT / "research/whitney_filling_position"
SOURCE = AUTHOR / "CompactOrdinaryPosition.lean"
EXPECTED = "4d2d7792de26b841899b65083592451bfa270d11bc1c1bf7ab40582d069f4aa0"
EV = WORK / "evidence"
OBJ = EV / "objects"
OBJ.mkdir(parents=True, exist_ok=True)
for pattern in ["CompactWhitneySelfPosition.*", "RelativeCurveAvoidance.*", "CompactOrdinaryPosition.*"]:
    for p in OBJ.glob(pattern): p.unlink()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(SOURCE)==EXPECTED
manifest=AUTHOR/"CompactOrdinaryPosition-source-freeze.json"
fm=json.loads(manifest.read_text())
assert fm['sources'][str(SOURCE.relative_to(ROOT))]==EXPECTED
queries=fm['all_public_queries']
assert fm['public_count']==len(queries)==4
BASE=AUTHOR/"compact-self-environment.json"
base=json.loads(BASE.read_text())
paths=[p for p in base['LEAN_PATH'].split(os.pathsep) if p!=str(AUTHOR)]
env=os.environ.copy();env['LEAN_PATH']=os.pathsep.join([str(OBJ)]+paths)
lean=base['lean']
audit=EV/'AxiomAudit.lean'
audit.write_text('import CompactOrdinaryPosition\n\n'+''.join('#print axioms '+q+'\n' for q in queries))
cfg=EV/'environment.json'
cfg.write_text(json.dumps({'LEAN_PATH':env['LEAN_PATH'],'author_objects_excluded':True},indent=2)+'\n')
dependencies=[AUTHOR/'CompactWhitneySelfPosition.lean',AUTHOR/'RelativeCurveAvoidance.lean']
tracked=[SOURCE,*dependencies,manifest,AUTHOR/'compact-ordinary-evidence/verification.json',BASE,
    Path(__file__).resolve(),audit,cfg]
cached={}
for module, source in [
    ('MixedTriplePosition','research/core_reembedding/MixedTriplePosition.lean'),
    ('SelfCoincidenceStability','research/mathlib_foundations/SelfCoincidenceStability.lean'),
    ('FinitePointAvoidance','research/core_reembedding/FinitePointAvoidance.lean'),
    ('ProperSelfIntersections','research/mathlib_foundations/ProperSelfIntersections.lean'),
    ('WhitneySelfPosition','research/core_reembedding/WhitneySelfPosition.lean'),
    ('CompactSelfIntersections','research/mathlib_foundations/CompactSelfIntersections.lean'),
    ('RelativeSelfSeparation','research/mathlib_foundations/RelativeSelfSeparation.lean'),
    ('DoubleCutoffPerturbation','research/core_reembedding/DoubleCutoffPerturbation.lean'),
    ('CountableImageAvoidance','research/mathlib_foundations/CountableImageAvoidance.lean')]:
    obj=next(Path(p)/(module+'.olean') for p in paths if (Path(p)/(module+'.olean')).exists())
    tracked += [ROOT/source,obj]
    cached[module]={'source':source,'object':str(obj.relative_to(ROOT))}
hashes=lambda:{str(p.relative_to(ROOT)):sha(p) for p in tracked}
before=hashes();(EV/'hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
body=SOURCE.read_text()
public=re.findall(r'^\s*(?:theorem|def|lemma|abbrev|instance)\s+([^\s({:]+)',body,re.M)
assert public==[q.rsplit('.',1)[1] for q in queries]
private=re.findall(r'^\s*private\s+(?:theorem|def|lemma)\s+([^\s({:]+)',body,re.M)
forbidden=re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe)\b',body);assert not forbidden
runs=[]
for label,path in [('dependency-CompactWhitneySelfPosition',dependencies[0]),('dependency-RelativeCurveAvoidance',dependencies[1]),('whole-source',SOURCE),('all-public-axioms',audit)]:
    command=[lean,'--root='+str(path.parent),str(path)]
    if path!=audit:command+=['-o',str(OBJ/(path.stem+'.olean'))]
    q=subprocess.run(command,cwd=ROOT/'stable435/formal',env=env,capture_output=True,text=True)
    out=q.stdout+q.stderr;(EV/(label+'.log')).write_text(out)
    runs.append({'label':label,'command':command,'exit_code':q.returncode,'diagnostic_bytes':len(out.encode()),'warnings':out.count('warning:')})
    print(label,q.returncode,len(out.encode()),flush=True)
    if q.returncode: print(out,flush=True);break
after=hashes();(EV/'hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
log=(EV/'all-public-axioms.log').read_text() if (EV/'all-public-axioms.log').exists() else ''
reported=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
axioms=sorted({a.strip() for g in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log) for a in g.split(',') if a.strip()})
passed=(len(runs)==4 and all(r['exit_code']==r['warnings']==0 for r in runs) and all(r['diagnostic_bytes']==0 for r in runs[:-1]) and reported==queries and set(axioms)<={'propext','Classical.choice','Quot.sound'} and before==after and sha(SOURCE)==EXPECTED)
record={'pass':passed,'sources':{str(SOURCE.relative_to(ROOT)):sha(SOURCE)},'source_count':1,'fresh_dependency_count':2,'public_count':4,'all_public_queries':queries,'private_helpers_checked_by_whole_source':private,'axioms':axioms,'runs':runs,'hashes_unchanged':before==after,'tracked_hash_count':len(before),'forbidden_tokens':forbidden,'cached_direct_dependencies':cached,'author_objects_excluded':True,'official_toolchain':subprocess.check_output([lean,'--version'],text=True).strip(),'scope':'Independent own1/all4 with fresh two new dependencies; historical cached inputs explicitly hashed, not a full transitive-closure rebuild. Reviewer-authored CompactWhitneySelfPosition is dependency only, not a peer-reviewed new result.','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
(EV/'verification.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps({k:record[k] for k in ['pass','sources','public_count','axioms','tracked_hash_count','hashes_unchanged']},indent=2),flush=True)
raise SystemExit(0 if passed else 1)
