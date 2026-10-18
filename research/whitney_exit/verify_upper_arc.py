"""Author fresh complete-source/all-public check with verified prior caches."""
from pathlib import Path
import datetime, hashlib, json, os, re, subprocess
WORK=Path(__file__).resolve().parent
ROOT=WORK.parents[1]
SOURCE=WORK/'UpperArcExitParameter.lean'
EV=WORK/'upper-arc-evidence';OBJ=EV/'objects'
OBJ.mkdir(parents=True,exist_ok=True)
for p in OBJ.glob('UpperArcExitParameter.*'):p.unlink()
BASE=WORK/'upper-arc-gate-environment.json'
cfg=json.loads(BASE.read_text())
paths=[p for p in cfg['LEAN_PATH'].split(os.pathsep) if p!=str(WORK)]
assert not any((Path(p)/'UpperArcExitParameter.olean').exists() for p in paths)
env=os.environ.copy();env['LEAN_PATH']=os.pathsep.join([str(OBJ)]+paths)
lean=cfg['lean']
names=['circle_data','exitParameter','exitParameter_data','exists_avoiding_exceptional']
queries=['Poincare4D.WhitneyExit.UpperArcExitParameter.'+n for n in names]
audit=EV/'AxiomAudit.lean';audit.write_text('import UpperArcExitParameter\n\n'+''.join('#print axioms '+q+'\n' for q in queries))
snapshot=EV/'environment.json';snapshot.write_text(json.dumps({'LEAN_PATH':env['LEAN_PATH'],'author_new_objects_excluded':True},indent=2)+'\n')
tracked=[SOURCE,BASE,Path(__file__).resolve(),audit,snapshot]
for module,source in [('HalfDiskSourceGeometry','research/whitney_filling_position/HalfDiskSourceGeometry.lean'),('HalfDiskClearingInputs','research/whitney_boundary_consumer/HalfDiskClearingInputs.lean'),('CleanDiskExitArc','research/core_reembedding/CleanDiskExitArc.lean'),('UpperArcCoordinates','research/whitney_boundary_realization/UpperArcCoordinates.lean')]:
    obj=next(Path(p)/(module+'.olean') for p in paths if (Path(p)/(module+'.olean')).exists())
    tracked.extend([ROOT/source,obj])
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
hashes=lambda:{str(p.relative_to(ROOT)):sha(p) for p in tracked}
before=hashes();(EV/'hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
body=SOURCE.read_text()
assert re.findall(r'^\s*(?:def|theorem|lemma|abbrev|instance)\s+([^\s({:]+)',body,re.M)==names
private=re.findall(r'^\s*private\s+(?:theorem|def|lemma)\s+([^\s({:]+)',body,re.M)
forbidden=re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe)\b',body);assert not forbidden
runs=[]
for label,path in [('whole-source',SOURCE),('all-public-axioms',audit)]:
    cmd=[lean,'--root='+str(path.parent),str(path)]
    if path==SOURCE:cmd+=['-o',str(OBJ/'UpperArcExitParameter.olean')]
    q=subprocess.run(cmd,cwd=ROOT/'stable435/formal',env=env,capture_output=True,text=True)
    out=q.stdout+q.stderr;(EV/(label+'.log')).write_text(out)
    runs.append({'label':label,'command':cmd,'exit_code':q.returncode,'diagnostic_bytes':len(out.encode()),'warnings':out.count('warning:')})
    print(label,q.returncode,len(out.encode()),flush=True)
    if q.returncode:print(out,flush=True);break
after=hashes();(EV/'hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
log=(EV/'all-public-axioms.log').read_text() if (EV/'all-public-axioms.log').exists() else ''
reported=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
axioms=sorted({a.strip() for g in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log) for a in g.split(',') if a.strip()})
passed=(len(runs)==2 and all(r['exit_code']==r['warnings']==0 for r in runs) and runs[0]['diagnostic_bytes']==0 and reported==queries and set(axioms)<={'propext','Classical.choice','Quot.sound'} and before==after)
v={'pass':passed,'source_count':1,'sources':{str(SOURCE.relative_to(ROOT)):sha(SOURCE)},'public_count':len(queries),'all_public_queries':queries,'private_helpers_checked_by_whole_source':private,'axioms':axioms,'runs':runs,'hashes_unchanged':before==after,'tracked_hash_count':len(before),'forbidden_tokens':forbidden,'author_new_objects_excluded':True,'official_toolchain':subprocess.check_output([lean,'--version'],text=True).strip(),'scope':'Author fresh own complete source/all4 public declarations, cached verified earlier parameter/band sources and historical objects reused. Thirteen explicit hashes, not full import-closure rebuild or independent peer review.','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
(EV/'verification.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['pass','sources','public_count','axioms','tracked_hash_count','hashes_unchanged']},indent=2),flush=True)
raise SystemExit(0 if passed else 1)
