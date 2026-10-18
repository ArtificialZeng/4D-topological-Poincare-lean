"""Independent fresh whole-source/all-public review of the concrete raw band model."""
from pathlib import Path
import datetime,hashlib,json,os,re,subprocess,time
PEER=Path(__file__).resolve().parent;ROOT=PEER.parents[1];WORK=ROOT/'research/whitney_band_nonvacuity'
EV=PEER/'evidence';OBJ=EV/'objects';EV.mkdir(exist_ok=True);OBJ.mkdir(exist_ok=True)
assert not list(OBJ.iterdir()),'Preserve completed evidence.'
p=WORK/'Nonvacuity.lean';CONFIG=WORK/'environment.json';AUTHOR=WORK/'evidence/verification.json';FREEZE=WORK/'source-freeze.json'
sha=lambda q:hashlib.sha256(q.read_bytes()).hexdigest()
expected='8aa5e40d7b1cea5867dcc0e24ff7bfa9c6443d4657ffdf257cfa76b8356e23ca'
author=json.loads(AUTHOR.read_text());freeze=json.loads(FREEZE.read_text())
assert author['pass'] and sha(p)==expected and list(freeze['sources'].values())==[expected]
body=p.read_text();pattern=re.compile(r'^(?P<private>private\s+)?(?P<kind>theorem|lemma|def|abbrev|instance|structure)\s+(?P<name>[^\s({:]+)',re.M)
public=[];private=[]
for m in pattern.finditer(body):
 d=dict(kind=m['kind'],name='Poincare4D.WhitneyBandNonvacuity.'+m['name'],line=body.count('\n',0,m.start())+1)
 (private if m['private'] else public).append(d)
queries=[d['name'] for d in public]
assert len(public)==21 and len(private)==10 and queries==author['all_public_queries']==freeze['all_public_queries']
forbidden=re.findall(r'\b(?:sorry|admit|axiom|sorryAx|implemented_by|unsafe)\b',body);assert not forbidden
base=json.loads(CONFIG.read_text())['LEAN_PATH'].split(os.pathsep)
base=[b for b in base if Path(b).resolve() not in [WORK,WORK/'evidence/objects']]
fallbacks=[str(Path(b)/'Nonvacuity.olean') for b in base if (Path(b)/'Nonvacuity.olean').is_file()];assert not fallbacks
snapshot=EV/'author-freeze-snapshot.json';snapshot.write_text(json.dumps(freeze,indent=2)+'\n')
inventory=EV/'inventory.json';inventory.write_text(json.dumps(dict(public=public,private=private),indent=2)+'\n')
audit=EV/'AxiomAudit.lean';audit.write_text('import Nonvacuity\n'+''.join('#print axioms '+q+'\n' for q in queries))
prereq=[];tracked={p,CONFIG,AUTHOR,snapshot,inventory,audit,Path(__file__).resolve()}
for d in author['cached_prerequisites']:
 n=d['module'];source=ROOT/d['source'];obj=next((Path(b)/(n+'.olean') for b in base if (Path(b)/(n+'.olean')).is_file()),None)
 assert obj is not None,n
 assert str(obj.relative_to(ROOT))==d['object'],(n,obj,d)
 tracked.update([source,obj]);prereq.append(dict(module=n,source=str(source.relative_to(ROOT)),object=str(obj.relative_to(ROOT))))
conf=EV/'environment.json';conf.write_text(json.dumps(dict(LEAN_PATH=os.pathsep.join([str(OBJ)]+base),cached_prerequisites=prereq,all_author_target_object_fallbacks=fallbacks),indent=2)+'\n');tracked.add(conf)
tool=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean';tracked.add(tool)
hashes=lambda:{str(q.relative_to(ROOT)):sha(q) for q in sorted(tracked)}
before=hashes();(EV/'source-hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
env=os.environ.copy();env['LEAN_PATH']=json.loads(conf.read_text())['LEAN_PATH'];runs=[]
for source in [p,audit]:
 cmd=[str(tool),'--root='+str(source.parent),str(source)]
 if source==p:cmd+=['-o',str(OBJ/'Nonvacuity.olean')]
 t=time.monotonic();r=subprocess.run(cmd,cwd=ROOT/'stable435/formal',env=env,capture_output=True,text=True);log=r.stdout+r.stderr
 (EV/(source.stem+'.log')).write_text(log);runs.append(dict(stage=source.stem,exit_code=r.returncode,diagnostic_bytes=len(log.encode()),warnings=log.count('warning:'),command=cmd,seconds=round(time.monotonic()-t,3)))
 print(source.stem,r.returncode,len(log.encode()),flush=True)
 if r.returncode:print(log,flush=True);break
log=(EV/'AxiomAudit.log').read_text() if len(runs)==2 else ''
reported=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
blocks=re.findall(r"^'([^']+)' (depends on axioms:\s*\[[^\]]*\]|does not depend on any axioms)",log,re.M)
by_name={n:sorted(a.strip() for a in re.search(r'\[([^\]]*)\]',v)[1].split(',') if a.strip()) if '[' in v else [] for n,v in blocks}
axioms=sorted({a for aa in by_name.values() for a in aa})
(EV/'axioms-by-declaration.json').write_text(json.dumps(by_name,indent=2)+'\n')
after=hashes();(EV/'source-hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
passed=len(runs)==2 and all(r['exit_code']==0 and r['warnings']==0 for r in runs) and runs[0]['diagnostic_bytes']==0 and reported==queries and set(axioms)<={'propext','Classical.choice','Quot.sound'} and before==after and sha(p)==expected
v=dict(pass_=passed,source_count=1,public_count=21,all_public_queries=queries,private_helper_count=10,axioms=axioms,sources={str(p.relative_to(ROOT)):sha(p)},runs=runs,scope_hash_count=len(before),hashes_unchanged=before==after,forbidden_tokens=forbidden,cached_prerequisites=prereq,all_author_target_object_fallbacks=fallbacks,scope='Independent full frozen-source semantic review plus fresh own1/all21 official4.35. Explicit source/cache/config/toolchain hashes, previous band/filling/Mathlib objects reused. Raw FamilyPreClearing dependency authored by this reviewer is reused as a separately checked prerequisite, not counted as an independently reviewed source in this gate. Not a full recursive rebuild.',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),toolchain=subprocess.check_output([str(tool),'--version'],text=True).strip())
v['pass']=v.pop('pass_');(EV/'verification.json').write_text(json.dumps(v,indent=2)+'\n');print('FINAL',passed,sha(p),flush=True);raise SystemExit(0 if passed else 1)
