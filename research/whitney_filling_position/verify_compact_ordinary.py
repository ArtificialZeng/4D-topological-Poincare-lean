"""Author fresh two prerequisites + compact ordinary source, all own public."""
from pathlib import Path
import datetime,hashlib,json,os,re,subprocess
ROOT=Path(__file__).resolve().parents[2]
WORK=Path(__file__).resolve().parent
EV=WORK/'compact-ordinary-evidence';OBJ=EV/'objects'
OBJ.mkdir(parents=True,exist_ok=True)
assert not list(OBJ.iterdir()),'Preserve completed evidence.'
CONFIG=WORK/'compact-ordinary-environment.json'
TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
modules=['CompactWhitneySelfPosition','RelativeCurveAvoidance','CompactOrdinaryPosition']
sources=[WORK/(n+'.lean') for n in modules]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(sources[0])=='b41e4e77bd1d2ad049a7237765269a52cd0fa6792a41ee10686a3b5acb2561ae'
body=sources[-1].read_text()
public=re.findall(r'^(theorem|lemma|def|abbrev|instance)\s+([^\s({:]+)',body,re.M)
assert len(public)==4
queries=['Poincare4D.CoreReembedding.CompactOrdinaryPosition.'+n for _,n in public]
forbidden=re.findall(r'\b(?:sorry|admit|axiom|sorryAx|implemented_by|unsafe)\b',body)
assert not forbidden
base=[p for p in json.loads(CONFIG.read_text())['LEAN_PATH'].split(os.pathsep) if Path(p).resolve()!=WORK]
fallbacks=[str(Path(p)/(n+'.olean')) for p in base for n in modules if (Path(p)/(n+'.olean')).is_file()]
assert not fallbacks,fallbacks
env=os.environ.copy();env['LEAN_PATH']=os.pathsep.join([str(OBJ)]+base)
tracked=set(sources+[CONFIG,Path(__file__).resolve()])
direct={}
for source in sources:
 for n in re.findall(r'^import\s+([\w.]+)',source.read_text(),re.M):
  if n in modules:continue
  rel=Path(*n.split('.')).with_suffix('.olean')
  obj=next((Path(p)/rel for p in base if (Path(p)/rel).is_file()),None)
  assert obj is not None,n
  direct[n]=str(obj.relative_to(ROOT));tracked.add(obj)
  if not n.startswith(('Mathlib.','Lean.','Init.')):
   src=next((Path(p)/rel.with_suffix('.lean') for p in base if (Path(p)/rel.with_suffix('.lean')).is_file()),None)
   if src:tracked.add(src)
audit=EV/'AxiomAudit.lean';audit.write_text('import CompactOrdinaryPosition\n'+''.join('#print axioms '+n+'\n' for n in queries))
conf=EV/'environment.json';conf.write_text(json.dumps(dict(LEAN_PATH=env['LEAN_PATH'],cached_direct_external_objects=direct,new_module_fallbacks=fallbacks),indent=2)+'\n')
tracked.update([audit,conf])
hashes=lambda:{str(p.relative_to(ROOT)):sha(p) for p in sorted(tracked)}
before=hashes();(EV/'source-hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
runs=[]
for p in sources+[audit]:
 label=p.stem;cmd=[str(TOOL),'--root='+str(p.parent),str(p)]
 if p in sources:cmd+=['-o',str(OBJ/(p.stem+'.olean'))]
 result=subprocess.run(cmd,cwd=ROOT/'stable435/formal',env=env,capture_output=True,text=True)
 log=result.stdout+result.stderr;(EV/(label+'.log')).write_text(log)
 runs.append(dict(stage=label,command=cmd,exit_code=result.returncode,diagnostic_bytes=len(log.encode()),warnings=log.count('warning:')))
 print(label,result.returncode,len(log.encode()),flush=True)
 if result.returncode:print(log,flush=True);break
log=(EV/'AxiomAudit.log').read_text() if len(runs)==4 else ''
reported=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
axioms=sorted({a.strip() for g in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log) for a in g.split(',') if a.strip()})
after=hashes();(EV/'source-hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
passed=len(runs)==4 and all(r['exit_code']==0 and r['warnings']==0 for r in runs) and all(r['diagnostic_bytes']==0 for r in runs[:-1]) and reported==queries and set(axioms)<={'propext','Classical.choice','Quot.sound'} and before==after
v=dict(pass_=passed,own_source_count=1,fresh_prerequisite_count=2,public_count=4,public=public,all_public_queries=queries,axioms=axioms,runs=runs,sources={str(p.relative_to(ROOT)):sha(p) for p in sources},tracked_hash_count=len(before),hashes_unchanged=before==after,forbidden_tokens=forbidden,cached_direct_external_objects=direct,scope='Fresh actual two prerequisites+own source/all4 public; immediate source/object/config hashes. Existing family/reference/Mathlib caches reused, no full recursive rebuild or peer review.',official_toolchain=subprocess.check_output([str(TOOL),'--version'],text=True).strip(),recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
v['pass']=v.pop('pass_');(EV/'verification.json').write_text(json.dumps(v,indent=2)+'\n')
if passed:(WORK/'CompactOrdinaryPosition-source-freeze.json').write_text(json.dumps(dict(status='final_author_pass_frozen',sources={str(sources[-1].relative_to(ROOT)):sha(sources[-1])},public_count=4,all_public_queries=queries,evidence=str((EV/'verification.json').relative_to(ROOT))),indent=2)+'\n')
print('FINAL',passed,sha(sources[-1]),flush=True)
raise SystemExit(0 if passed else 1)
