"""Independent small-scope review: fresh whole self-filling source/all1 public."""
from pathlib import Path
import datetime,hashlib,json,os,re,subprocess,time
PEER=Path(__file__).resolve().parent;WORK=PEER.parent;ROOT=WORK.parents[1]
EV=PEER/'evidence';OBJ=EV/'objects';EV.mkdir(exist_ok=True);OBJ.mkdir(exist_ok=True)
assert not list(OBJ.iterdir()),'Preserve evidence.'
p=WORK/'HalfDiskSelfFilling.lean';AUTHOR=WORK/'self-filling-evidence/verification.json';CONFIG=WORK/'self-filling-evidence/environment.json'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
expected='3deea3477a0b1e9e12d8a69cb27b4d8281f45a34d472913383d115b0f40a502a'
author=json.loads(AUTHOR.read_text());assert author['pass'] and sha(p)==expected
body=p.read_text();decls=re.findall(r'^(theorem|lemma|def|abbrev|instance|structure)\s+([^\s({:]+)',body,re.M)
assert decls==[('theorem','exists_halfDisk_self_filling')]
forbidden=re.findall(r'\b(?:sorry|admit|axiom|sorryAx|implemented_by|unsafe)\b',body);assert not forbidden
query='Poincare4D.WhitneyFillingPosition.exists_halfDisk_self_filling'
audit=EV/'AxiomAudit.lean';audit.write_text('import HalfDiskSelfFilling\n#print axioms '+query+'\n')
base=json.loads(CONFIG.read_text())['LEAN_PATH'].split(os.pathsep)
base=[b for b in base if Path(b).resolve() not in [WORK,WORK/'self-filling-evidence/objects']]
fallbacks=[str(Path(b)/(p.stem+'.olean')) for b in base if (Path(b)/(p.stem+'.olean')).is_file()];assert not fallbacks,fallbacks
conf=EV/'environment.json';conf.write_text(json.dumps(dict(LEAN_PATH=os.pathsep.join([str(OBJ)]+base),cached_prerequisites=author['prerequisite_objects'],fallbacks=fallbacks),indent=2)+'\n')
tracked={p,AUTHOR,CONFIG,Path(__file__).resolve(),audit,conf}
for module,rel in author['prerequisite_objects'].items():
 tracked.add(ROOT/rel);tracked.add(WORK/(module+'.lean'))
assert all(sha(ROOT/n)==h for n,h in author['before'].items() if n.endswith(('.lean','.olean')) and (ROOT/n).is_file()), 'Author source/prerequisite hash changed.'
hashes=lambda:{str(q.relative_to(ROOT)):sha(q) for q in sorted(tracked)}
before=hashes();(EV/'source-hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
tool=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean';env=os.environ.copy();env['LEAN_PATH']=json.loads(conf.read_text())['LEAN_PATH']
runs=[]
for source in [p,audit]:
 cmd=[str(tool),'--root='+str(source.parent),str(source)]
 if source==p:cmd+=['-o',str(OBJ/(p.stem+'.olean'))]
 t=time.monotonic();r=subprocess.run(cmd,cwd=ROOT/'stable435/formal',env=env,capture_output=True,text=True);log=r.stdout+r.stderr
 (EV/(source.stem+'.log')).write_text(log);runs.append(dict(stage=source.stem,exit_code=r.returncode,diagnostic_bytes=len(log.encode()),warnings=log.count('warning:'),command=cmd,seconds=round(time.monotonic()-t,3)))
 print(source.stem,r.returncode,len(log.encode()),flush=True)
 if r.returncode:print(log,flush=True);break
log=(EV/'AxiomAudit.log').read_text() if len(runs)==2 else ''
reported=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
axioms=sorted({a.strip() for g in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log) for a in g.split(',') if a.strip()})
after=hashes();(EV/'source-hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
passed=len(runs)==2 and all(r['exit_code']==0 and r['warnings']==0 for r in runs) and runs[0]['diagnostic_bytes']==0 and reported==[query] and set(axioms)<={'propext','Classical.choice','Quot.sound'} and before==after and sha(p)==expected
v=dict(pass_=passed,source_count=1,public_count=1,all_public_queries=[query],axioms=axioms,sources={str(p.relative_to(ROOT)):sha(p)},runs=runs,scope_hash_count=len(before),hashes_unchanged=before==after,forbidden_tokens=forbidden,prerequisite_objects=author['prerequisite_objects'],source_object_fallbacks=fallbacks,scope='Independent full source semantics plus fresh own1/all1 official4.35. Explicit immediate source/prerequisite-object/config hashes; existing checked prerequisite/reference/Mathlib caches reused, no full recursive rebuild.',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),toolchain=subprocess.check_output([str(tool),'--version'],text=True).strip())
v['pass']=v.pop('pass_');(EV/'verification.json').write_text(json.dumps(v,indent=2)+'\n');print('FINAL',passed,flush=True)
raise SystemExit(0 if passed else 1)
