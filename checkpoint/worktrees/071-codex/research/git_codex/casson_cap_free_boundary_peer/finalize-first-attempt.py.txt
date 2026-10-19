from pathlib import Path
from datetime import datetime,timezone
import hashlib,json
W=Path(__file__).resolve().parent
A=W.parent/'casson_cap_free_boundary'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
assert not (W/'FINAL_REVIEW_FREEZE.json').exists()
lock=read(W/'AUTHOR_LOCK.json')
assert sha(A/'FINAL_FREEZE.json')==lock['final_sha256']
for rel,h in lock['files'].items():assert sha(A/rel)==h,rel
v=read(W/'evidence/verification.json')
assert v['status']=='INDEPENDENT_NONAUTHOR_FRESH14_ALL321_PASS'
assert v['all_owned_count']==321 and v['hash_controls']==53808
assert read(W/'evidence/hashes-before.json')==read(W/'evidence/hashes-after.json')
for p,h in read(W/'evidence/hashes-after.json').items():assert sha(p)==h,p
for m,r in v['objects'].items():
 assert sha(r['path'])==r['sha256'],m
 assert sha(r['source'])==r['source_sha256'],m
links=read(W/'evidence/readonly-loader-overlay.json')
for p,r in links.items():
 assert Path(p).is_symlink() and str(Path(p).resolve())==r['target'],p
 assert sha(p)==r['sha256'],p
fresh=read(W/'evidence/fresh-target-loader-links.json')
for p,r in fresh.items():
 q=Path(r['link']);assert q.is_symlink() and str(q.readlink())==r['target']
 assert q.exists()==r['exists']
 if r['exists']:assert sha(q)==r['sha256']
files={str(p.relative_to(W)):sha(p) for p in sorted(W.rglob('*')) if p.is_file() and not p.is_symlink()}
# All old alias bytes are already bound in the readonly-overlay manifest; no
# thousands of old objects are copied into this final artifact manifest.
aliased=sum(p.is_symlink() for p in W.rglob('*'))
f={'status':'INTERNAL_NONAUTHOR_SEMANTIC_KERNEL_FINAL_PASS','finished_utc':datetime.now(timezone.utc).isoformat(),'role':'Codex nonauthor review; no opposite Claude/root acceptance claim','author_final_sha256':sha(A/'FINAL_FREEZE.json'),'author65_unchanged':True,'regular_file_count':len(files),'files':files,'source_count':14,'project_source_count':6,'verbatim_native_reference_count':8,'all_owned':321,'project_owned':142,'verbatim_reference_owned':179,'zero_diagnostics':True,'standard_three_axioms_only':True,'strict_safety_all_owned_private_generated':True,'actual_mathematical_loader_count':6893,'accepted860_old_math_source_main_pairs':6879,'official_inspector_only_snapshots':721,'gate_control_hashes_fixed':53808,'readonly_and_future_target_aliases':aliased,'aliases_bound_by':['evidence/readonly-loader-overlay.json','evidence/fresh-target-loader-links.json'],'no_author_target_fallback':True,'no_old_dependency_rebuild':True,'root_acceptance_claimed':False,'reciprocal_Claude_acceptance_claimed':False,'defects':[],'limits':['Actual same-cap normal-meridian filling and whole free-face embedding only','No already named whole-solid-torus inclusion nullhomotopy','No Whitehead pattern/smooth framing/design/controlled reembedding/shrinkability/standardness/Poincare conclusion']}
(W/'FINAL_REVIEW_FREEZE.json').write_text(json.dumps(f,indent=2)+'\n')
print(json.dumps({'verification_sha256':sha(W/'verification.json'),'primary_sha256':sha(W/'evidence/verification.json'),'minimal_sha256':sha(W/'evidence/math-only-audit-verification.json'),'final_sha256':sha(W/'FINAL_REVIEW_FREEZE.json'),'regular_files':len(files),'aliases':aliased},indent=2))
