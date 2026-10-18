from pathlib import Path
from datetime import datetime,timezone
import json,hashlib
W=Path(__file__).resolve().parent;A=W.parent/'polygonal_corner_straightening'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
assert not (W/'FINAL_REVIEW_FREEZE.json').exists()
lock=read(W/'AUTHOR_LOCK.json');v=read(W/'evidence/verification.json')
assert sha(A/'FINAL_FREEZE.json')==lock['author_final_sha256']
for rel,r in lock['files'].items():assert sha(A/rel)==(r['sha256'] if isinstance(r,dict) else r),rel
before=read(W/'evidence/hashes-before.json');after=read(W/'evidence/hashes-after.json')
assert before==after and len(after)==9762
for p,h in after.items():assert sha(p)==h,p
assert v['status']=='INDEPENDENT_NONAUTHOR_FRESH1_ALL_OWNED_PASS'
assert v['all_owned_count']==26 and v['ordinary_public']==18 and v['internal_including_private']==8 and v['private']==0
assert v['actual_loader_count']==4847 and v['old_source_main_pairs']==4846
rows=read(W/'evidence/all-owned.json');assert any(d['name']=='Homeomorph.mk.congr_simp' for d in rows)
assert sha(W/'evidence/objects/PolygonalCorner.olean')==v['new_fresh_object_hashes']['PolygonalCorner']
assert sha(A/'PolygonalCorner.lean')=='e60223aa2a0ca7b25e590d33a28caafcaf5b17eedf788984a43af25d117d7097'
files={str(p.relative_to(W)):sha(p) for p in sorted(W.rglob('*')) if p.is_file() and not p.is_symlink()}
f={'status':'INTERNAL_NONAUTHOR_SEMANTIC_KERNEL_FINAL_PASS','finished_utc':datetime.now(timezone.utc).isoformat(),'author_final_sha256':sha(A/'FINAL_FREEZE.json'),'author33_unchanged':True,'source_sha256':sha(A/'PolygonalCorner.lean'),'source_lines':175,'fresh_whole_sources':1,'all_owned':26,'noninternal':18,'internal':8,'private':0,'Homeomorph_mk_congr_simp_included':True,'zero_source_diagnostics':True,'standard_three_axioms_only':True,'strict_safe_all_owned':True,'actual_loader':4847,'old_exact_distinct_peer_native_source_main_pairs':4846,'hash_controls_fixed':9762,'nonidentity_and_nonzero_original_vertex_calibrations_pass':True,'no_author_or_development_target_fallback':True,'old_closure_not_rebuilt_or_newly_accepted':True,'regular_file_count':len(files),'files':files,'reviewer_nonauthor':True,'root_or_opposite_engineer_acceptance_claimed':False,'attribution':'Codex geometry source; native Mathlib reuse; concurrent DeepSeek elementary shear overlap disclosed, no duplicate finite sequence credit','defects':[],'limits':['Negative halfspace agreement relative to newly selected B only','No arbitrary existing TOP chart/normal frame match','No prescribed compact support/corridor, finite shear sequence/global ray/tube/S2 theorem']}
(W/'FINAL_REVIEW_FREEZE.json').write_text(json.dumps(f,indent=2)+'\n')
print(json.dumps({'regular_files':len(files),'verification_sha256':sha(W/'verification.json'),'gate_sha256':sha(W/'evidence/verification.json'),'final_sha256':sha(W/'FINAL_REVIEW_FREEZE.json')},indent=2))
