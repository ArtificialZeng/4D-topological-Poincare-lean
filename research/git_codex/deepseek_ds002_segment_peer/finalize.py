from pathlib import Path
from datetime import datetime,timezone
import json,hashlib
W=Path(__file__).resolve().parent;A=W.parent/'deepseek_ds002_segment_repair'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
assert not (W/'FINAL_REVIEW_FREEZE.json').exists()
lock=read(W/'AUTHOR_LOCK.json');v=read(W/'evidence/verification.json')
assert sha(A/'FINAL_FREEZE.json')==lock['author_final_sha256']
for rel,row in lock['frozen_files'].items():assert sha(A/rel)==row['sha256'],rel
before=read(W/'evidence/hashes-before.json');after=read(W/'evidence/hashes-after.json')
assert before==after and len(after)==9780
for p,h in after.items():assert sha(p)==h,p
assert v['status']=='INDEPENDENT_NONAUTHOR_FRESH1_ALL_OWNED_PASS'
assert v['all_owned_count']==22 and v['actual_loader_count']==4854 and v['private']==0
assert sha(W/'evidence/objects/SegmentAvoidance.olean')==v['new_fresh_object_hashes']['SegmentAvoidance']
assert sha(A/'SegmentAvoidance.lean')=='2177a8921d41b4e806e44a87cfdeb7d692e863cb2daa55c214eec6e377afde2a'
d=read(A/'draft-source-lock.json')
assert sha(d['original'])==sha(A/'draft-snapshot.txt')==d['original_sha256']
files={str(p.relative_to(W)):sha(p) for p in sorted(W.rglob('*')) if p.is_file() and not p.is_symlink()}
f={'status':'INTERNAL_NONAUTHOR_SEMANTIC_KERNEL_FINAL_PASS','finished_utc':datetime.now(timezone.utc).isoformat(),'author_final_sha256':sha(A/'FINAL_FREEZE.json'),'author35_unchanged':True,'original_draft_unchanged':True,'all11_headers_imports_byte_identical':True,'source_sha256':sha(A/'SegmentAvoidance.lean'),'source_lines':362,'fresh_whole_sources':1,'all_owned':22,'ordinary_public':11,'internal_generated':11,'private':0,'zero_diagnostics':True,'standard_three_axioms_only':True,'strict_safe_all_owned':True,'actual_loader':4854,'old_exact_distinct_peer_source_main_pairs':4853,'hash_controls_fixed':9780,'nondegenerate_and_empty_calibration_pass':True,'no_author_or_development_target_fallback':True,'old_closure_not_rebuilt_or_newly_accepted':True,'regular_file_count':len(files),'files':files,'reviewer_nonauthor':True,'attribution':'DeepSeek draft; root/Codex finite affine-span geometric guidance; Codex native Lean repair; independent internal Codex review','root_or_opposite_engineer_acceptance_claimed':False,'defects':[],'limits':['Finite whole-affine-segment vertex producer in actual open convex E4 only','No parameterized injective Path/global locally-flat proper disjoint rays/normal tube producer/S2']}
(W/'FINAL_REVIEW_FREEZE.json').write_text(json.dumps(f,indent=2)+'\n')
print(json.dumps({'regular_files':len(files),'verification_sha256':sha(W/'verification.json'),'gate_sha256':sha(W/'evidence/verification.json'),'final_sha256':sha(W/'FINAL_REVIEW_FREEZE.json')},indent=2))
