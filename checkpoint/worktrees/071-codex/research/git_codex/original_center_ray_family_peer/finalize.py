from pathlib import Path
from datetime import datetime,timezone
import json,hashlib
W=Path(__file__).resolve().parent
read=lambda p:json.loads(Path(p).read_text());sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert not (W/'FINAL_REVIEW_FREEZE.json').exists()
v=read(W/'reader_02/verification.json');assert v['target_strict_flags_and_std3']and v['formal_combined_acceptance']is False
controls=read(W/'reader_02/hashes-after.json');assert controls==read(W/'reader_02/hashes-before.json')
for p,h in controls.items():assert sha(p)==h,('final source/native drift',p)
for p,q in read(W/'evidence/namespace-aliases.json').items():assert str(Path(p).resolve(strict=True))==q
post={'status':'OWN_FRESH2_INPUTS_AND_NATIVE_FIXED_REFERENCE9_PENDING','at':datetime.now(timezone.utc).isoformat(),'controlled_hashes':len(controls),'no_recompile_at_finalization':True,'formal_combined_acceptance':False}
(W/'FINAL_POSTCHECK.json').write_text(json.dumps(post,indent=2)+'\n')
result=dict(v,proof_author='root (both target sources)',reviewer='Codex /root/proper_joint_review, nonauthor of both targets',
 raw_final_gate='reader_02/verification.json',raw_final_gate_sha256=sha(W/'reader_02/verification.json'),
 report_sha256=sha(W/'REPORT.md'),no_source_repair=True,no_Git_or_shared_mutation=True,
 original_own_reference_strict_FAIL_preserved=True)
(W/'verification.json').write_text(json.dumps(result,indent=2)+'\n')
files={}
for p in sorted(W.rglob('*')):
 if p.is_symlink()or p.name=='FINAL_REVIEW_FREEZE.json'or'__pycache__'in p.parts:continue
 if p.is_file():files[str(p.relative_to(W))]={'sha256':sha(p),'bytes':p.stat().st_size}
f={'status':v['status'],'verification_sha256':sha(W/'verification.json'),'regular_files':len(files),'files':files,
 'formal_combined_acceptance':False,'joint_reference9_disposition':'PENDING','root_acceptance_claimed':False}
(W/'FINAL_REVIEW_FREEZE.json').write_text(json.dumps(f,indent=2)+'\n')
print(json.dumps({'regular_files':len(files),'verification_sha256':sha(W/'verification.json'),'final_freeze_sha256':sha(W/'FINAL_REVIEW_FREEZE.json')},indent=2))
