"""Freeze the genuine compilation and strict-failure diagnosis without changing any gate result."""
from pathlib import Path
from datetime import datetime,timezone
import json,hashlib
W=Path(__file__).resolve().parent
read=lambda p:json.loads(Path(p).read_text());sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert not (W/'FINAL_FREEZE.json').exists()
v=read(W/'verification.json');assert v['formal_acceptance']is False and len(v['strict_failures_reference_only'])==9
before=read(W/'diagnostic_01/hashes-before.json');after=read(W/'diagnostic_01/hashes-after.json');assert before==after
for p,h in after.items():assert sha(p)==h,('selected input or fresh native drift',p)
alias_summaries=[]
for gate in ['fresh_gate_01','fresh_gate_02']:
 p=W/gate/'namespace-aliases.json'
 if p.exists():
  rows=read(p)
  for dest,physical in rows.items():assert Path(dest).is_symlink()and str(Path(dest).resolve(strict=True))==physical
  alias_summaries.append({'manifest':str(p.relative_to(W)),'sha256':sha(p),'aliases':len(rows),'all_actual_alias_targets_fixed':True})
post={'status':'FINAL_FROZEN_SOURCE_COMPILE_PASS_STRICT_FAIL_RETAINED','at':datetime.now(timezone.utc).isoformat(),
 'controlled_hashes':len(after),'strict_failures':9,'formal_joint_PASS':False,'old_prefixes_mutated':False,'alias_manifests':alias_summaries}
(W/'FINAL_POSTCHECK.json').write_text(json.dumps(post,indent=2)+'\n')
files={}
for p in sorted(W.rglob('*')):
 if p.is_symlink()or p.name=='FINAL_FREEZE.json'or'__pycache__'in p.parts:continue
 if p.is_file():files[str(p.relative_to(W))]={'sha256':sha(p),'bytes':p.stat().st_size}
result={'status':v['status'],'verification_sha256':sha(W/'verification.json'),'regular_files':len(files),'files':files,
 'readonly_alias_manifests':alias_summaries,'formal_acceptance':False,'no_REFERENCE_PRODUCTION_DISPOSITION_added':True,
 'historical_strict_FAILs_unchanged':True,'no_root_acceptance_claimed':True}
(W/'FINAL_FREEZE.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'regular_files':len(files),'verification_sha256':sha(W/'verification.json'),'diagnostic_verification_sha256':sha(W/'diagnostic_01/verification.json'),'final_freeze_sha256':sha(W/'FINAL_FREEZE.json')},indent=2))
