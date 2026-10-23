#!/usr/bin/env python3
"""Verify this packet's exact successful bytes; no supplier rebuild."""
from pathlib import Path
import datetime, hashlib, json, re, subprocess
b=Path(__file__).resolve().parent.parent
h=lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
modules=['OriginalAdaptedStationaryTarget','OriginalCleanColumnsPackage','OriginalAdaptedStationaryCore','OriginalAdaptedStationaryMain','OriginalAdaptedStationaryRaw','OriginalAdaptedStationaryConsumer','AuditOriginalAdaptedStationary']
rows=[]
for m in modules:
 receipts=sorted((b/'build').glob(m+'-*.json'))
 success=[p for p in receipts if json.loads(p.read_text())['exit_code']==0 and json.loads(p.read_text())['source_sha256']==h(b/'source'/(m+'.lean'))]
 assert success,m
 p=success[-1];r=json.loads(p.read_text())
 assert r['source_sha256']==r['source_sha256_after']==h(b/'source'/(m+'.lean'))
 for a,z in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('environment_snapshot','environment_sha256'),('olean_path','olean_sha256')]: assert h(r[a])==r[z],(m,a)
 assert r['environment_sha256']==r['environment_sha256_after']
 assert json.loads(Path(r['environment_snapshot']).read_text())['lean']==json.loads((b/'environment/environment.json').read_text())['lean']
 txt=Path(r['log_path']).read_text(); assert ': warning:' not in txt and ': error:' not in txt,m
 rows.append(dict(module=m,receipt=str(p.relative_to(b)),exit_code=0,warnings=0,source_sha256=r['source_sha256'],source_log_environment_olean_verified=True))
freeze=json.loads((b/'TARGET_FREEZE.json').read_text());assert freeze['sha256']==h(freeze['file'])
log=Path(json.loads((b/rows[-1]['receipt']).read_text())['log_path']).read_text()
a=re.search(r'ALL\t(\d+)\tPRIVATE\t(\d+)\tGENERATED\t(\d+)',log);assert a
assert 'ACTUAL_ORIGINAL_ADAPTED_STATIONARY_RAW_STD3_SAFETY_PASS' in log
cfg=json.loads((b/'environment/environment.json').read_text())
version=subprocess.run([cfg['lean'],'--version'],capture_output=True,text=True,check=True).stdout.strip()
result=dict(task='CX-ACTUAL-ORIGINAL-ADAPTED-STATIONARY-ASSEMBLY',task_commit=None,dispatch='Root explicit scoped task; TASK.md and ACK.json',verified_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),status='AUTHOR_COMPILED_RAW_AND_OWNED_SAFETY_PASS',lean_version=version,target_freeze_unchanged=True,modules=rows,owned_declarations=int(a[1]),private_declarations=int(a[2]),generated_declarations=int(a[3]),allowed_transitive_axioms=['propext','Classical.choice','Quot.sound'],rejects=['axiom declarations','unsafe','partial','implementedBy replacements','nonstandard transitive axioms'],raw_type_definitional_equality_checked=True,original_d205_complete_target_preserved=True,per_build_immutable_environment_snapshots_verified=True,independent_semantic_review='NOT_RUN',full_original_theorem_proved=False)
(b/'VERIFICATION.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'status':result['status'],'owned':result['owned_declarations'],'private':result['private_declarations'],'generated':result['generated_declarations']}))
