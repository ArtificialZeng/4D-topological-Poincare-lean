#!/usr/bin/env python3
"""Read-only compiler/dependency inspection; writes one own-scope preparation receipt."""
from pathlib import Path
import ast,datetime,hashlib,json,subprocess
root=Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
env=json.loads((root/'environment/environment.json').read_text())
for name in ['build.py','finalize.py','check_scaffold.py']:
    ast.parse((root/'environment'/name).read_text(), filename=name)
frozen=json.loads((root/'environment/FROZEN_INPUTS.json').read_text())
for item in frozen['source_identities']+frozen.get('object_identities',[]):
    path=Path(item['path'])
    assert path.is_file() and sha(path)==item['sha256'], 'Frozen input changed: '+str(path)
for module in ['NativeSheetNeighborhood','NativeSheetNeighborhoodTarget','NativeCancelMiddleTube']:
    matches=[Path(p)/(module+'.olean') for p in env['LEAN_PATH'].split(':') if (Path(p)/(module+'.olean')).is_file()]
    assert matches, 'Missing existing dependency object: '+module
assert env['LEAN_PATH'].split(':')[0]==str(root/'objects')
assert env.get('no_dependency_rebuild') is True
builder=(root/'environment/build.py').read_text()
for token in ['NativeMiddleTubeBasinTarget','NativeMiddleTubeBasin','Audit','source_snapshot_sha256','environment_sha256','BUILD_TIMEOUT_240_SECONDS']:
    assert token in builder, 'Missing bounded actual-build feature: '+token
gate=(root/'environment/Audit.lean.txt').read_text()
for token in ['NativeMiddleTubeBasinTarget','NativeMiddleTubeBasin','collectAxioms','isAxiom','isUnsafe','isPartial','getImplementedBy','nativeMiddleTubeSheetInverseTarget_proof','nativeMiddleTubeBasinTarget_proof','exact_sheet_inverse_example','exact_basin_example','EXACT_EXAMPLE_STD3_SAFETY','DS193_ALL_OWNED_STD3_SAFETY_PASS','DS193_EXACT_SHEET_INVERSE_AND_CLOSED_TUBE_BASIN_PROOF']:
    assert token in gate, 'Missing strict proof-gate feature: '+token
finalizer=(root/'environment/finalize.py').read_text()
for token in ['FROZEN_INPUTS.json','new_target_sha256','source_snapshot_sha256','environment_sha256','all_sources==allowed_sources','DS193_ALL_OWNED_STD3_SAFETY_PASS','DS193_EXACT_SHEET_INVERSE_AND_CLOSED_TUBE_BASIN_PROOF','UNPROVED']:
    assert token in finalizer, 'Missing honest finalizer check: '+token
records=sorted((root/'build').glob('NativeMiddleTubeBasinTarget-*.json'))
assert records
rec=json.loads(records[-1].read_text())
source=root/'source/NativeMiddleTubeBasinTarget.lean'
assert rec['exit_code']==0 and rec['source_sha256']==rec['source_sha256_after']==sha(source)
assert sha(Path(rec['source_snapshot']))==rec['source_snapshot_sha256']==sha(source)
assert sha(Path(rec['log_path']))==rec['log_sha256']
assert sha(Path(rec['olean_path']))==rec['olean_sha256']
assert sha(root/'environment/environment.json')==rec['environment_sha256']
log=Path(rec['log_path']).read_text()
assert 'warning:' not in log and 'error:' not in log
version=subprocess.run([env['lean'],'--version'],capture_output=True,text=True,check=True).stdout.strip()
assert '4.35.0' in version
help_run=subprocess.run(['python3',str(root/'environment/finalize.py'),'--help'],capture_output=True,text=True)
assert help_run.returncode==0
result={'status':'ROOT_PREP_SCAFFOLD_CHECK_PASS','official_compiler':version,'target_receipt':str(records[-1]),'target_source_sha256':sha(source),'checked_frozen_sources':len(frozen['source_identities']),'checked_frozen_objects':len(frozen.get('object_identities',[])),'scripts_syntax':'PASS','bounded_builder':'PASS','strict_owned_gate_template':'FEATURES_CHECKED_NOT_RUN_BEFORE_PROOF','finalizer_help':'PASS','finalizer_feature_checks':'PASS','proof_status':'OPEN','no_dependency_build':True,'created_at':datetime.datetime.now(datetime.timezone.utc).isoformat()}
(root/'ROOT_PREP_SCAFFOLD_CHECK.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
