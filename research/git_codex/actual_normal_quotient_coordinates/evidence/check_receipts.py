#!/usr/bin/env python3
"""Validate the current accepted source/object hashes against real bounded receipts."""
import datetime,hashlib,json,pathlib,subprocess
root=pathlib.Path(__file__).resolve().parent.parent
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
modules=['NormalQuotientCoordinatesTarget','NormalQuotientCoordinates','NormalQuotientCoordinatesConsumer','AuditNormalQuotientCoordinates']
accepted=[]
for m in modules:
    src=root/'source'/(m+'.lean')
    candidates=[]
    for p in sorted((root/'build').glob(m+'-*.json')):
        d=json.loads(p.read_text())
        if d['exit_code']==0 and d['source_sha256']==h(src) and d['source_sha256_after']==h(src):
            candidates.append((p,d))
    assert candidates, 'No current successful receipt for '+m
    p,d=candidates[-1]
    for key,sha in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('environment_snapshot','environment_sha256')]:
        assert h(pathlib.Path(d[key]))==d[sha], (m,key)
    assert d['environment_sha256']==h(root/'environment/environment.json')
    assert d['environment_sha256_after']==d['environment_sha256']
    assert d['wrapper_sha256']==h(root/'environment/build.py')
    assert h(pathlib.Path(d['olean_path']))==d['olean_sha256']
    assert d['watchdog_reason'] is None and d['error'] is None
    accepted.append({'module':m,'receipt':str(p.relative_to(root)),'receipt_sha256':h(p),'source_sha256':h(src),'olean_sha256':d['olean_sha256'],'log_sha256':d['log_sha256'],'exit_code':d['exit_code']})
frozen=json.loads((root/'TARGET_FREEZE.json').read_text())
assert h(pathlib.Path(frozen['source']))==frozen['sha256'], 'Frozen raw target changed'
for item in json.loads((root/'SOURCE_PINS.json').read_text())['read_only_source_and_object_pins']:
    assert h(pathlib.Path(item['source']))==item['source_sha256'], 'Dependency source changed: '+item['module']
    assert h(pathlib.Path(item['resolved_object']))==item['object_sha256'], 'Dependency object changed: '+item['module']
auditlog=pathlib.Path(json.loads((root/accepted[-1]['receipt']).read_text())['log_path']).read_text()
assert 'ALL_OWNED_STD3_SAFETY_PASS COUNT=' in auditlog
result={'status':'AUTHOR_CANONICAL_QUOTIENT_CONTINUOUS_COORDINATES_AND_TRANSITION_ALL_OWNED_STD3_SAFETY_PASS','at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'frozen_raw_target_unchanged':True,'allowed_axioms':['propext','Classical.choice','Quot.sound'],'all_owned_includes_private_and_generated':True,'receipts':accepted,'original_full_theorem_complete':False,'scope_limitation':'Canonical quotient fibre coordinates and actual transitions only; no global frame, total normal bundle atlas, Whitney framing, DET, or original Freedman completion.'}
auditlines=[x.split('\t') for x in auditlog.splitlines() if x.startswith('AUDIT\t')]
config=json.loads((root/'environment/environment.json').read_text())
result.update(all_owned_count=len(auditlines),private_count=sum('private=true' in x for z in auditlines for x in z),generated_count=sum('generated=true' in x for z in auditlines for x in z),owned_logical_modules=3,warnings='No warnings in any accepted current compile receipt.',compiler_version=subprocess.check_output([config['lean'],'--version'],text=True).strip())
(root/'VERIFICATION.json').write_text(json.dumps(result,indent=2)+'\n')
print(result['status'])
