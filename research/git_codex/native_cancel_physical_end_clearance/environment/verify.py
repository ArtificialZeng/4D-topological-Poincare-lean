#!/usr/bin/env python3
import pathlib,json,hashlib,re
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
modules=['NativeCancelPhysicalEndsTarget','NativeCancelPhysicalEnds','NativeCancelEndHeights','NativeCancelInterpolationEndDefect','NativeCancelEndProfile','NativeCancelPhysicalEndsConsumer','AuditCancelPhysicalEnds']
receipts=[]
for module in modules:
    files=sorted((root/'build').glob(module+'-*.json'))
    assert files, module
    record=json.loads(files[-1].read_text());src=root/'source'/(module+'.lean')
    assert record['exit_code']==0 and not record['timed_out'],module
    assert record['source_sha256']==record['source_sha256_after']==sha(src),module
    assert record['environment_sha256']==record['environment_sha256_after']==sha(root/'environment/environment.json'),module
    assert sha(pathlib.Path(record['olean_path']))==record['olean_sha256'],module
    log=pathlib.Path(record['log_path']); assert sha(log)==record['log_sha256'],module
    assert not re.search(r'(?im)^.*\bwarning:',log.read_text()),module
    receipts.append({'module':module,'receipt':str(files[-1]),'source_sha256':sha(src),'olean_sha256':record['olean_sha256']})
log=pathlib.Path(json.loads((root/'build/AuditCancelPhysicalEnds-001.json').read_text())['log_path']).read_text()
assert 'ACTUAL_PHYSICAL_END_FLOW_AND_HEIGHT_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS' in log
names=[line.split('\t')[2] for line in log.splitlines() if line.startswith('AUDIT\t')]
assert len(names)==len(set(names)) and len(names)>0
result={'status':'AUTHOR_COMPILED_STD3_SAFETY_PASS','owned_logical_modules':modules[:-1],'compiled_modules':len(modules),'all_owned_private_generated_count':len(names),'all_owned_private_generated_names':names,'receipts':receipts,'original_full_theorem_proved':False,'nativeReachBottomTarget_proved':False,'given_end_flow_agreement_proved':True,'actual_end_hitting_times_proved':True,'actual_transit_end_profile_proved':True,'existing_interpolation_identity_refuted':True,'relative_modified_function_end_fixing_proved':False,'peer_review':'pending','no_git_by_worker':True}
(root/'FINAL_VERIFICATION.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k not in ['receipts','all_owned_private_generated_names']},indent=2))
