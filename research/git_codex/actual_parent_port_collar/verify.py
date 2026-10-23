#!/usr/bin/env python3
"""Check this scoped packet's exact latest receipt/source/object and frozen raw evidence."""
from pathlib import Path
import hashlib,json,re
root=Path(__file__).resolve().parent
hashof=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
freeze=json.loads((root/'freeze/SHA256.json').read_text())
for name,digest in freeze.items():
    assert hashof(root/'source'/(name+'.lean'))==digest,(name,'frozen target changed')
modules=['ParentPortCollarTarget','ParentPortRawType','ParentPortInputResident','ParentPositiveCylinder','ParentPortBoundary','ParentPortCollarCore','ParentPortCollarMain','ParentPortCollarConsumer','ParentPortCollarRaw','AuditParentPortCollar']
final=[]
for module in modules:
    p=sorted((root/'build').glob(module+'-*.json'))[-1]
    j=json.loads(p.read_text())
    assert j['exit_code']==0 and j['watchdog_reason'] is None,(module,'build failed')
    assert j['source_sha256']==j['source_sha256_after']==hashof(root/'source'/(module+'.lean'))
    assert j['log_sha256']==hashof(Path(j['log_path']))
    assert j['olean_sha256']==hashof(Path(j['olean_path']))
    assert j['environment_sha256']==j['environment_sha256_after']==hashof(root/'environment/environment.json')
    assert not re.search(r'(^|\n).*\bwarning:',Path(j['log_path']).read_text()),module
    final.append({'module':module,'receipt':str(p.relative_to(root)), 'source_sha256':j['source_sha256'],'log_sha256':j['log_sha256'],'olean_sha256':j['olean_sha256'],'exit_code':0,'warnings':0})
audit=(root/'build'/('AuditParentPortCollar-'+sorted((root/'build').glob('AuditParentPortCollar-*.json'))[-1].stem.rsplit('-',1)[1]+'.log')).read_text()
assert 'ACTUAL_PARENT_PORT_COLLAR_FULL_RAW_STD3_SAFETY_PASS' in audit
match=re.search(r'ALL\s+(\d+)\s+PRIVATE\s+(\d+)\s+GENERATED\s+(\d+)',audit); assert match
safety=[]
for p in sorted((root/'source').glob('*.lean')):
    s=p.read_text()
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|partial|implemented_by)\b',s),p
    safety.append({'path':str(p.relative_to(root)),'sha256':hashof(p)})
failed=[str(p.relative_to(root)) for p in sorted((root/'build').glob('*.json')) if json.loads(p.read_text())['exit_code']!=0]
j={'task':'CX-ACTUAL-PARENT-PORT-COLLAR','status':'AUTHOR_VERIFIED','independent_semantic_acceptance':False,'final_modules':len(final),'all_owned':int(match[1]),'private':int(match[2]),'generated':int(match[3]),'full_raw_type_defeq':True,'frozen_target_unchanged':True,'allowed_transitive_axioms':['propext','Classical.choice','Quot.sound'],'owned_safety':'PASS','resident':'Original n=m=1 port at nonzero normal radius/2 before Core; same whole original attaching-map collar with this point in the genuine open initial strip.','supplier_rebuild':False,'final_receipts':final,'source_manifest':safety,'preserved_failed_receipts':failed}
(root/'VERIFICATION.json').write_text(json.dumps(j,indent=2)+'\n')
print(json.dumps({k:j[k] for k in ['status','final_modules','all_owned','private','generated','full_raw_type_defeq','frozen_target_unchanged']}))
