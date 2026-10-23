#!/usr/bin/env python3
"""Check only this scope's actual recorded runs and final owned artifacts."""
from pathlib import Path
import hashlib, json, re, datetime
s=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
checks=[]
def check(test,name):
    if not test: raise AssertionError(name)
    checks.append(name)
final={'NativeProtectedFamilyTarget':'001','NativeProtectedFamilyCore':'003',
       'NativeProtectedFamilyRaw':'001','AuditNativeProtectedFamily':'001'}
attempts=[]
for p in sorted((s/'build').glob('*.json')):
    r=json.loads(p.read_text()); attempts.append({'receipt':str(p.relative_to(s)),
       'exit_code':r['exit_code'],'watchdog_reason':r.get('watchdog_reason')})
    check(sha(Path(r['source_snapshot']))==r['source_sha256']==r['source_snapshot_sha256']==r['source_sha256_after'],p.name+': exact source/snapshot')
    check(sha(Path(r['log_path']))==r['log_sha256'],p.name+': exact actual output')
    check(sha(Path(r['environment_snapshot']))==r['environment_sha256']==r['environment_sha256_after'],p.name+': exact archived environment')
    check(r['wrapper_sha256']==sha(s/'environment/build.py'),p.name+': wrapper unchanged')
    check('lean-4.35.0-darwin_aarch64/bin/lean' in r['command'][0],p.name+': official Lean')
    check(r['cwd']==str(s),p.name+': owned isolated cwd')
    check(not r.get('watchdog_reason'),p.name+': no resource failure')
mods=[]
for m,n in final.items():
    p=s/'build'/f'{m}-{n}.json';r=json.loads(p.read_text());src=s/'source'/f'{m}.lean'
    log=Path(r['log_path']).read_text()
    check(r['exit_code']==0,m+': actual exit zero')
    check('warning:' not in log and 'error:' not in log,m+': zero warnings/errors')
    check(sha(src)==r['source_sha256'],m+': current proved source bytes')
    check(sha(Path(r['olean_path']))==r['olean_sha256'],m+': current compiled object')
    check(not re.search(r'\b(sorry|admit|axiom|unsafe|partial)\b',src.read_text()),m+': source safety')
    mods.append({'module':m,'source':str(src.relative_to(s)), 'source_sha256':sha(src),
                 'receipt':str(p.relative_to(s)),'object_sha256':r['olean_sha256']})
f=json.loads((s/'TARGET_FREEZE.json').read_text())
check(sha(s/'freeze/NativeProtectedFamilyTarget-001.lean.txt')==f['sha256']==sha(s/'source/NativeProtectedFamilyTarget.lean'),'unchanged frozen target')
audit=(s/'build/AuditNativeProtectedFamily-001.log').read_text()
check('NATIVE_PROTECTED_FAMILY_STD3_SAFETY_PASS' in audit,'all-owned std3/safety audit')
check('SAME_X_COMMON_G_ALL_DISKS_BOUNDARY_Q_FIBERS_GERMS_REGULAR_HOMOTOPY_NO_SUCCESS_INPUT' in audit,'exact target/raw consumer audit')
match=re.search(r'ALL\t(\d+)\tPRIVATE\t(\d+)\tGENERATED\t(\d+)',audit);check(bool(match),'owned enumeration totals recorded')
result={'status':'AUTHOR_VERIFIED_NATIVE_PROTECTED_FINITE_FAMILY_CLEARING',
 'recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'target':'Poincare4D.ActualNativeProtectedFamilyClearing.nativeProtectedFamilyClearingTarget',
 'theorem':'Poincare4D.ActualNativeProtectedFamilyClearing.nativeProtectedFamilyClearingTarget_holds',
 'raw':'Poincare4D.ActualNativeProtectedFamilyClearing.actual_native_protected_finite_family_clearing',
 'original_theorem_complete':False,'current_modules':mods,'attempts':attempts,
 'owned_declarations_total':int(match[1]),'private_count':int(match[2]),'generated_count':int(match[3]),
 'standard_axioms_only':['propext','Classical.choice','Quot.sound'],
 'scope_limit':'Original-X common protected regular clearing with original finite-family geometry explicit; no full-family original geometric preparation or embedded Whitney/DET/handle-cancellation conclusion',
 'checks_passed':len(checks),'checks':checks,'supplier_rebuilds':0,
 'independence':'Author verification; same author wrote common V and earlier related transports; no independent review claim'}
(s/'VERIFICATION.json').write_text(json.dumps(result,indent=2)+'\n')
print('AUTHOR EVIDENCE PASS',len(checks),'checks; ALL',match[1])
