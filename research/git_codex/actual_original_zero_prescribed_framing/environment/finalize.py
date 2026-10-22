#!/usr/bin/env python3
"""Bound only this packet and seven selected direct suppliers, never a bank census."""
from pathlib import Path
import hashlib,json,datetime,re
P=Path(__file__).resolve().parent.parent
H=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
now=lambda:datetime.datetime.now(datetime.timezone.utc).isoformat()
cfg=json.loads((P/'environment/environment.json').read_text())
paths=[Path(x) for x in cfg['LEAN_PATH'].split(':')]
modules=['ZeroPrescribedTarget','ZeroMatchedCore','ZeroFrequencyChoice','ZeroPrescribedMain','ZeroPrescribedConsumer','ZeroPrescribedAudit']
def binding(root,module):
    root=Path(root); src=root/'source'/(module+'.lean')
    rows=[]
    for f in (root/'build').glob(module+'-*.json'):
        d=json.loads(f.read_text())
        if d.get('exit_code')==0 and d.get('source_sha256')==H(src):rows.append((f.name,f,d))
    assert rows,(module,'no current accepted source receipt')
    _,rp,d=max(rows)
    assert H(d['source_snapshot'])==d['source_sha256']==d['source_sha256_after']
    assert H(d['log_path'])==d['log_sha256']
    assert H(d['olean_path'])==d['olean_sha256']
    assert H(d['environment_snapshot'])==d['environment_sha256']
    obj=next(x/(module+'.olean') for x in paths if (x/(module+'.olean')).is_file())
    assert H(obj)==d['olean_sha256'],(module,'wrong first-resolved object')
    log=Path(d['log_path']).read_text()
    return {'module':module,'source':str(src),'source_sha256':H(src),'receipt':str(rp),'receipt_sha256':H(rp),
      'snapshot':d['source_snapshot'],'log':d['log_path'],'log_sha256':H(d['log_path']),
      'object':d['olean_path'],'object_sha256':H(d['olean_path']),'first_resolved_object':str(obj),
      'first_resolution_exact':True,'exit_code':0,'warning_count':len(re.findall(r'\bwarning:',log)),
      'environment_snapshot':d['environment_snapshot'],'environment_sha256':d['environment_sha256'],
      'peak_rss_bytes':d.get('peak_rss_bytes'),'watchdog_reason':d.get('watchdog_reason')}
owned=[binding(P,m) for m in modules]
freeze=json.loads((P/'evidence/TARGET_FREEZE.json').read_text())
assert H(P/'source/ZeroPrescribedTarget.lean')==freeze['source_sha256']
cd=P.parent
suppliers=[
('UniformInsertionCore',cd/'actual_integer_zero_framing_next_spec','cb27dfff6c6770609e882311e6310ba808728368'),
('IntegerPrescribedMain',cd/'actual_integer_prescribed_section','9eb2f6c22a702da27adc92f7251148aae07b8077'),
('GeneralRelativeMatchingMain','/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_general_relative_matching','317b3b6265df28a1e371a8cadbc01f66eebb47c3'),
('IntegerCommonOrientationCore',cd/'actual_integer_common_orientation','c4495963'),
('IntegerEulerMain',cd/'actual_integer_original_euler','17dcf5d1fa497109cf273c0b44cf4499915ce74f'),
('ActualIntegerFraming','/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/actual_integer_framing_obstruction',None),
('WholeBoundaryParameter',cd/'actual_whole_boundary_integer','91e942098a4504340a14cf39574cdd3a48e10a22')]
rows=[]
for m,r,c in suppliers:
 b=binding(r,m);b['parent_supplied_commit']=c;rows.append(b)
(P/'evidence/SUPPLIER_PINS.json').write_text(json.dumps({'observed_at':now(),'selected_direct_suppliers':rows,'no_whole_bank_scan':True,'no_dependency_rebuild':True,'git_binding_note':'Commit cues supplied by root; selected current source/receipt/object hashes actually verified here.'},indent=2)+'\n')
log=Path(owned[-1]['log']).read_text()
count=re.search(r'COUNT\t(\d+)\tPRIVATE\t(\d+)\tINTERNAL\t(\d+)',log)
assert count
assert 'EXACT_RAW_EXPANDED_CONSUMER_AND_SUPPLIER_ORIGINS_PASS' in log
assert 'UNIQUE_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS' in log
all_receipts=[]
for f in sorted((P/'build').glob('*.json')):
 d=json.loads(f.read_text());all_receipts.append({'receipt':str(f.relative_to(P)),'exit_code':d['exit_code'],'source_sha256':d['source_sha256'],'watchdog_reason':d.get('watchdog_reason')})
verification={'completed_at':now(),'status':'PROVED_EXACT_FROZEN_ORIGINAL_ZERO_PRESCRIBED_FRAMING_TARGET',
 'target_sha256':freeze['source_sha256'],'owned_math_modules':5,'gate_modules':1,
 'owned_declarations':int(count[1]),'private_declarations':int(count[2]),'internal_generated_declarations':int(count[3]),
 'selected_warning_count':sum(x['warning_count'] for x in owned),'all_owned_std3_safety':True,
 'exact_raw_and_expanded_consumers':True,'selected_receipts':owned,'all_attempts':all_receipts,
 'no_dependency_rebuild':True,'objects_excluded_from_git':True,
 'proof_scope':'One original common-room integer insertion; literal prescribed normal quotient section extends continuously and nonvanishingly over entire lens.',
 'not_claimed':['global post-insertion intersection ledger','changed whole collar','smooth prescribed extension','embedded Whitney disk','Whitney move','DET','infinite Casson standardness','full topological Poincare'],
 'human_original_Freedman_semantics':'NOT_REVIEWED'}
(P/'VERIFICATION.json').write_text(json.dumps(verification,indent=2)+'\n')
print(json.dumps({'status':verification['status'],'ALL':int(count[1]),'private':int(count[2]),'internal':int(count[3]),'warnings':verification['selected_warning_count'],'attempts':len(all_receipts)}))
