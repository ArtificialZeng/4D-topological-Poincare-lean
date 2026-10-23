#!/usr/bin/env python3
"""Verify only this changed proof's receipts, frozen target and original telescope."""
from pathlib import Path
import json,hashlib,re,datetime,subprocess
r=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
mods=['OriginalClearedBoundaryChartTarget','OriginalClearedBoundaryChartCore','OriginalClearedBoundaryChartMain','OriginalClearedBoundaryChartRaw','AuditOriginalClearedBoundaryChart']
cfg=json.loads((r/'environment/environment.json').read_text()); selected={};attempts=[]
for p in sorted((r/'build').glob('*.json')):
 j=json.loads(p.read_text());log=Path(j['log_path'])
 assert sha(log)==j['log_sha256']
 assert sha(j['source_snapshot'])==j['source_sha256']==j['source_sha256_after']
 assert sha(j['environment_snapshot'])==j['environment_sha256']==j['environment_sha256_after']
 assert sha(r/'environment/build.py')==j['wrapper_sha256']
 attempts.append({'receipt':str(p.relative_to(r)),'exit_code':j['exit_code'],'warnings':len(re.findall(r'\bwarning:',log.read_text()))})
for m in mods:
 src=r/'source'/(m+'.lean'); valid=[]
 for p in sorted((r/'build').glob(m+'-*.json')):
  j=json.loads(p.read_text())
  if j['exit_code']==0 and j['source_sha256']==sha(src):valid.append((p,j))
 assert valid,m
 p,j=valid[-1]; selected[m]=j
 assert sha(r/'objects'/(m+'.olean'))==j['olean_sha256']
 assert j['command'][0]==cfg['lean'] and j['cwd']==str(r)
 assert not re.search(r'\bwarning:',Path(j['log_path']).read_text())
 for imp in re.findall(r'^import (\w+)$',src.read_text(),re.M):
  if imp in selected:assert selected[imp]['finished_at']<j['started_at']
frozen=json.loads((r/'TARGET_FREEZE.json').read_text())
assert frozen['target_sha256']==sha(r/'source'/ (mods[0]+'.lean'))
assert frozen['frozen_at']<selected[mods[1]]['started_at']
s=(r/'source'/ (mods[0]+'.lean')).read_text()
old=(r.parent/'actual_same_clearing_normal_boundary/source/SameClearingNormalBoundaryTarget.lean').read_text()
a=old.split('def originalSameClearingNormalBoundaryTarget : Prop :=',1)[1].split('\nend ',1)[0].strip()
b=s.split('def originalClearedBoundaryChartTarget : Prop :=',1)[1].split('\nend ',1)[0].strip()
assert b==a.replace('nativeSameClearingNormalBoundaryConclusion sphereComplexModel (originalSphereMap O T a) δ','nativeOriginalClearedBoundaryChartConclusion sphereComplexModel (originalSphereMap O T a) Bnew.beta α')
log=Path(selected[mods[-1]]['log_path']).read_text()
assert 'ACTUAL_ORIGINAL_CLEARED_BOUNDARY_CHART_RAW_STD3_SAFETY_PASS' in log
match=re.search(r'^ALL\t(\d+)\tPRIVATE\t(\d+)\tGENERATED\t(\d+)$',log,re.M);assert match
assert len(re.findall(r'^AUDIT\t',log,re.M))==int(match[1])
pins=[]
for scope,mod,commit in [('actual_same_clearing_normal_boundary','SameClearingNormalBoundaryMain','c5d6578e0a7570e53281a0751d362cc7d47d5d6d'),('actual_native_whole_boundary_chart','OriginalWholeBoundaryChartMain','c66fc3255b4242f386fa54e8038c24780f13cd71'),('actual_round_lens_image_transport','RoundLensImageMain','198d0b69cc89d9da14e3e7ef513f5fcf193eb735')]:
 src=r.parent/scope/'source'/(mod+'.lean')
 gitroot=r.parents[2]
 assert subprocess.check_output(['git','show',commit+':'+str(src.relative_to(gitroot))],cwd=gitroot)==src.read_bytes()
 resolved=next(Path(q)/(mod+'.olean') for q in cfg['LEAN_PATH'].split(':') if (Path(q)/(mod+'.olean')).exists())
 assert resolved==r.parent/scope/'objects'/(mod+'.olean')
 pins.append({'scope':scope,'module':mod,'commit':commit,'source_sha256':sha(src),'object_sha256':sha(resolved)})
out={'status':'AUTHOR_VERIFIED','recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'total_owned':int(match[1]),'private':int(match[2]),'generated':int(match[3]),'std3_safety':True,'final_zero_warnings':True,'original_input_telescope_unchanged':True,'target_frozen_before_core':True,'two_expanded_raw_types_match':True,'attempts':attempts,'selected_supplier_pins':pins,'scope_limits':['Original geometric input telescope remains explicit','Not an adapted stationary/moving chart','No prescribed-frame identity added by this free chart','No embedded disk, ambient isotopy, geometric dual, DET, infinite Casson or final product conclusion','Independent semantic acceptance is separate']}
(r/'VERIFICATION.json').write_text(json.dumps(out,indent=2)+'\n')
print('PASS',out['total_owned'],'owned; unchanged original telescope; exact raw types; source-bound receipts and direct pins')
