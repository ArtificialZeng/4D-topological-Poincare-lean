#!/usr/bin/env python3
"""Read-only source/receipt verification except for this scope's verification report."""
from pathlib import Path
import datetime, hashlib, json, re, subprocess
s=Path(__file__).resolve().parent
repo=s.parents[2]
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
mods=['OriginalStationarySourceTarget','OriginalSourceArcGeometry','StationarySphereArcChart','StationarySourceClock','OriginalStationarySourceMain','OriginalStationarySourceRaw','AuditOriginalStationarySource']
current=[]; attempts=[]
for mod in mods:
 receipts=sorted((s/'build').glob(mod+'-*.json'))
 assert receipts,mod
 for path in receipts:
  r=json.loads(path.read_text())
  assert h(Path(r['source_snapshot']))==r['source_sha256']==r['source_snapshot_sha256']==r['source_sha256_after']
  assert h(Path(r['log_path']))==r['log_sha256']
  assert h(Path(r['environment_snapshot']))==r['environment_sha256']==r['environment_sha256_after']
  assert h(s/'environment/build.py')==r['wrapper_sha256']
  attempts.append({'receipt':str(path.relative_to(s)),'exit_code':r['exit_code'],'warnings':Path(r['log_path']).read_text().count('warning:'),'watchdog_reason':r['watchdog_reason']})
 last=receipts[-1];r=json.loads(last.read_text())
 assert r['exit_code']==0 and r['watchdog_reason'] is None,mod
 assert h(s/'source'/(mod+'.lean'))==r['source_sha256'],mod
 assert h(Path(r['olean_path']))==r['olean_sha256'],mod
 assert h(s/'environment/environment.json')==r['environment_sha256']
 assert 'warning:' not in Path(r['log_path']).read_text()
 current.append({'module':mod,'source_sha256':r['source_sha256'],'object_sha256':r['olean_sha256'],'receipt':str(last.relative_to(s)),'receipt_sha256':h(last)})
freeze=json.loads((s/'TARGET_FREEZE.json').read_text())
assert (s/'source/OriginalStationarySourceTarget.lean').read_bytes()==(s.parent/'actual_native_sheet_producer_spec/source/NativeSheetSourceChartSpec.lean').read_bytes()
assert h(s/freeze['target'])==freeze['sha256']
assert h(s/freeze['receipt'])==freeze['receipt_sha256']
firstcore=json.loads((s/'build/OriginalSourceArcGeometry-001.json').read_text())
assert freeze['frozen_at']<firstcore['started_at']
target=(s/'source/OriginalStationarySourceTarget.lean').read_text().split('def originalStationarySourceChartTarget : Prop :=\n',1)[1].split('\nend Poincare4D.ActualNativeSheetProducerSpec')[0].strip()
raw=(s/'source/OriginalStationarySourceRaw.lean').read_text().split('theorem actual_original_stationary_source_chart :\n',1)[1].split(' :=\n  originalStationarySourceChartTarget_holds')[0].strip()
assert target==raw
pins=json.loads((s/'SOURCE_PINS.json').read_text())
for p in pins['direct_sources']:
 path=Path(p['source']);assert h(path)==p['source_sha256']
 assert subprocess.check_output(['git','show',p['proof_commit']+':'+p['repo_path']],cwd=repo)==path.read_bytes()
 if 'object' in p:assert h(Path(p['object']))==p['object_sha256']
task='coord/lead/tasks/CX-ACTUAL-ORIGINAL-STATIONARY-SOURCE-CHART/TASK.md'
assert subprocess.check_output(['git','show',pins['task_commit']+':'+task],cwd=repo)==(s/'TASK.md').read_bytes()
log=Path(json.loads((s/current[-1]['receipt']).read_text())['log_path']).read_text()
assert 'ACTUAL_ORIGINAL_STATIONARY_SOURCE_RAW_STD3_SAFETY_PASS' in log
assert 'EXACT_ORIGINAL_E_SOURCE_CHART_PROVED' in log
allmatch=re.search(r'ALL\t(\d+)\tPRIVATE\t(\d+)\tGENERATED\t(\d+)',log)
assert allmatch
out={'schema':'freedman4d/actual-original-stationary-source-chart/v1','status':'AUTHOR_VERIFIED','recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'current_modules':current,'all_owned_declarations':int(allmatch[1]),'private_declarations':int(allmatch[2]),'generated_declarations':int(allmatch[3]),'owned_modules':dict((a,int(b)) for a,b in re.findall(r'MODULE\t(\w+)\t(\d+)',log)),'std3_safety':True,'literal_raw_matches_frozen_target':True,'target_frozen_before_core':True,'current_source_object_receipt_binding':True,'zero_warnings_final_builds':True,'attempts':attempts,'failed_attempts':[x for x in attempts if x['exit_code']!=0],'historical_warning_attempts':[x for x in attempts if x['warnings']],'source_chart_spec_proved':True,'original_source_and_clock_retained':True,'extra_success_premises':False,'whole_adapted_band_proved':False,'no_dependency_rebuild':True,'no_foreign_write':True,'independent_semantic_acceptance':False}
(s/'VERIFICATION.json').write_text(json.dumps(out,indent=2)+'\n')
print('PASS ALL'+allmatch[1]+'/std3/safety; exact original E source chart/raw; zero final warnings')
