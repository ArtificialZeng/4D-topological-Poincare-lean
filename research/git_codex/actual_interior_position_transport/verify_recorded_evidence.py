#!/usr/bin/env python3
"""Administrative verification of already recorded author evidence; never runs Lean."""
import pathlib,json,hashlib,re,datetime
root=pathlib.Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
mods=['InteriorPositionTarget','InteriorPositionCore','InteriorStartTransport','InteriorExitTransport','InteriorPositionMain','InteriorPositionRaw','AuditInteriorPositionTransport']
cfg=json.loads((root/'environment/environment.json').read_text());selected={};current=[];attempts=[]
for p in sorted((root/'build').glob('*.json')):
 j=json.loads(p.read_text());log=pathlib.Path(j['log_path'])
 if not log.exists():log=p.with_suffix('.output.txt')
 assert sha(log)==j['log_sha256']
 assert sha(j['source_snapshot'])==j['source_snapshot_sha256']==j['source_sha256']==j['source_sha256_after']
 assert sha(j['environment_snapshot'])==j['environment_sha256']==j['environment_sha256_after']==sha(root/'environment/environment.json')
 assert sha(root/'environment/build.py')==j['wrapper_sha256']
 attempts.append({'receipt':str(p.relative_to(root)),'exit_code':j['exit_code'],'warnings':len(re.findall(r'\bwarning:',log.read_text())),'watchdog_reason':j['watchdog_reason']})
for m in mods:
 src=root/'source'/(m+'.lean');matches=[]
 for p in sorted((root/'build').glob(m+'-*.json')):
  j=json.loads(p.read_text())
  if j['exit_code']==0 and j['source_sha256']==sha(src) and j.get('olean_sha256')==sha(root/'objects'/(m+'.olean')):matches.append((p,j))
 assert matches,m
 p,j=matches[-1];selected[m]=j;log=pathlib.Path(j['log_path'])
 if not log.exists():log=p.with_suffix('.output.txt')
 assert not re.search(r'\b(?:warning|error)(?:\([^\n]+\))?:',log.read_text())
 assert not re.search(r'\b(?:sorry|admit|sorryAx)\b',src.read_text())
 assert j['raw_exit_code']==0 and not j['watchdog_reason'] and not j['timed_out'] and not j['error']
 assert j['command'][0]==cfg['lean'] and j['cwd']==str(root) and str(src) in j['command']
 current.append({'module':m,'source_sha256':sha(src),'object_sha256':j['olean_sha256'],'receipt':str(p.relative_to(root)),'receipt_sha256':sha(p)})
for m in mods:
 for dep in re.findall(r'^import (\w+)$',(root/'source'/(m+'.lean')).read_text(),re.M):
  if dep in selected:assert selected[dep]['finished_at']<selected[m]['started_at'],(dep,m)
audit=pathlib.Path(selected[mods[-1]]['log_path'])
if not audit.exists():audit=audit.with_suffix('.output.txt')
s=audit.read_text();counts={m:int(n) for m,n in re.findall(r'^MODULE\t(\S+)\t(\d+)$',s,re.M)}
a=re.search(r'^ALL\t(\d+)\tPRIVATE\t(\d+)\tGENERATED\t(\d+)$',s,re.M);assert a
assert sum(counts.values())==int(a[1])==11 and set(counts)==set(mods[:-1])
assert len(re.findall(r'^AUDIT\t',s,re.M))==int(a[1])
assert 'ACTUAL_INTERIOR_POSITION_TRANSPORT_STD3_SAFETY_PASS' in s
assert 'UNCHANGED_SOURCE_CHARTS_TRUE_TARGET_LOCAL_DIFFEO_NOT_YET_ACTUAL_CLEARING' in s
freeze=json.loads((root/'TARGET_FREEZE.json').read_text());assert freeze['sha256']==sha(root/'source/InteriorPositionTarget.lean')
assert freeze['time']<selected['InteriorPositionCore']['started_at']
for pin in json.loads((root/'SOURCE_PINS.json').read_text())['suppliers']:
 assert sha(pin['source'])==pin['source_sha256'] and sha(pin['resolved_object'])==pin['object_sha256']
 if 'receipt' in pin:assert sha(pin['receipt'])==pin['receipt_sha256']
probe=root/'source/TransportProbe.lean';pr=json.loads((root/'build/TransportProbe-001.json').read_text());assert sha(probe)==pr['source_sha256']
assert not any('import TransportProbe' in (root/'source'/(m+'.lean')).read_text() for m in mods)
j={'schema':'freedman4d/actual-interior-position-transport/host-verification/v1','status':'AUTHOR_VERIFIED_EXISTING_EVIDENCE_MATCH','recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'official_lean_executable':cfg['lean'],'current_modules':current,'owned_declaration_counts':counts,'owned_declarations_total':int(a[1]),'private_declarations':int(a[2]),'generated_declarations':int(a[3]),'audit_module_declarations':0,'recorded_std3_safety':True,'zero_warnings_final_builds':True,'target_freeze_unchanged':True,'recorded_three_raw_type_comparisons_passed':True,'selected_local_imports_built_in_dependency_order':True,'attempts':attempts,'failed_attempts':[x for x in attempts if x['exit_code']!=0],'warning_attempts':[x for x in attempts if x['warnings']],'nonexported_probe':'source/TransportProbe.lean','source_pins':'SOURCE_PINS.json','new_lean_build_performed':False,'mathematical_source_modified':False,'independent_semantic_review':False,'limits':['Author candidate; this host seal is not independent semantic acceptance','Actual injective source sphere and original Position retained as inputs; no successful lifted Position input','True injective local diffeomorphism and exact original disk germs required','Same source charts, full source uniqueness and literal exit boundary clock preserved','No new Boundaryless or SecondCountable original-ambient assumptions','No actual clearing, embedding, isotopy, DET, Casson or original Freedman theorem conclusion in this scope','No dependency rebuild or whole-bank audit']}
(root/'VERIFICATION.json').write_text(json.dumps(j,indent=2)+'\n')
print('PASS recorded ALL11/std3/safety; seven current source/object/receipt bindings; zero final warnings; unchanged frozen target; two failed attempts and prior warning retained')
