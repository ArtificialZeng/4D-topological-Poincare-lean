#!/usr/bin/env python3
"""Check owned source-bound proof receipts, exact normal telescope and direct pins."""
import pathlib,json,hashlib,re,datetime,subprocess
r=pathlib.Path(__file__).resolve().parent;cd=r.parents[2]
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
mods=['SameClearingNormalBoundaryTarget','SameClearingNormalBoundaryCore','SameClearingNormalBoundaryMain','SameClearingNormalBoundaryRaw','AuditSameClearingNormalBoundary']
cfg=json.loads((r/'environment/environment.json').read_text());selected={};current=[];attempts=[]
for p in sorted((r/'build').glob('*.json')):
 j=json.loads(p.read_text());log=pathlib.Path(j['log_path'])
 if not log.exists():log=p.with_suffix('.output.txt')
 assert sha(log)==j['log_sha256']
 assert sha(j['source_snapshot'])==j['source_snapshot_sha256']==j['source_sha256']==j['source_sha256_after']
 assert sha(j['environment_snapshot'])==j['environment_sha256']==j['environment_sha256_after']==sha(r/'environment/environment.json')
 assert sha(r/'environment/build.py')==j['wrapper_sha256']
 attempts.append({'receipt':str(p.relative_to(r)),'exit_code':j['exit_code'],'warnings':len(re.findall(r'\bwarning:',log.read_text())),'watchdog_reason':j['watchdog_reason']})
for m in mods:
 src=r/'source'/(m+'.lean');matches=[]
 for p in sorted((r/'build').glob(m+'-*.json')):
  j=json.loads(p.read_text())
  if j['exit_code']==0 and j['source_sha256']==sha(src):matches.append((p,j))
 assert matches,m
 p,j=matches[-1];selected[m]=j;log=pathlib.Path(j['log_path'])
 if not log.exists():log=p.with_suffix('.output.txt')
 assert not re.search(r'\b(?:warning|error)(?:\([^\n]+\))?:',log.read_text())
 assert not re.search(r'\b(?:sorry|admit|sorryAx)\b',src.read_text())
 assert j['olean_sha256']==sha(j['olean_path'])
 assert j['raw_exit_code']==0 and not j['watchdog_reason'] and not j['timed_out'] and not j['error']
 assert j['command'][0]==cfg['lean'] and j['cwd']==str(r) and str(src) in j['command']
 current.append({'module':m,'source_sha256':sha(src),'object_sha256':j['olean_sha256'],'receipt':str(p.relative_to(r)),'receipt_sha256':sha(p)})
for m in mods:
 for dep in re.findall(r'^import (\w+)$',(r/'source'/(m+'.lean')).read_text(),re.M):
  if dep in selected:assert selected[dep]['finished_at']<selected[m]['started_at'],(dep,m)
audit=pathlib.Path(selected[mods[-1]]['log_path'])
if not audit.exists():audit=audit.with_suffix('.output.txt')
s=audit.read_text();counts={m:int(n) for m,n in re.findall(r'^MODULE\t(\S+)\t(\d+)$',s,re.M)}
a=re.search(r'^ALL\t(\d+)\tPRIVATE\t(\d+)\tGENERATED\t(\d+)$',s,re.M);assert a
assert sum(counts.values())==int(a[1]) and set(counts)==set(mods[:-1])
assert len(re.findall(r'^AUDIT\t',s,re.M))==int(a[1])
assert 'ACTUAL_SAME_CLEARING_NORMAL_BOUNDARY_RAW_STD3_SAFETY_PASS' in s
assert 'SAME_G_FINITE_NORMAL_DATA_FULL_AMBIENT_BOUNDARY_FIBERS_AND_RANGES_ORIGINAL_TELESCOPE' in s
freeze=json.loads((r/'TARGET_FREEZE.json').read_text())
assert sha(freeze['source'])==freeze['source_sha256'] and sha(freeze['receipt'])==freeze['receipt_sha256']
assert freeze['compiled_at']<selected['SameClearingNormalBoundaryCore']['started_at']
old=(cd/'research/git_codex/actual_clearing_normal_data_pushforward/source/NormalClearingTarget.lean').read_text();new=(r/'source/SameClearingNormalBoundaryTarget.lean').read_text()
ot=old.split('def originalSingleDiskNormalClearingTarget : Prop :=',1)[1].split('\nend Poincare4D.ActualClearingNormalDataPushforward',1)[0].strip()
nt=new.split('def originalSameClearingNormalBoundaryTarget : Prop :=',1)[1].split('\nend Poincare4D.ActualSameClearingNormalBoundary',1)[0].strip()
assert nt==ot.replace('nativeNormalClearingConclusion','nativeSameClearingNormalBoundaryConclusion')
oc=old.split('def nativeNormalClearingConclusion',1)[1].split('\n/-- Native inputs',1)[0].rstrip()
nc=new.split('def nativeSameClearingNormalBoundaryConclusion',1)[1].split('\n/-- Select the existing',1)[0].rstrip()
assert nc.split(' ∧\n    ∃ Vboundary',1)[0]==oc
pins=json.loads((r/'SOURCE_PINS.json').read_text())
for pin in pins['suppliers']:
 assert sha(pin['source'])==pin['source_sha256'] and sha(pin['resolved_object'])==pin['object_sha256'] and sha(pin['receipt'])==pin['receipt_sha256']
 rel=str(pathlib.Path(pin['source']).relative_to(cd));assert subprocess.check_output(['git','show',pin['proof_commit']+':'+rel],cwd=cd)==pathlib.Path(pin['source']).read_bytes()
assert subprocess.check_output(['git','show',pins['task_contract_commit']+':'+pins['task_contract_path']],cwd=cd)==(r/'TASK.md').read_bytes()
j={'schema':'freedman4d/actual-same-clearing-normal-boundary/v1','status':'AUTHOR_VERIFIED','recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'official_lean_executable':cfg['lean'],'current_modules':current,'owned_declaration_counts':counts,'owned_declarations_total':int(a[1]),'private_declarations':int(a[2]),'generated_declarations':int(a[3]),'audit_module_declarations':0,'std3_safety':True,'zero_warnings_final_builds':True,'target_freeze_unchanged':True,'original_normal_clearing_telescope_unchanged_except_strengthened_conclusion':True,'original_single_g_conclusion_and_normal_data_literal_prefix_retained':True,'both_expanded_raw_type_comparisons_passed':True,'selected_local_imports_built_in_dependency_order':True,'attempts':attempts,'failed_attempts':[x for x in attempts if x['exit_code']!=0],'source_pins':'SOURCE_PINS.json','limits':['Author proof candidate; independent semantic review pending','Select the normal-clearing witness once; derive its neighborhood from its own BoundaryAgreement','Same original Bnew/alpha/delta/cleared map and all protected, regular and finite normal data','Complete all-source fiber and range equivalence on one open neighborhood of the entire prepared boundary','No successful neighborhood/collar/embeddedness assumption added to original telescope','No BoundaryData collar, geometric dual, embedding, ambient isotopy, DET or original Freedman theorem conclusion','No dependency rebuild, old-bank census, new model or foreign scope edit']}
(r/'VERIFICATION.json').write_text(json.dumps(j,indent=2)+'\n')
print('PASS',a[1],'owned declarations; std3/safety; SAME-g normal conclusion prefix and complete original telescope retained; exact raw types and source-bound receipts')
