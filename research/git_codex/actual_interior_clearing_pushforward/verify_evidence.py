#!/usr/bin/env python3
"""Check only this scope's recorded evidence and direct source pins; no Lean build."""
import pathlib,json,hashlib,re,datetime
r=pathlib.Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
mods=['ClearingPushforwardTarget','ClearingPushforwardCore','ClearingPushforwardMain','ClearingPushforwardRaw','AuditClearingPushforward']
cfg=json.loads((r/'environment/environment.json').read_text());current=[];attempts=[];selected={}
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
assert 'ACTUAL_INTERIOR_CLEARING_PUSHFORWARD_RAW_STD3_SAFETY_PASS' in s
assert 'COMPACT_SOURCE_ALL_TIME_PROPER_SAME_SUPPORT_BOUNDARY_GERMS_ORIGINAL_DISKS' in s
assert json.loads((r/'TARGET_FREEZE.json').read_text())['sha256']==sha(r/'source/ClearingPushforwardTarget.lean')
target=(r/'source/ClearingPushforwardTarget.lean').read_text();raw=(r/'source/ClearingPushforwardRaw.lean').read_text()
for targetmarker,targetend,rawmarker in [
 ('def regularStepPushforwardTarget : Prop :=\n','\n/-- Push','theorem actual_regular_step_pushforward :\n'),
 ('def clearingConclusionsPushforwardTarget {ι : Type*} [Fintype ι] : Prop :=\n','\nend Poincare4D.ActualInteriorClearingPushforward','theorem actual_clearing_conclusions_pushforward {ι : Type*} [Fintype ι] :\n')]:
 assert target.split(targetmarker,1)[1].split(targetend,1)[0].rstrip()==raw.split(rawmarker,1)[1].split(' :=\n',1)[0]
for pin in json.loads((r/'SOURCE_PINS.json').read_text())['suppliers']:
 assert sha(pin['source'])==pin['source_sha256'] and sha(pin['resolved_object'])==pin['object_sha256']
j={'schema':'freedman4d/actual-interior-clearing-pushforward/v1','status':'AUTHOR_VERIFIED','recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'official_lean_executable':cfg['lean'],'current_modules':current,'owned_declaration_counts':counts,'owned_declarations_total':int(a[1]),'private_declarations':int(a[2]),'generated_declarations':int(a[3]),'audit_module_declarations':0,'std3_safety':True,'zero_warnings_final_builds':True,'target_freeze_unchanged':True,'literal_raw_types_and_bodies_match':True,'selected_local_imports_built_in_dependency_order':True,'attempts':attempts,'failed_attempts':[x for x in attempts if x['exit_code']!=0],'source_pins':'SOURCE_PINS.json','limits':['Author proof candidate; independent semantic review pending','Conclusion transport after an actual working-region clearing; does not assert the upstream clearing exists','Original RegularStep and BoundaryAgreement reused; same time family, source support and protected P in proof','All-time properness uses CompactSpace N and T2Space X, not properness of the open inclusion','Exact original disk values needed only on each closed unit disk','No FamilyPosition pushforward, embedding, isotopy, DET or original Freedman theorem conclusion','No dependency rebuild or old-bank census; nonexported API probe and all failed attempts retained']}
(r/'VERIFICATION.json').write_text(json.dumps(j,indent=2)+'\n')
print('PASS',a[1],'owned declarations; std3/safety; zero final warnings; unchanged frozen targets and literal raw types; source-bound receipts and local dependency order')
