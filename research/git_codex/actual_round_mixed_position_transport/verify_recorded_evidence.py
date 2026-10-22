#!/usr/bin/env python3
"""Administrative checks of existing source-bound receipts; never invokes Lean."""
import datetime,hashlib,json,pathlib,re,subprocess
r=pathlib.Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
modules=['RoundTransportTarget','RoundTransportGeometry','RoundTransportDifferential','RoundTransportCore','OriginalRoundPreparationTarget','OriginalRoundPreparationMain','OriginalRoundPreparationRaw','AuditRoundTransport']
config=json.loads((r/'environment/environment.json').read_text())
current=[]
for m in modules:
 src=r/'source'/f'{m}.lean'; matches=[]
 for p in sorted((r/'build').glob(m+'-*.json')):
  j=json.loads(p.read_text())
  if j['exit_code']==0 and j['source_sha256']==sha(src): matches.append((p,j))
 assert matches,('No successful current source receipt',m)
 p,j=matches[-1]
 assert j['source_sha256']==j['source_sha256_after']==j['source_snapshot_sha256']==sha(j['source_snapshot'])
 assert j['environment_sha256']==j['environment_sha256_after']==sha(j['environment_snapshot'])
 assert j['wrapper_sha256']==sha(r/'environment/build.py')
 assert j['olean_sha256']==sha(j['olean_path'])
 log=pathlib.Path(j['log_path'])
 if not log.exists(): log=p.with_suffix('.output.txt')
 assert j['log_sha256']==sha(log)
 assert j['raw_exit_code']==0 and not j['watchdog_reason'] and not j['timed_out'] and not j['error']
 assert j['command'][0]==config['lean'] and j['cwd']==str(r)
 assert str(src) in j['command'] and '--root='+str(r/'source') in j['command']
 assert not re.search(r'\b(?:warning|error)(?:\([^\n]+\))?:',log.read_text())
 assert not re.search(r'\b(?:sorry|admit|sorryAx)\b',src.read_text())
 assert not re.search(r'^import\s+TransportProbe\b',src.read_text(),re.M)
 current.append({'module':m,'source_sha256':sha(src),'object_sha256':j['olean_sha256'],'receipt':str(p.relative_to(r)),'receipt_sha256':sha(p),'build_environment_sha256':j['environment_sha256'],'zero_warnings':True})
for freeze,source in [('TARGET_FREEZE.json','RoundTransportTarget'),('ORIGINAL_TARGET_FREEZE.json','OriginalRoundPreparationTarget')]:
 f=json.loads((r/freeze).read_text()); assert f['source_sha256']==sha(r/'source'/(source+'.lean'))
audit=r/'build/AuditRoundTransport-001.log'
if not audit.exists(): audit=r/'build/AuditRoundTransport-001.output.txt'
s=audit.read_text(); counts={m:int(n) for m,n in re.findall(r'^MODULE\t(\S+)\t(\d+)$',s,re.M)}
summary=re.search(r'^ALL\t(\d+)\tPRIVATE\t(\d+)\tGENERATED\t(\d+)$',s,re.M)
assert summary and summary.groups()==('29','0','5') and sum(counts.values())==29 and set(counts)==set(modules[:-1])
assert 'ORIGINAL_RAW_TWO_SOURCE_INPUTS_DISCHARGED_STD3_SAFETY_PASS' in s
assert 'FINITE_EXCEPTION_PREPARATION_NOT_CLEARING_EMBEDDING_OR_DET' in s
attempts=[]
for p in sorted((r/'build').glob('*.json')):
 j=json.loads(p.read_text()); log=pathlib.Path(j['log_path'])
 if not log.exists(): log=p.with_suffix('.output.txt')
 assert sha(log)==j['log_sha256'] and sha(j['source_snapshot'])==j['source_snapshot_sha256']
 assert j['source_sha256']==j['source_sha256_after']==j['source_snapshot_sha256']
 assert j['environment_sha256']==j['environment_sha256_after']==sha(j['environment_snapshot'])
 attempts.append({'receipt':str(p.relative_to(r)),'exit_code':j['exit_code'],'warning_count':len(re.findall(r'\bwarning:',log.read_text())),'diagnostic_only':j['module']=='TransportProbe'})
c2=pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/actual_round_lens_source')
pins=[]
for m in ['RoundLensRawConsumers','RoundLensHomeomorph','RoundLensNativeRank','RoundLensSourceTarget']:
 src=c2/'source'/(m+'.lean'); obj=c2/'objects'/(m+'.olean')
 matches=[]
 for p in sorted((c2/'build').glob(m+'-*.json')):
  j=json.loads(p.read_text())
  if j['exit_code']==0 and j['source_sha256']==sha(src) and j['olean_sha256']==sha(obj):matches.append((p,j))
 assert matches,m
 p,j=matches[-1]
 blob=subprocess.check_output(['git','show','0d80b748c2fcff692c7b88079ed5c31b8b0818d9:research/git_codex/actual_round_lens_source/source/'+m+'.lean'],cwd=r.parents[2])
 assert blob==src.read_bytes()
 pins.append({'module':m,'source':str(src),'source_sha256':sha(src),'object':str(obj),'object_sha256':sha(obj),'receipt':str(p),'receipt_sha256':sha(p),'proof_commit':'0d80b748c2fcff692c7b88079ed5c31b8b0818d9'})
result={'schema':'freedman4d/round-mixed-position-transport-admin-seal/v1','status':'EXISTING_AUTHOR_EVIDENCE_VERIFIED_FOR_HOST_SEAL','recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'verification_mode':'Administrative reuse of recorded successful builds; no new Lean invocation or independent semantic review','official_lean_executable':config['lean'],'current_modules':current,'owned_declaration_counts':counts,'audit_module_declarations':0,'owned_declarations_total':29,'private_declarations':0,'generated_declarations':5,'std3_safety':True,'zero_warnings_final_builds':True,'frozen_targets_unchanged':True,'all_attempts':attempts,'c2_actual_source_producers':pins,'source_success_inputs_discharged':['ActualRoundLensSource.roundLensHomeomorphTarget_holds','ActualRoundLensSource.roundLensSmoothSourceTarget_holds'],'diagnostic_nonexported':['source/TransportProbe.lean'],'environment_note':'Inherited descriptive scope/purpose fields refer to the original assembly and are preserved verbatim. Actual build receipt commands/cwd/root bind all builds to this current scope. Earlier/current archived LEAN_PATH configurations are recorded per module.','limits':['No Lean mathematical source changed or rebuilt during this administration','No old-library census or rebuild','No new independent semantic review','Original target freeze status is historical typecheck-time metadata; later main/raw proofs and audit are the completion evidence','Final theorem retains original ProtectedGenericDisk/RichBoundaryGeometry telescope','Finite-exception round preparation only: no StartData, ExitData, clearing, embedded disk, dual, DET or full Freedman theorem conclusion']}
(r/'VERIFICATION.json').write_text(json.dumps(result,indent=2)+'\n')
print('PASS: 8 current modules, ALL29/std3/safety, zero final warnings, frozen targets, C2 source pins, retained attempts')
