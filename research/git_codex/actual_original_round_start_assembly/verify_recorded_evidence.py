#!/usr/bin/env python3
"""Verify existing administrative evidence only; does not invoke Lean."""
import pathlib,json,hashlib,re,datetime,subprocess
r=pathlib.Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
mods=['OriginalRoundStartTarget','OriginalRoundStartCore','OriginalRoundStartMain','OriginalRoundStartRaw','AuditOriginalRoundStart']
config=json.loads((r/'environment/environment.json').read_text()); current=[]; attempts=[]
for p in sorted((r/'build').glob('*.json')):
 j=json.loads(p.read_text()); log=pathlib.Path(j['log_path'])
 if not log.exists():log=p.with_suffix('.output.txt')
 assert sha(log)==j['log_sha256']
 assert sha(j['source_snapshot'])==j['source_snapshot_sha256']==j['source_sha256']==j['source_sha256_after']
 assert sha(j['environment_snapshot'])==j['environment_sha256']==j['environment_sha256_after']
 assert sha(r/'environment/build.py')==j['wrapper_sha256']
 attempts.append({'receipt':str(p.relative_to(r)),'exit_code':j['exit_code'],'warning_count':len(re.findall(r'\bwarning:',log.read_text()))})
for m in mods:
 src=r/'source'/(m+'.lean'); matches=[]
 for p in sorted((r/'build').glob(m+'-*.json')):
  j=json.loads(p.read_text())
  if j['exit_code']==0 and j['source_sha256']==sha(src):matches.append((p,j))
 assert matches,m
 p,j=matches[-1]; log=pathlib.Path(j['log_path'])
 if not log.exists():log=p.with_suffix('.output.txt')
 assert not re.search(r'\b(?:warning|error)(?:\([^\n]+\))?:',log.read_text())
 assert not re.search(r'\b(?:sorry|admit|sorryAx)\b',src.read_text())
 assert j['olean_sha256']==sha(j['olean_path'])
 assert j['raw_exit_code']==0 and not j['watchdog_reason'] and not j['timed_out'] and not j['error']
 assert j['cwd']==str(r) and j['command'][0]==config['lean'] and str(src) in j['command'] and '--root='+str(r/'source') in j['command']
 current.append({'module':m,'source_sha256':sha(src),'object_sha256':j['olean_sha256'],'receipt':str(p.relative_to(r)),'receipt_sha256':sha(p),'environment_sha256':j['environment_sha256'],'zero_warnings':True})
audit=r/'build/AuditOriginalRoundStart-001.log'
if not audit.exists():audit=r/'build/AuditOriginalRoundStart-001.output.txt'
s=audit.read_text(); counts={m:int(n) for m,n in re.findall(r'^MODULE\t(\S+)\t(\d+)$',s,re.M)}
a=re.search(r'^ALL\t(\d+)\tPRIVATE\t(\d+)\tGENERATED\t(\d+)$',s,re.M)
assert a and a.groups()==('5','0','1') and sum(counts.values())==5 and set(counts)==set(mods[:-1])
assert 'ORIGINAL_ROUND_START_DATA_NO_EXTRA_VALUE_OR_RANGE_INPUT_STD3_SAFETY_PASS' in s
assert 'ACTUAL_START_DATA_NOT_EXIT_CLEARING_EMBEDDING_OR_DET' in s
assert json.loads((r/'TARGET_FREEZE.json').read_text())['source_sha256']==sha(r/'source/OriginalRoundStartTarget.lean')
cd=r.parents[2]; roots=[pathlib.Path(p) for p in config['LEAN_PATH'].split(':')]
suppliers=[('c00b3a4821f36d7db8d751e3fc68e79e31359f0f',cd/'research/git_codex/actual_round_mixed_position_transport',['OriginalRoundPreparationMain','RoundTransportDifferential']),('268fc73b8c31a3bdf5f209545a5e0f918de140c4',cd/'research/git_codex/actual_native_start_data',['NativeStartMain','NativeStartCore']),('0d80b748c2fcff692c7b88079ed5c31b8b0818d9',pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/actual_round_lens_source'),['RoundLensHomeomorph','RoundLensNativeRank'])]
pins=[]
for commit,scope,names in suppliers:
 for m in names:
  src=scope/'source'/(m+'.lean'); rel='research/git_codex/'+scope.name+'/source/'+m+'.lean'
  assert subprocess.check_output(['git','show',commit+':'+rel],cwd=cd)==src.read_bytes()
  obj=next((p/(m+'.olean') for p in roots if (p/(m+'.olean')).exists()),None);assert obj
  good=[]
  for p in (scope/'build').glob(m+'-*.json'):
   j=json.loads(p.read_text())
   if j['exit_code']==0 and j['source_sha256']==sha(src) and j['olean_sha256']==sha(obj):good.append(p)
  assert good,m
  pins.append({'module':m,'proof_commit':commit,'source':str(src),'source_sha256':sha(src),'resolved_object':str(obj),'object_sha256':sha(obj),'matching_successful_receipt':str(sorted(good)[-1])})
(r/'SOURCE_PINS.json').write_text(json.dumps({'mode':'Bounded fixed supplier pin checks, no rebuild or old-bank review','suppliers':pins},indent=2)+'\n')
result={'schema':'freedman4d/original-round-start-administrative-seal/v1','status':'EXISTING_AUTHOR_EVIDENCE_VERIFIED','recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'verification_mode':'Administrative reuse of source-bound successful receipts; no Lean invocation or new semantic review','official_lean_executable':config['lean'],'current_modules':current,'owned_declaration_counts':counts,'owned_declarations_total':5,'private_declarations':0,'generated_declarations':1,'audit_module_declarations':0,'std3_safety':True,'final_zero_warnings':True,'target_freeze_unchanged':True,'attempts':attempts,'source_pins_file':'SOURCE_PINS.json','internally_discharged':['actual δ/beta point-value correspondence','actual δ/beta native derivative-range equality','original lens-interior membership of each round interior parameter'],'preserved_original_inputs':['ProtectedGenericDisk','RichBoundaryGeometry','original fixed normal slices and sphere-sheet arc conditions'],'limits':['No mathematical Lean source edits or new builds during administration','No independent semantic review or old-library census','Actual StartData at every fixed-sphere interior hit; no ExitData or actual clearing conclusion','No embedded disk, dual, DET or unconditional original Freedman theorem claim']}
(r/'VERIFICATION.json').write_text(json.dumps(result,indent=2)+'\n')
print('PASS: five current modules, ALL5/std3/safety, private0/generated1, zero final warnings, exact frozen target, fixed supplier commits')
