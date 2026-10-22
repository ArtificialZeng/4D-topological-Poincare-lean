#!/usr/bin/env python3
"""Validate source-bound existing receipts without rebuilding dependencies."""
import pathlib,json,hashlib,re,subprocess,datetime
r=pathlib.Path(__file__).resolve().parent; cd=r.parents[2]
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
mods=['RoundExitRegularityTarget','RoundExitRegularityCore','RoundExitRegularityMain','RoundExitRegularityRaw','AuditRoundExitRegularity']
cfg=json.loads((r/'environment/environment.json').read_text()); current=[]; attempts=[]
for p in sorted((r/'build').glob('*.json')):
 j=json.loads(p.read_text()); log=pathlib.Path(j['log_path'])
 if not log.exists():log=p.with_suffix('.output.txt')
 assert sha(log)==j['log_sha256']
 assert sha(j['source_snapshot'])==j['source_snapshot_sha256']==j['source_sha256']==j['source_sha256_after']
 assert sha(j['environment_snapshot'])==j['environment_sha256']==j['environment_sha256_after']==sha(r/'environment/environment.json')
 assert sha(r/'environment/build.py')==j['wrapper_sha256']
 attempts.append({'receipt':str(p.relative_to(r)),'exit_code':j['exit_code'],'warnings':len(re.findall(r'\bwarning:',log.read_text()))})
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
 assert j['command'][0]==cfg['lean'] and j['cwd']==str(r) and str(src) in j['command']
 current.append({'module':m,'source_sha256':sha(src),'object_sha256':j['olean_sha256'],'receipt':str(p.relative_to(r)),'receipt_sha256':sha(p)})
audit=r/'build/AuditRoundExitRegularity-001.log'
if not audit.exists():audit=r/'build/AuditRoundExitRegularity-001.output.txt'
s=audit.read_text(); counts={m:int(n) for m,n in re.findall(r'^MODULE\t(\S+)\t(\d+)$',s,re.M)}
a=re.search(r'^ALL\t(\d+)\tPRIVATE\t(\d+)\tGENERATED\t(\d+)$',s,re.M);assert a
assert sum(counts.values())==int(a[1]) and set(counts)==set(mods[:-1])
assert 'SAME_B_ALPHA_FIXED_EXIT_REGULARITY_RAW_STD3_SAFETY_PASS' in s
assert 'EXIT_EXCEPTION_AVOIDANCE_AND_RANK_NOT_EXITDATA_CLEARING_OR_DET' in s
assert json.loads((r/'TARGET_FREEZE.json').read_text())['source_sha256']==sha(r/'source/RoundExitRegularityTarget.lean')
germ=subprocess.check_output(['git','rev-parse','5d841813^{commit}'],cwd=cd,text=True).strip()
pins=[]
for commit,scope,names in [('c00b3a4821f36d7db8d751e3fc68e79e31359f0f','actual_round_mixed_position_transport',['RoundTransportGeometry','RoundTransportDifferential']),('6b6cd30208831943336505655dbbb01ef3982864','actual_original_round_start_assembly',['OriginalRoundStartRaw']),(germ,'actual_round_exit_germ',['RoundExitGermCore'])]:
 for m in names:
  rel=f'research/git_codex/{scope}/source/{m}.lean';src=cd/rel
  assert subprocess.check_output(['git','show',commit+':'+rel],cwd=cd)==src.read_bytes()
  obj=next((pathlib.Path(p)/(m+'.olean') for p in cfg['LEAN_PATH'].split(':') if (pathlib.Path(p)/(m+'.olean')).exists()),None);assert obj
  pins.append({'module':m,'source':str(src),'source_sha256':sha(src),'proof_commit':commit,'resolved_object':str(obj),'object_sha256':sha(obj)})
(r/'SOURCE_PINS.json').write_text(json.dumps({'suppliers':pins,'no_dependency_rebuild':True},indent=2)+'\n')
j={'schema':'freedman4d/actual-round-exit-regularity/v1','status':'AUTHOR_VERIFIED','recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'official_lean_executable':cfg['lean'],'current_modules':current,'owned_declaration_counts':counts,'owned_declarations_total':int(a[1]),'private_declarations':int(a[2]),'generated_declarations':int(a[3]),'audit_module_declarations':0,'std3_safety':True,'zero_warnings_final_builds':True,'target_freeze_unchanged':True,'attempts':attempts,'failed_attempts':[x for x in attempts if x['exit_code']!=0],'source_pins':'SOURCE_PINS.json','limits':['Author proof candidate; independent semantic review pending','Same original ProtectedGenericDisk B and same alpha throughout','Actual source smooth/formula/rank hypotheses retained; no successful exit cleanliness or embedded disk premise','No ExitData, actual clearing, embedding, dual, DET or original Freedman theorem conclusion','No dependency rebuild or old-bank census']}
(r/'VERIFICATION.json').write_text(json.dumps(j,indent=2)+'\n')
print('PASS',a[1],'owned declarations; std3/safety; current source/receipt/object bytes; unchanged target')
