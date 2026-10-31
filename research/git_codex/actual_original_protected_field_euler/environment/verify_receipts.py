#!/usr/bin/env python3
"""Verify fresh original-only actual field consumer, full frozen ledger and honest provider boundaries."""
from pathlib import Path
import datetime,hashlib,json,re,subprocess
root=Path(__file__).resolve().parent.parent;base=root.parent;repo=root.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
cfg=root/'environment/environment.json';env=json.loads(cfg.read_text());parent=json.loads((root/'environment/parent_environment.json').read_text());paths=list(map(Path,env['LEAN_PATH'].split(':')))
assert env['watchdog']==parent['watchdog'] and env['watchdog']['timeout_seconds']==240 and env['watchdog']['rss_limit_bytes']==8589934592
assert env['explicit_module_aliases']==parent['explicit_module_aliases']
assert env['LEAN_PATH'].split(':')==env['new_nonshadowing_providers']+parent['LEAN_PATH'].split(':')
for prefix in env['new_nonshadowing_providers'][1:]:
 for obj in Path(prefix).rglob('*.olean'):
  frag=obj.relative_to(prefix);assert not any((Path(old)/frag).exists() for old in parent['LEAN_PATH'].split(':'))
def first(m):return next(p/(m.replace('.','/')+'.olean') for p in paths if (p/(m.replace('.','/')+'.olean')).exists())
def binding(m,scope):
 src=scope/'source'/(m+'.lean');obj=first(m);matches=[]
 for p in (scope/'build').glob(m+'-*.json'):
  d=json.loads(p.read_text())
  if d['exit_code']==0 and d['source_sha256']==sha(src) and d.get('olean_sha256')==sha(obj):matches.append((p,d))
 assert matches,('no current successful source/object receipt',m,scope)
 p,d=max(matches,key=lambda x:x[0].name)
 assert d['source_sha256_after']==sha(src)==d['source_snapshot_sha256']==sha(Path(d['source_snapshot']))
 assert sha(Path(d['log_path']))==d['log_sha256'] and sha(Path(d['olean_path']))==sha(obj)
 if 'environment_snapshot' in d:
  assert sha(Path(d['environment_snapshot']))==d['environment_sha256']
 else:
  assert m=='RealizedCutTarget' and scope.name=='actual_realized_plumbing_cut'
  assert sha(Path(d['environment']))==d['environment_sha256'] and d['timeout_seconds']==240
 assert d.get('watchdog_reason') is None and not d.get('timed_out')
 logtext=Path(d['log_path']).read_text()
 assert not re.search(r'error:|sorryAx',logtext),m
 warns=len(re.findall(r'(?m)^.*\.lean:\d+:\d+: warning:',logtext))
 if warns:
  assert m=='RealizedCutTarget' and scope.name=='actual_realized_plumbing_cut' and warns==1
  assert 'warning: Variable name `hS` is not explicitly referenced.' in logtext
 return dict(module=m,source=str(src),source_sha256=sha(src),receipt=str(p),receipt_sha256=sha(p),source_snapshot=d['source_snapshot'],log=d['log_path'],log_sha256=d['log_sha256'],effective_object=str(obj),object_sha256=sha(obj),warnings=warns,environment_snapshot=d.get('environment_snapshot'),environment_sha256=d['environment_sha256'],inherited_receipt_limitation=(None if 'environment_snapshot' in d else 'RealizedCutTarget historical source/post/snapshot/log/object receipt has current matching environment hash, but no archived environment snapshot or modern live RSS-watchdog evidence; one retained historical unused hS warning; not a fresh zero-warning author compile'))
mods=['OriginalProtectedFieldTarget','OriginalProtectedFieldCore','OriginalProtectedFieldMain','OriginalProtectedFieldConsumer','AuditOriginalProtectedField']
owned=[]
for m in mods:
 row=binding(m,root);d=json.loads(Path(row['receipt']).read_text());assert sha(cfg)==d['environment_sha256_after']==d['environment_sha256'];assert d['wrapper_sha256']==sha(root/'environment/build.py');assert first(m)==root/'objects'/(m+'.olean');assert subprocess.run(['git','check-ignore','--quiet',row['log']],cwd=root).returncode==1;owned.append(row)
freeze=(root/'environment/raw_freeze_commit.txt').read_text().strip();raw=root/'source/OriginalProtectedFieldTarget.lean'
assert subprocess.check_output(['git','-C',str(repo),'show',freeze+':'+str(raw.relative_to(repo))])==raw.read_bytes()
pins=json.loads((root/'environment/provider_git_pins.json').read_text())
# Inspect all selected actual providers from both accepted branches, then their joining suppliers.
provider_specs={}
for scope,key in [('actual_same_g_protected_normal_field','selected_provider_pins'),('actual_original_global_push_off','explicit_source_bound_providers'),('actual_same_g_variable_field_euler','explicit_source_bound_providers')]:
 v=json.loads((base/scope/'VERIFICATION.json').read_text())
 for row in v[key]:
  p=Path(row['source']);provider_specs[row['module']]=p.parent.parent
for scope,ms in {'actual_same_g_protected_normal_field':['SameGProtectedFieldTarget','SameGProtectedFieldSeed','SameGProtectedFieldRegular','SameGProtectedFieldCore','SameGProtectedFieldMain'],'actual_original_global_push_off':['OriginalGlobalPushOffTarget','OriginalGlobalPushOffCore','OriginalGlobalPushOffMain','OriginalGlobalPushOffConsumer'],'actual_original_incoming_orientation_assembly':['OriginalIncomingOrientationAssemblyTarget','OriginalIncomingOrientationAssemblyCore','OriginalIncomingOrientationMain'],'actual_original_incoming_orientation':['IncomingPositivePhysicalChangesMain']}.items():
 for m in ms:provider_specs[m]=base/scope
providers=[]
for m,scope in sorted(provider_specs.items()):
 row=binding(m,scope);src=Path(row['source'])
 if src.is_relative_to(repo):
  commit=pins.get(scope.name)
  if not commit:commit=subprocess.check_output(['git','-C',str(repo),'log','-1','--format=%H','--',str(src.relative_to(repo))],text=True).strip()
  assert commit,('uncommitted provider source',src)
  assert subprocess.check_output(['git','-C',str(repo),'show',commit+':'+str(src.relative_to(repo))])==src.read_bytes(),src
  row.update(actual_source_git_commit=commit,git_source_bytes_match=True)
 providers.append(row)
# Whole old body, not a projection or shorthand definition.
old=(base/'actual_original_global_push_off/source/OriginalGlobalPushOffTarget.lean').read_text();new=raw.read_text()
oldnorm=old[old.index('def NormalizedRealizedWithGlobalPushOff'):old.index('\n/-- ENTIRE same-original ledger')]
newnorm=new[new.index('def NormalizedRealizedWithProtectedFieldEuler'):new.index('\n/-- ENTIRE same-original ledger')]
needle="        ∀ delta ∈ ball (0 : ℂ) E.epsilon, ∀ u ∈ disk, G'.H (u,delta) ∈ U)"
append='''        (∀ delta ∈ ball (0 : ℂ) E.epsilon, ∀ u ∈ disk, G'.H (u,delta) ∈ U) ∧
        ∀ (S : MarkedBoundarySolidTorus cap c β a)
          (R : MarkedBoundaryRefinement cap g C c β a S)
          (Dov : SameGMarkedOverlap cap g C P G' c β a S R U)
          (B : ProtectedAmbientCollar Dov) (M : MarkedBoundaryFrame cap c β)
          (D : NormalizedMarkedComparison cap P G' c β M),
          ∃ L : SameGProtectedNormalFieldData Dov B M D E,
            ∀ u ∈ disk, G'.H (u,L.h u) ∈ U)'''
assert newnorm.count(append)==1 and newnorm.replace(append,needle).replace('NormalizedRealizedWithProtectedFieldEuler','NormalizedRealizedWithGlobalPushOff')==oldnorm
oldready=old[old.index('def OriginalGlobalPushOffReady'):old.index('\n/-- Exact original-only upgrade')];newready=new[new.index('def OriginalProtectedFieldEulerReady'):new.index('\n/-- Exact original-only upgrade')]
assert newready.replace('OriginalProtectedFieldEulerReady','OriginalGlobalPushOffReady').replace('NormalizedRealizedWithProtectedFieldEuler','NormalizedRealizedWithGlobalPushOff')==oldready
consumer=(root/'source/OriginalProtectedFieldConsumer.lean').read_text()
for n,nextn in [('originalProtectedFieldEulerFromReadyTarget','originalProtectedFieldEulerPairTarget'),('originalProtectedFieldEulerPairTarget','originalProtectedFieldEulerForgetTarget')]:
 block=new[new.index('def '+n):new.index('def '+nextn)];body=block.split(': Prop :=',1)[1].strip();assert body in consumer
assert 'ActualSameGProtectedNormalField.actual_same_g_protected_normal_field' in consumer
main=(root/'source/OriginalProtectedFieldMain.lean').read_text();assert 'ActualOriginalIncomingOrientationAssembly.originalIncomingOrientationTarget_holds T hT w' in main
log=Path(owned[-1]['log']).read_text();counts=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3',log);assert counts
values=dict(zip(['all_owned','private','generated','actual_closure','actual_suppliers','exact_targets','literal_consumers'],map(int,counts.groups())));assert values['exact_targets']==4 and values['literal_consumers']==2
# Hard full-closure gate rejected every unknown constant; explicitly retain honest cache limits.
euler=json.loads((base/'actual_same_g_variable_field_euler/VERIFICATION.json').read_text());legacy=euler['preserved_legacy_alias'];assert sha(Path(legacy['source']))==legacy['source_sha256'] and sha(Path(legacy['effective_object']))==legacy['object_sha256'] and first(legacy['module'])==Path(legacy['effective_object'])
libs=json.loads((root/'environment/inherited_library_providers.json').read_text())
# Fields kept verbatim from the accepted inherited manifest, with no fresh-compile claim.
for row in euler['inherited_cached_library_providers']:
 for pathkey,hashkey in [('source','source_sha256'),('effective_object','object_sha256')]:
  if pathkey in row and hashkey in row:assert sha(Path(row[pathkey]))==row[hashkey]
attempts=[]
for p in sorted((root/'build').glob('*.json')):
 d=json.loads(p.read_text());attempts.append(dict(receipt=str(p),exit_code=d['exit_code'],watchdog_reason=d['watchdog_reason'],source_sha256=d['source_sha256']))
result=dict(status='PASS_FOUR_EXACT_RAW_TWO_LITERAL_FULL_OLD_LEDGER_OWNED_STD3_SAFETY_COMPLETE_ACTUAL_CLOSURE',checked_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),task='CX-ORIGINAL-PROTECTED-FIELD-EULER-20261101',raw_freeze_commit=freeze,accepted=owned,explicit_source_bound_providers=providers,provider_git_pins=pins,old_body_bytes=json.loads((root/'environment/OLD_BODY_BYTES.json').read_text()),preserved_legacy_alias=legacy,inherited_cached_library_providers=euler['inherited_cached_library_providers'],fresh_source_receipts_for_inherited_libraries_claimed=False,all_attempts_retained=attempts,failed_attempts=sum(d['exit_code']!=0 for d in attempts),guard_hits=sum(d['watchdog_reason'] is not None for d in attempts),guard_unchanged=env['watchdog'],explicit_aliases_unchanged=True,environment_sha256=sha(cfg),full_original_T_hT_w_field_Euler_same_U_consumer_proved=True,same_GD_E_cells_epsilon_Dov_B_M_D_retained=True,full_old_normalized_and_Ready_byte_preserved=True,no_seed_mask_global_field_finite_regular_Euler_orientation_success_input=True,prescribed_integer_zero_proved=False,Whitney_frame_identity_proved=False,full_original_theorem_proved=False,independent_semantic_review='NOT_PERFORMED_BY_AUTHOR_GATE',**values)
(root/'VERIFICATION.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({k:result[k] for k in ['status',*values,'failed_attempts','guard_hits']},indent=2));print('source_bound_providers',len(providers))
