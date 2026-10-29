#!/usr/bin/env python3
"""Verify the full physical factory; keep the separate global orientation unsupplied."""
import json,pathlib,hashlib,re,subprocess
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
config=root/'environment/environment.json'
e=json.loads(config.read_text());parent=json.loads((root/'environment/parent_environment.json').read_text())
assert e['LEAN_PATH']==str(root/'objects')+':'+parent['LEAN_PATH']
assert e['explicit_module_aliases']==parent['explicit_module_aliases']
mods=['OriginalIncomingOrientationTarget','IncomingNativeOrientationCore','IncomingParentDeterminantCore','IncomingOrientationProbe','AuditIncomingOrientationPartial','IncomingChildDeterminantTarget','IncomingChildDeterminantCore','AuditIncomingChildOrientation','IncomingChildInverseTarget','IncomingChildInverseCore','AuditIncomingChildInverse','IncomingSeamSignsTarget','IncomingSeamInverseCalculusCore','IncomingChildSeamCore','IncomingParentSeamCore','AuditIncomingSeamSigns','IncomingChildCrossTarget','IncomingChildCrossCore','AuditIncomingChildCross','IncomingJunctionParentTarget','IncomingJunctionParentCore','AuditIncomingJunctionParent','OldJunctionParentTarget','OldJunctionParentCore','AuditOldJunctionParent','IncomingPositiveCompatibilityTarget','PhysicalPositiveCompatibilityCore','IncomingJunctionSeamPositiveCore','OldPositiveCompatibilityTarget','OldParentSeamInverseCore','OldJunctionSeamPositiveCore','AuditPhysicalSeamCompatibility','CrossParentPhysicalTarget','CrossParentInversePhysicalCore','IncomingRootCrossPositiveCore','OldRootCrossPositiveCore','AuditPhysicalRootCross','JunctionCrossPositiveTarget','IncomingJunctionCrossPositiveCore','OldJunctionCrossPositiveCore','AuditPhysicalJunctionCross','CP3BasePositiveTarget','CP3PositiveCompatibilityTools','IncomingCP3BasePositiveCore','OldCP3BasePositiveCore','AuditPhysicalCP3Base','JunctionJunctionPositiveTarget','PositiveCompatibilityCompositionCore','IncomingJunctionJunctionPositiveCore','OldJunctionJunctionPositiveCore','AuditPhysicalJunctionJunction','IncomingPositivePhysicalChangesTarget','PhysicalFamilyAssemblyTools','OutsideSeamPositiveAssembly','LocalArcPositiveAssembly','SeamPositiveAssembly','IncomingNewPositiveAssembly','IncomingPositivePhysicalChangesMain','AuditIncomingPositivePhysicalChanges']
final=[]
for m in mods:
 f=sorted((root/'build').glob(m+'-*.json'))[-1];d=json.loads(f.read_text())
 assert d['exit_code']==0 and not d.get('watchdog_reason'),f
 for key,p in [('source_sha256',root/'source'/(m+'.lean')),('source_sha256_after',root/'source'/(m+'.lean')),('source_snapshot_sha256',pathlib.Path(d['source_snapshot'])),('log_sha256',pathlib.Path(d['log_path'])),('olean_sha256',pathlib.Path(d['olean_path'])),('environment_sha256',config),('environment_sha256_after',config),('environment_sha256',pathlib.Path(d['environment_snapshot'])),('wrapper_sha256',root/'environment/build.py')]:
  assert sha(p)==d[key],(m,key)
 log=pathlib.Path(d['log_path']).read_text();assert not re.search(r'warning:|error:|sorryAx',log),m
 final.append({'module':m,'receipt':str(f.relative_to(root)),'source_sha256':d['source_sha256'],'olean_sha256':d['olean_sha256'],'warnings':0})
seam='research/git_codex/actual_original_incoming_orientation/source/IncomingSeamSignsTarget.lean'
assert subprocess.check_output(['git','show','a6865f61a:'+seam],cwd=root)==(root/'source/IncomingSeamSignsTarget.lean').read_bytes()
inverse='research/git_codex/actual_original_incoming_orientation/source/IncomingChildInverseTarget.lean'
assert subprocess.check_output(['git','show','6277b857f:'+inverse],cwd=root)==(root/'source/IncomingChildInverseTarget.lean').read_bytes()
child='research/git_codex/actual_original_incoming_orientation/source/IncomingChildDeterminantTarget.lean'
assert subprocess.check_output(['git','show','caaf0dd91:'+child],cwd=root)==(root/'source/IncomingChildDeterminantTarget.lean').read_bytes()
raw='research/git_codex/actual_original_incoming_orientation/source/OriginalIncomingOrientationTarget.lean'
assert subprocess.check_output(['git','show','02274239d:'+raw],cwd=root)==(root/'source/OriginalIncomingOrientationTarget.lean').read_bytes()
cross='research/git_codex/actual_original_incoming_orientation/source/IncomingChildCrossTarget.lean'
assert subprocess.check_output(['git','show','9cf26f042:'+cross],cwd=root)==(root/'source/IncomingChildCrossTarget.lean').read_bytes()
junction='research/git_codex/actual_original_incoming_orientation/source/IncomingJunctionParentTarget.lean'
assert subprocess.check_output(['git','show','9a34ab44b:'+junction],cwd=root)==(root/'source/IncomingJunctionParentTarget.lean').read_bytes()
old_junction='research/git_codex/actual_original_incoming_orientation/source/OldJunctionParentTarget.lean'
assert subprocess.check_output(['git','show','2e88fe5c2:'+old_junction],cwd=root)==(root/'source/OldJunctionParentTarget.lean').read_bytes()
for name,commit in [('IncomingPositiveCompatibilityTarget','8a5f12433'),('OldPositiveCompatibilityTarget','a31b32736')]:
 path='research/git_codex/actual_original_incoming_orientation/source/'+name+'.lean'
 assert subprocess.check_output(['git','show',commit+':'+path],cwd=root)==(root/'source'/(name+'.lean')).read_bytes()
cross_physical='research/git_codex/actual_original_incoming_orientation/source/CrossParentPhysicalTarget.lean'
assert subprocess.check_output(['git','show','119fde0ef:'+cross_physical],cwd=root)==(root/'source/CrossParentPhysicalTarget.lean').read_bytes()
junction_cross='research/git_codex/actual_original_incoming_orientation/source/JunctionCrossPositiveTarget.lean'
assert subprocess.check_output(['git','show','ea314956a:'+junction_cross],cwd=root)==(root/'source/JunctionCrossPositiveTarget.lean').read_bytes()
cp3_base='research/git_codex/actual_original_incoming_orientation/source/CP3BasePositiveTarget.lean'
assert subprocess.check_output(['git','show','63f50c891:'+cp3_base],cwd=root)==(root/'source/CP3BasePositiveTarget.lean').read_bytes()
junction_junction='research/git_codex/actual_original_incoming_orientation/source/JunctionJunctionPositiveTarget.lean'
assert subprocess.check_output(['git','show','404593a6a:'+junction_junction],cwd=root)==(root/'source/JunctionJunctionPositiveTarget.lean').read_bytes()
physical='research/git_codex/actual_original_incoming_orientation/source/IncomingPositivePhysicalChangesTarget.lean'
assert subprocess.check_output(['git','show','6bd02114e:'+physical],cwd=root)==(root/'source/IncomingPositivePhysicalChangesTarget.lean').read_bytes()
log=(root/'build/AuditIncomingPositivePhysicalChanges-001.log').read_text()
match=re.search(r'PHYSICAL_ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',log);assert match
assert 'UNSUPPLIED Poincare4D.ActualOriginalIncomingOrientation.originalIncomingOrientationTarget' in log
assert 'NO_REJECTED_NATIVE_INTERIOR_ALIAS' in log
assert 'PHYSICAL_SUPPLIED Poincare4D.ActualOriginalIncomingOrientation.incomingPositivePhysicalChangesTarget_holds Poincare4D.ActualOriginalIncomingOrientation.incomingPositivePhysicalChangesTarget' in log
assert len(re.findall(r'^OVERLAP_SUPPLIED ',log,re.M))==23
assert 'CHILD_SUPPLIED Poincare4D.ActualOriginalIncomingOrientation.childCoordinateSeamOrientationTarget_holds' in log
bindings=[]
for scope,modules in [('actual_three_stage_smooth_atlas',['LocalAtlas','SeamJacobian','SeamCoords','JunctionChart','SeamChart','JunctionFormula','JunctionBlend','JunctionChart','JunctionCompat','LocalArcCrossingAtlas','OutsideSeamAtlas','BlockAtlas','KinkCharts','SeamAtlas','MarkedAtlas']),('actual_explicit_incoming_seam_atlas',['IncomingAtlas','IncomingCompat','IncomingJunctionChart','IncomingSeamChart','IncomingCrossing','IncomingCrossingAtlas'])]:
 base=pathlib.Path('/Users/zeng/Lean4D-worktrees/claude/research/git_claude')/scope
 for m in modules:
  f=sorted((base/'build').glob(m+'-*.json'))[-1];d=json.loads(f.read_text());assert d['exit_code']==0 and not d.get('watchdog_kill')
  assert sha(base/'source'/(m+'.lean'))==d['source_sha256']==d['source_sha256_after']==sha(pathlib.Path(d['source_snapshot']))
  assert sha(pathlib.Path(d['olean_path']))==d['olean_sha256'];assert sha(pathlib.Path(d['log_path']))==d['log_sha256']
  actual=next(pathlib.Path(p)/(m+'.olean') for p in e['LEAN_PATH'].split(':') if (pathlib.Path(p)/(m+'.olean')).exists())
  assert actual==pathlib.Path(d['olean_path'])
  bindings.append({'module':m,'receipt':str(f),'source_sha256':d['source_sha256'],'olean_sha256':d['olean_sha256']})
extra=json.loads((root/'environment/extra_providers.json').read_text())
for x in extra:
 f=pathlib.Path(x['receipt']);d=json.loads(f.read_text())
 assert sha(f)==x['receipt_sha256'] and d['exit_code']==0 and not d.get('watchdog_reason')
 assert sha(pathlib.Path(x['source']))==x['source_sha256']==d['source_sha256']==d['source_sha256_after']==sha(pathlib.Path(d['source_snapshot']))
 assert sha(pathlib.Path(x['object']))==x['object_sha256']==d['olean_sha256']==sha(pathlib.Path(x['effective_unique_object']))
 assert sha(pathlib.Path(d['log_path']))==d['log_sha256']
 assert not re.search(r'warning:|error:|sorryAx',pathlib.Path(d['log_path']).read_text())
 actual=next(pathlib.Path(p)/(x['module']+'.olean') for p in e['LEAN_PATH'].split(':') if (pathlib.Path(p)/(x['module']+'.olean')).exists())
 assert actual==pathlib.Path(x['effective_unique_object'])
out={'status':'AUTHOR_VALIDATED_FULL_ACTUAL_INCOMING_POSITIVE_PHYSICAL_CHANGES','full_physical_raw_freeze':'6bd02114e','full_physical_raw_unchanged':True,'full_physical_target_supplied':True,'full_physical_producer':'Poincare4D.ActualOriginalIncomingOrientation.incomingPositivePhysicalChangesTarget_holds','global_original_orientation_target_supplied':False,'global_original_orientation_still_unsupplied':True,'raw_freeze':'02274239d','raw_unchanged':True,'all_owned':'ALL'+match[1]+'/private'+match[2]+'/generated'+match[3]+'/closure'+match[4]+'/std3','actual_supplier_edges':len(re.findall(r'^USES ',log,re.M)),'no_rejected_native_interior_alias':True,'final_zero_warning_modules':final,'actual_input_bindings':bindings,'extra_unique_compiled_provider_bindings':extra,'remaining':'No physical assembly work remains. Root owns the separate final original native orientation application; no original orientation producer is claimed by this scope.','child_raw_freeze':'caaf0dd91','exact_child_target_supplied':True,'inverse_raw_freeze':'6277b857f','exact_actual_overlap_targets_supplied':23,'junction_junction_raw_freeze':'404593a6a','cp3_base_raw_freeze':'63f50c891','junction_cross_raw_freeze':'ea314956a','cross_physical_raw_freeze':'119fde0ef','positive_compatibility_raw_freezes':['8a5f12433','a31b32736'],'old_junction_raw_freeze':'2e88fe5c2','junction_parent_raw_freeze':'9a34ab44b','child_cross_raw_freeze':'9cf26f042','seam_raw_freeze':'a6865f61a','verification_scope':'full physical factory and cumulative owned math; separate original orientation not claimed','original_theorem_proved':False}
(root/'VERIFICATION.json').write_text(json.dumps(out,indent=2)+'\n')
print(out['all_owned'],len(final),'zero-warning modules','FULL PHYSICAL FACTORY SUPPLIED; GLOBAL ORIENTATION UNSUPPLIED')
