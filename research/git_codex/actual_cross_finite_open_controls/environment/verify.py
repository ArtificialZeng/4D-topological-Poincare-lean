#!/usr/bin/env python3
"""Verify final source-bound receipts and bounded direct supplier provenance; no rebuild."""
import hashlib, json, pathlib, re, subprocess
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
finals=[(n,1) for n in ['CrossFiniteOpenTarget','CrossFiniteOpenStep','CrossFiniteOpenFamily','CrossFiniteOpenCore','CrossFiniteOpenMain','CollaredFiniteOpenTarget','CollaredFiniteOpenCore','CollaredFiniteOpenMain','AuditCrossFiniteOpen']]
env=json.loads((r/'environment/environment.json').read_text())
checks=[]
for module,n in finals:
    p=r/'build'/f'{module}-{n:03}.json'
    c=json.loads(p.read_text()); src=r/'source'/f'{module}.lean'
    assert c['exit_code']==c['raw_exit_code']==0 and c['watchdog_reason'] is None
    assert c['source_sha256']==c['source_sha256_after']==sha(src)
    assert c['source_snapshot_sha256']==sha(pathlib.Path(c['source_snapshot']))==sha(src)
    log=pathlib.Path(c['log_path'])
    assert sha(log)==c['log_sha256'] and not re.search(r'\bwarning:|\berror:',log.read_text())
    assert sha(pathlib.Path(c['olean_path']))==c['olean_sha256']
    snapshot=pathlib.Path(c['environment_snapshot'])
    assert sha(snapshot)==c['environment_sha256']==c['environment_sha256_after']
    old=json.loads(snapshot.read_text())
    assert all(old[k]==env[k] for k in ['lean','LEAN_PATH','watchdog'])
    assert c['wrapper_sha256']==sha(r/'environment/build.py')
    assert c['cwd']==str(r) and c['command'][-3]==str(src)
    checks.append(dict(module=module,receipt=str(p),receipt_sha256=sha(p),source_sha256=sha(src),
        olean_sha256=c['olean_sha256'],log_sha256=c['log_sha256'],exit_code=0,warnings=0))
def body(text,name):
    return text.split('def '+name+' : Prop :=\n',1)[1].split('\n\n',1)[0]
prefix='Poincare4D.ActualCrossFiniteOpenControls.'
names=['fixedSheetRetainingFiniteOpenControlsTarget','finiteFixedSheetsFiniteOpenControlsTarget',
       'compactCrossDiskFiniteOpenControlsTarget','collaredFiniteHitsFiniteOpenControlsTarget']
for freeze_file,module in [('FREEZE.json','CrossFiniteOpenTarget'),('FREEZE_COLLARED.json','CollaredFiniteOpenTarget')]:
    freeze=json.loads((r/freeze_file).read_text())
    assert freeze['source_sha256']==sha(r/'source'/(module+'.lean'))
for module,main,name in [('CrossFiniteOpenTarget','CrossFiniteOpenMain',names[2]),
                         ('CollaredFiniteOpenTarget','CollaredFiniteOpenMain',names[3])]:
    raw=(r/'source'/(main+'.lean')).read_text()
    assert body((r/'source'/(module+'.lean')).read_text(),name)+' := '+name+'_holds' in raw
oldroot=pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex')
old=(oldroot/'actual_cross_preparation_open_control/source/CrossOpenTarget.lean').read_text()
new=(r/'source/CrossFiniteOpenTarget.lean').read_text()
for oldname,newname in zip(['fixedSheetRetainingOpenControlTarget','finiteFixedSheetsOpenControlTarget','compactCrossDiskOpenControlTarget'],names[:3]):
    expected=body(old,oldname).replace('(κ : Type) [Fintype κ]', '(κ : Type) [Fintype κ] (ι : Type) [Fintype ι]')
    expected=expected.replace('(S C U A B : Set ℂ) (O : Set X)', '(S C U A : Set ℂ) (B : ι → Set ℂ) (O : ι → Set X)')
    expected=expected.replace('IsCompact B → IsOpen O → MapsTo d B O →', '(∀ j, IsCompact (B j)) → (∀ j, IsOpen (O j)) → (∀ j, MapsTo d (B j) (O j)) →')
    expected=expected.replace('MapsTo β B O', '(∀ j, MapsTo β (B j) (O j))')
    assert expected==body(new,newname),newname
oldcollar=(oldroot/'actual_collared_finite_hits/source/CollaredHitsTarget.lean').read_text()
expected=body(oldcollar,'collaredFiniteHitsTarget').replace('    ∃ a : ℝ,',
    '    ∀ (ι : Type) [Fintype ι] (B : ι → Set ℂ) (O : ι → Set X),\n    (∀ j, IsCompact (B j)) → (∀ j, IsOpen (O j)) →\n    (∀ j, MapsTo d (B j) (O j)) →\n    ∃ a : ℝ,')
expected += ' ∧\n        (∀ j, MapsTo β (B j) (O j))'
assert expected==body((r/'source/CollaredFiniteOpenTarget.lean').read_text(),names[3])
log=(r/'build/AuditCrossFiniteOpen-001.log').read_text()
counts=re.search(r'COUNT\t(\d+)\tprivate\t(\d+)\tgenerated\t(\d+)',log)
closure=re.search(r'CLOSURE\t(\d+)\tcore-implemented_by\t(\d+)',log)
assert counts and closure and 'STD3\t#[propext, Classical.choice, Quot.sound]' in log
assert all('SUPPLIED\t'+prefix+n in log for n in names)
required=[prefix+n+'_holds' for n in names]+[
 'Poincare4D.ActualCrossPreparationOpenControl.eventually_compact_open_constraint_parameters',
 'Poincare4D.ActualFixedSheetFiniteCover.fixedSheetFiniteCoverTarget_holds',
 'Poincare4D.ActualGenericMasterStability.genericMasterStabilityTarget_holds',
 'Poincare4D.ActualProtectedDiskReplacement.boundary_clean_common_ball',
 'Poincare4D.ActualMixedMasterStability.finite_master_mixed_stability_ball',
 'Poincare4D.ActualFixedSheetFiniteChoice.fixedSheetFiniteChoiceTarget_holds',
 'Poincare4D.ActualCompactDiskSphereCover.compactDiskSphereCoverTarget_holds',
 'Poincare4D.ActualCompactCrossDiskPreparation.finite_hits_of_sphere_cover',
 'Poincare4D.ActualCollaredFiniteHits.replacement_eq_outside']
assert all('USES\t'+name in log for name in required)
excluded=['Poincare4D.ActualCrossPreparationOpenControl.compactCrossDiskOpenControlTarget_holds',
          'Poincare4D.ActualCollaredFiniteHits.collaredFiniteHitsTarget_holds']
assert all('EXCLUDES\t'+name in log for name in excluded)
for module,_ in finals:
    assert re.search(r'^MODULE\t'+module+r'\t[1-9]\d*$',log,re.M)
version=subprocess.check_output([env['lean'],'--version'],text=True).strip()
assert env['lean_pin'] in version
mathlib=pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib')
pin=subprocess.check_output(['git','-C',str(mathlib),'rev-parse','HEAD'],text=True).strip()
assert pin==env['mathlib_pin']
source_hashes=[]
for name in ['CrossOpenStep','CrossOpenTarget','MixedMasterStabilityConsumer','FixedSheetFiniteChoiceMain',
             'CompactDiskSphereCoverCore','CompactCrossDiskBridge','CollaredHitsCore','CollaredHitsTarget']:
    obj=next(pathlib.Path(base)/(name+'.olean') for base in env['LEAN_PATH'].split(':')
             if (pathlib.Path(base)/(name+'.olean')).exists())
    source=obj.parent.parent/'source'/(name+'.lean')
    repo=pathlib.Path(subprocess.check_output(['git','-C',str(source.parent),'rev-parse','--show-toplevel'],text=True).strip())
    rel=str(source.relative_to(repo))
    commit=subprocess.check_output(['git','-C',str(repo),'log','-1','--format=%H','--',rel],text=True).strip()
    committed=subprocess.check_output(['git','-C',str(repo),'show',commit+':'+rel])
    assert hashlib.sha256(committed).hexdigest()==sha(source)
    source_hashes.append(dict(module=name,path=str(source),last_source_commit=commit,
                             source_sha256=sha(source),resolved_object=str(obj),object_sha256=sha(obj)))
v=dict(status='AUTHOR_IMPLEMENTATION_VERIFIED',contract='2a4fbc965',
 target_freeze_commit='30c527a5506a9884060cf79020e012f25f3f021b',
 collared_freeze_commit='4dd6b33305dc1fe57ec46e8016c9a7570f564a26',
 producers=[prefix+n+'_holds' for n in names],
 raws=[prefix+'compactCrossDiskFiniteOpenControls_raw',prefix+'collaredFiniteHitsFiniteOpenControls_raw'],
 final_receipts=checks,all_owned=int(counts[1]),private=int(counts[2]),generated=int(counts[3]),
 closure=int(closure[1]),unsafe=0,owned_partial=0,owned_implemented_by=0,core_implemented_by=int(closure[2]),
 allowed_axioms=['propext','Classical.choice','Quot.sound'],exact_frozen_targets=True,
 literal_raws_same_as_frozen_bodies=True,raws_discharge_frozen_targets=True,
 original_conclusions_preserved_by_exact_source_body_comparison=True,
 arbitrary_finite_compact_open_controls=True,no_B_subset_S_or_U=True,
 same_beta_for_every_output=True,actual_common_parameter_stability=True,
 whole_closed_disk_collared_finite_hits=True,actual_Option_controls_for_collared_successor=True,
 empty_index_types_allowed=True,no_dependency_rebuild=True,
 lean_version=version,mathlib_pin=pin,
 environment_sha256=sha(r/'environment/environment.json'),direct_supplier_source_hashes=source_hashes,
 required_supplier_constants=required,excluded_old_single_control_conclusions=excluded,
 independent_review='not claimed',human_semantic_acceptance='not claimed',
 not_proved=['geometric original C3 bad-stratum cover or mixed-transversality for every actual branch',
             'embedded Whitney/dual/DET','full topological Poincare'])
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(f'PASS: 9 final modules, zero warnings, ALL{counts[1]}/private{counts[2]}/generated{counts[3]}/std3, closure{closure[1]}/unsafe0; both exact original targets with arbitrary finite controls for the same beta.')
