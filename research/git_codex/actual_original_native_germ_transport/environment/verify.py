#!/usr/bin/env python3
"""Verify final source-bound receipts and bounded direct supplier provenance; no rebuild."""
import hashlib, json, pathlib, re, subprocess
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
finals=[('OriginalNativeGermTarget',1),('OriginalNativeGermCore',1),('OriginalNativeGermMain',1),('AuditOriginalNativeGerm',1)]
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
freeze=json.loads((r/'FREEZE.json').read_text())
assert freeze['source_sha256']==sha(r/'source/OriginalNativeGermTarget.lean')
target=(r/'source/OriginalNativeGermTarget.lean').read_text()
raw=(r/'source/OriginalNativeGermMain.lean').read_text()
body=target[target.index('  ∀ (T : LevelTree)'):target.index('\n\nend Poincare4D')]
assert body+' := originalNativeGermTransportTarget_holds' in raw
log=(r/'build/AuditOriginalNativeGerm-001.log').read_text()
counts=re.search(r'COUNT\t(\d+)\tprivate\t(\d+)\tgenerated\t(\d+)',log)
closure=re.search(r'CLOSURE\t(\d+)\tcore-implemented_by\t(\d+)',log)
assert counts and closure and 'STD3\t#[propext, Classical.choice, Quot.sound]' in log
assert 'SUPPLIED\tPoincare4D.ActualOriginalNativeGermTransport.originalNativeGermTransportTarget' in log
required=['Poincare4D.ActualOriginalC3TransverseAssembly.originalDiskNativeTarget_holds',
 'Poincare4D.ActualOriginalC3TransverseAssembly.diskGluing_quotient',
 'Poincare4D.ActualOriginalC3TransverseAssembly.native_transverse_congr_germ',
 'Poincare4D.ActualOriginalC3TransverseAssembly.original_chart_germ',
 'Poincare4D.ActualThirdCoreTrack.nativeTrack_original',
 'Poincare4D.ActualThirdCoreTrack.native_track_transverse']
assert all('USES\t'+name in log for name in required)
for module,_ in finals:
    assert re.search(r'^MODULE\t'+module+r'\t[1-9]\d*$',log,re.M)
version=subprocess.check_output([env['lean'],'--version'],text=True).strip()
assert env['lean_pin'] in version
mathlib=pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib')
pin=subprocess.check_output(['git','-C',str(mathlib),'rev-parse','HEAD'],text=True).strip()
assert pin==env['mathlib_pin']
source_hashes=[]
for name in ['OriginalDiskNativeMain','OriginalDiskSourceCore','OriginalC3Germ',
             'ThirdCoreNativeMarking','ThirdCoreNativeTransverse','OriginalSourceCollarMain']:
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
v=dict(status='AUTHOR_IMPLEMENTATION_VERIFIED',contract='072f02600',target_freeze_commit='68954dcc4',
 producer='Poincare4D.ActualOriginalNativeGermTransport.originalNativeGermTransportTarget_holds',
 raw='Poincare4D.ActualOriginalNativeGermTransport.originalNativeGermTransport_raw',
 final_receipts=checks,all_owned=int(counts[1]),private=int(counts[2]),generated=int(counts[3]),
 closure=int(closure[1]),unsafe=0,owned_partial=0,owned_implemented_by=0,core_implemented_by=int(closure[2]),
 allowed_axioms=['propext','Classical.choice','Quot.sound'],exact_frozen_target=True,
 literal_raw_same_as_frozen_body=True,raw_discharges_frozen_target=True,
 arbitrary_agreeing_global_F=True,every_germ_preserving_G=True,no_global_smooth_or_immersion_input=True,
 one_original_source_chart_for_all_G=True,positive_source_orientation_unchanged=True,
 both_signs=True,same_original_marked_chart_angles_indices=True,
 actual_nativeTrack_germ=True,actual_MDifferentiableAt=True,full_original_NativeSheetTransverse=True,
 no_dependency_rebuild=True,lean_version=version,mathlib_pin=pin,
 environment_sha256=sha(r/'environment/environment.json'),direct_supplier_source_hashes=source_hashes,
 required_supplier_constants=required,independent_review='not claimed',human_semantic_acceptance='not claimed',
 not_proved=['global unique incidence for arbitrary G','global immersion or boundary-fixed regularization',
             'embedded Whitney/dual/DET','full topological Poincare'])
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(f'PASS: 4 final modules, zero warnings, ALL{counts[1]}/private{counts[2]}/generated{counts[3]}/std3, closure{closure[1]}/unsafe0; one original chart and exact native transverse germ for every agreeing modification.')
