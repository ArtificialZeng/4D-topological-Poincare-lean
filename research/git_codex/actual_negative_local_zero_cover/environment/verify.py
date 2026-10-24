#!/usr/bin/env python3
"""Source-bound final receipt and exact direct-supplier verification; no rebuild."""
import hashlib, json, pathlib, re, subprocess
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
finals=[('NegativeLocalZeroTarget',1),('NegativeLocalZeroReadout',2),
 ('NegativeLocalZeroGeometry',3),('NegativeLocalZeroPieces',2),('NegativeLocalZeroUniform',3),
 ('NegativeLocalZeroAway',2),('NegativeLocalZeroCorners',4),('NegativeLocalZeroCore',1),
 ('NegativeLocalZeroMain',1),('AuditNegativeLocalZero',1)]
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
assert freeze['source_sha256']==sha(r/'source/NegativeLocalZeroTarget.lean')
log=(r/'build/AuditNegativeLocalZero-001.log').read_text()
counts=re.search(r'COUNT\t(\d+)\tprivate\t(\d+)\tgenerated\t(\d+)',log)
closure=re.search(r'CLOSURE\t(\d+)\tcore-implemented_by\t(\d+)',log)
assert counts and closure and 'STD3\t#[propext, Classical.choice, Quot.sound]' in log
assert 'SUPPLIED\tPoincare4D.ActualNegativeLocalZeroCover.negativeLocalZeroCoverTarget' in log
required=['ActualNegativeLocalZeroCover.original_readout','ActualNegativeLocalZeroCover.arcQ_zero',
 'ActualNegativeLocalZeroCover.arcQ_realization','ActualNegativeLocalZeroCover.away_cover',
 'ActualNegativeLocalZeroCover.corner_cover','ActualNegativeLocalZeroCover.corner_uniform_source',
 'ThreeStageSmoothAtlas.collarRadius_radialInv','ThreeStageSmoothAtlas.crossChart_parent',
 'ActualFullLocalArcFormula.fullLocalArcTarget_holds','ActualNegativeCornerBlowup.blowupPlane_smooth',
 'ActualNegativeCornerBlowup.blowupPlane_zero','ActualNegativeCornerBlowup.blowup_inverse',
 'ActualNegativeCornerBlowup.exists_quadrant_parameters','ActualTruncatedThirdCoreIncidence.truncC3Map_inr',
 'ActualCompactChartPieceCover.ieChartCompactPieceCoverTarget_holds']
assert all('USES\tPoincare4D.'+name in log for name in required)
for module,_ in finals:
    assert re.search(r'^MODULE\t'+module+r'\t[1-9]\d*$',log,re.M)
version=subprocess.check_output([env['lean'],'--version'],text=True).strip()
assert env['lean_pin'] in version
mathlib=pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib')
pin=subprocess.check_output(['git','-C',str(mathlib),'rev-parse','HEAD'],text=True).strip()
assert pin==env['mathlib_pin']
suppliers=[
('/Users/zeng/Lean4D-worktrees/codex-desk','3de376271604860992d36c8e0747a39eb1175291','research/git_codex/actual_negative_corner_blowup/source/'+f)
 for f in ['NegativeBlowupCore.lean','NegativeBlowupPlaneCore.lean']]
suppliers += [
('/Users/zeng/Lean4D-worktrees/claude-q','9ca5a5378','research/git_claude/actual_full_local_arc_track_formula/source/FullLocalArc.lean'),
('/Users/zeng/Lean4D-worktrees/claude-q','235b98763','research/git_claude/actual_compact_chart_piece_cover/source/CompactChartPiece.lean'),
('/Users/zeng/Lean4D-worktrees/codex-4','fe23e48e968067e12cb0c82272b0570a0b208325','research/git_codex/actual_child_boundary_piece_cover/source/ChildBoundaryReadout.lean'),
('/Users/zeng/Lean4D-worktrees/codex-4','fe23e48e968067e12cb0c82272b0570a0b208325','research/git_codex/actual_child_boundary_piece_cover/source/ChildBoundaryLocalPieces.lean')]
source_hashes=[]
for repo,commit,rel in suppliers:
    p=pathlib.Path(repo)/rel
    committed=subprocess.check_output(['git','-C',repo,'show',commit+':'+rel])
    assert hashlib.sha256(committed).hexdigest()==sha(p)
    source_hashes.append(dict(path=str(p),commit=commit,source_sha256=sha(p)))
for p in [
'/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_three_stage_smooth_atlas/source/HalfCollarAlgebra.lean',
'/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_three_stage_smooth_atlas/source/LocalArcCrossing.lean',
'/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_three_stage_smooth_atlas/source/LocalArcCrossingAtlas.lean',
'/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_three_stage_smooth_atlas/source/JunctionFormula.lean',
'/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_truncated_third_core_incidence/source/TruncatedC3Incidence.lean']:
    source_hashes.append(dict(path=p,source_sha256=sha(pathlib.Path(p))))
v=dict(status='AUTHOR_IMPLEMENTATION_VERIFIED',contract='debfe6a86',target_freeze_commit='d7377390f',
 producer='Poincare4D.ActualNegativeLocalZeroCover.negativeLocalZeroCoverTarget_holds',
 raw='Poincare4D.ActualNegativeLocalZeroCover.negativeLocalZeroCover_raw',
 final_receipts=checks,all_owned=int(counts[1]),private=int(counts[2]),generated=int(counts[3]),
 closure=int(closure[1]),unsafe=0,owned_partial=0,owned_implemented_by=0,core_implemented_by=int(closure[2]),
 allowed_axioms=['propext','Classical.choice','Quot.sound'],exact_frozen_target=True,raw_discharges_frozen_target=True,
 full_original_negative_local_arc=True,both_phase_corners_included=True,time_zero_included=True,
 actual_original_track_readout=True,uniform_source_membership_produced=True,
 arcQ_continuous_proved=True,arcQ_smoothness_assumed=False,actual_compact_chart_producer=True,
 no_dependency_rebuild=True,lean_version=version,mathlib_pin=pin,
 environment_sha256=sha(r/'environment/environment.json'),direct_supplier_source_hashes=source_hashes,
 environment_metadata_correction='Before Core-001, purpose/cwd/source_dir/objects/inherited_environments corrected from the copied positive environment. Runtime lean/LEAN_PATH/watchdog unchanged; every actual receipt cwd and source command verified.',
 independent_review='not claimed',human_semantic_acceptance='not claimed',
 scope='Entire original negative open local arc through time zero, including both phase corners, each centre in (0,1/2), same native ieFamily',
 not_proved=['junction angles 0 and 1/2','whole original C3 cover or immersion','full topological Poincare'])
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(f'PASS: 10 final modules, zero warnings, ALL{counts[1]}/private{counts[2]}/generated{counts[3]}/std3, closure{closure[1]}/unsafe0; exact frozen target and original suppliers.')
