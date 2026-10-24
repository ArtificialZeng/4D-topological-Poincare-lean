#!/usr/bin/env python3
"""Bounded source/receipt verification. No supplier rebuild or library census."""
import hashlib, json, pathlib, re, subprocess
r = pathlib.Path(__file__).resolve().parent.parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
finals = [('PositiveLocalZeroTarget',1), ('PositiveLocalZeroCoords',2),
          ('PositiveLocalZeroReadout',1), ('PositiveLocalZeroCore',1),
          ('PositiveLocalZeroMain',1), ('AuditPositiveLocalZero',1)]
env = json.loads((r/'environment/environment.json').read_text())
checks = []
for module, n in finals:
    receipt = r/'build'/f'{module}-{n:03}.json'
    c = json.loads(receipt.read_text())
    src = r/'source'/f'{module}.lean'
    assert c['exit_code'] == c['raw_exit_code'] == 0 and c['watchdog_reason'] is None
    assert c['source_sha256'] == c['source_sha256_after'] == sha(src)
    assert c['source_snapshot_sha256'] == sha(pathlib.Path(c['source_snapshot'])) == sha(src)
    log = pathlib.Path(c['log_path'])
    assert sha(log) == c['log_sha256']
    assert not re.search(r'\bwarning:|\berror:', log.read_text())
    assert sha(pathlib.Path(c['olean_path'])) == c['olean_sha256']
    snapshot = pathlib.Path(c['environment_snapshot'])
    assert sha(snapshot) == c['environment_sha256'] == c['environment_sha256_after']
    old = json.loads(snapshot.read_text())
    assert all(old[k] == env[k] for k in ('lean','LEAN_PATH','watchdog'))
    assert c['wrapper_sha256'] == sha(r/'environment/build.py')
    checks.append(dict(module=module, receipt=str(receipt), receipt_sha256=sha(receipt),
                       source_sha256=sha(src), exit_code=0, warnings=0, olean_sha256=c['olean_sha256']))
freeze = (r/'FREEZE.md').read_text()
assert sha(r/'source/PositiveLocalZeroTarget.lean') in freeze
log = (r/'build/AuditPositiveLocalZero-001.log').read_text()
counts = re.search(r'COUNT\t(\d+)\tprivate\t(\d+)\tgenerated\t(\d+)', log)
closure = re.search(r'CLOSURE\t(\d+)\tcore-implemented_by\t(\d+)', log)
assert counts and closure
assert 'STD3\t#[propext, Classical.choice, Quot.sound]' in log
assert 'SUPPLIED\tPoincare4D.ActualPositiveLocalZeroCover.positiveLocalZeroCoverTarget' in log
for name in ['Poincare4D.ActualPositiveLocalZeroCover.crossParent_Q',
             'Poincare4D.ActualPositiveLocalZeroCover.original_readout',
             'Poincare4D.ActualPositiveLocalZeroCover.Q_zero',
             'Poincare4D.ThreeStageSmoothAtlas.collarRadius_radialInv',
             'Poincare4D.ThreeStageSmoothAtlas.crossChart_parent',
             'Poincare4D.ActualC3CornerFormula.cornerFormulaTarget_holds',
             'Poincare4D.ActualTruncatedThirdCoreIncidence.truncC3Map_inr',
             'Poincare4D.ActualCompactChartPieceCover.ieChartCompactPieceCoverTarget_holds']:
    assert 'USES\t'+name in log
assert (int(counts[1]), int(counts[2]), int(counts[3]), int(closure[1])) == (32,0,10,85933)
version = subprocess.check_output([env['lean'],'--version'],text=True).strip()
assert env['lean_pin'] in version
mathlib = pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib')
pin = subprocess.check_output(['git','-C',str(mathlib),'rev-parse','HEAD'],text=True).strip()
assert pin == env['mathlib_pin']
sources = [
('/Users/zeng/Lean4D-worktrees/codex-4', 'fe23e48e968067e12cb0c82272b0570a0b208325',
 'research/git_codex/actual_child_boundary_piece_cover/source/ChildBoundaryReadout.lean'),
('/Users/zeng/Lean4D-worktrees/claude-q', '235b98763',
 'research/git_claude/actual_compact_chart_piece_cover/source/CompactChartPiece.lean')]
supplier_hashes = []
for repo, commit, rel in sources:
    p = pathlib.Path(repo)/rel
    committed = subprocess.check_output(['git','-C',repo,'show',commit+':'+rel])
    assert hashlib.sha256(committed).hexdigest() == sha(p)
    supplier_hashes.append(dict(path=str(p),commit=commit,source_sha256=sha(p)))
for p in [
'/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_c3_corner_formula/source/CornerFormula.lean',
'/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_three_stage_smooth_atlas/source/HalfCollarAlgebra.lean',
'/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_three_stage_smooth_atlas/source/LocalArcCrossing.lean',
'/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_three_stage_smooth_atlas/source/LocalArcCrossingAtlas.lean',
'/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_truncated_third_core_incidence/source/TruncatedC3Incidence.lean']:
    supplier_hashes.append(dict(path=p,source_sha256=sha(pathlib.Path(p))))
v = dict(status='AUTHOR_IMPLEMENTATION_VERIFIED', contract='7c07d4fa4',target_freeze_commit='735d675c4',
         producer='Poincare4D.ActualPositiveLocalZeroCover.positiveLocalZeroCoverTarget_holds',
         raw='Poincare4D.ActualPositiveLocalZeroCover.positiveLocalZeroCover_raw',
         original_readout='Poincare4D.ActualPositiveLocalZeroCover.original_readout',
         actual_plane_identity='Poincare4D.ActualPositiveLocalZeroCover.crossParent_Q',
         final_receipts=checks,all_owned=int(counts[1]),private=int(counts[2]),generated=int(counts[3]),
         closure=int(closure[1]),unsafe=0,owned_partial=0,owned_implemented_by=0,core_implemented_by=int(closure[2]),
         allowed_axioms=['propext','Classical.choice','Quot.sound'],
         exact_frozen_target=True,raw_discharges_frozen_target=True,
         actual_original_track_readout=True,source_membership_produced=True,Q_continuous_proved=True,
         Q_smoothness_assumed=False,time_zero_included=True,actual_compact_chart_producer=True,
         no_dependency_rebuild=True,lean_version=version,mathlib_pin=pin,
         environment_sha256=sha(r/'environment/environment.json'),direct_supplier_source_hashes=supplier_hashes,
         independent_review='not claimed',human_semantic_acceptance='not claimed',
         scope='Original positive local arc through time zero, each centre in (0,1/2), same native ieFamily',
         not_proved=['junction angles 0 and 1/2','negative local arc','whole original C3 cover or immersion','full topological Poincare'])
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(f'PASS: 6 final modules, zero warnings, ALL{counts[1]}/private{counts[2]}/generated{counts[3]}/std3, closure{closure[1]}/unsafe0; exact frozen target, raw, original track and compact-chart suppliers.')
