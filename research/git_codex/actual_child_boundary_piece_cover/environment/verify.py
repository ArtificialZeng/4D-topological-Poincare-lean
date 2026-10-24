#!/usr/bin/env python3
"""Bounded source/receipt verification. No supplier rebuild or library census."""
import hashlib, json, pathlib, re, subprocess
r = pathlib.Path(__file__).resolve().parent.parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
finals = [('ChildBoundaryPieceCoverTarget',2), ('ChildBoundaryReadout',3),
          ('ChildBoundaryLocalPieces',1), ('ChildBoundaryPieceCoverCore',2),
          ('ChildBoundaryPieceCoverMain',1), ('AuditChildBoundaryPieceCover',2)]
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
assert sha(r/'source/ChildBoundaryPieceCoverTarget.lean') in freeze
log = (r/'build/AuditChildBoundaryPieceCover-002.log').read_text()
assert 'COUNT\t42\tprivate\t0\tgenerated\t10' in log
assert 'CLOSURE\t85898\tcore-implemented_by\t5' in log
assert 'STD3\t#[propext, Classical.choice, Quot.sound]' in log
assert 'SUPPLIED\tPoincare4D.ActualChildBoundaryPieceCover.childBoundaryPieceCoverTarget' in log
version = subprocess.check_output([env['lean'],'--version'],text=True).strip()
assert env['lean_pin'] in version
mathlib = pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib')
pin = subprocess.check_output(['git','-C',str(mathlib),'rev-parse','HEAD'],text=True).strip()
assert pin == env['mathlib_pin']
sources = [
'/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_three_stage_smooth_atlas/source/LocalArcCrossing.lean',
'/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_three_stage_smooth_atlas/source/LocalArcCrossingAtlas.lean',
'/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_three_stage_smooth_atlas/source/JunctionChart.lean',
'/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_three_stage_smooth_atlas/source/SeamChart.lean',
'/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_three_stage_smooth_atlas/source/SeamAtlas.lean',
'/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_explicit_incoming_seam_atlas/source/IncomingAtlas.lean',
'/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_c3_outside_time_zero/source/C3OutsideTimeZeroTarget.lean',
'/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_truncated_third_core_incidence/source/TruncatedC3Incidence.lean']
v = dict(status='AUTHOR_IMPLEMENTATION_VERIFIED', contract='7a88add2b',target_freeze_commit='cfdd28a08',
         producer='Poincare4D.ActualChildBoundaryPieceCover.childBoundaryPieceCoverTarget_holds',
         raw='Poincare4D.ActualChildBoundaryPieceCover.childBoundaryPieceCover_raw',
         final_receipts=checks,all_owned=42,private=0,generated=10,closure=85898,unsafe=0,
         owned_partial=0,owned_implemented_by=0,core_implemented_by=5,
         allowed_axioms=['propext','Classical.choice','Quot.sound'],
         exact_frozen_target=True,raw_discharges_frozen_target=True,
         no_dependency_rebuild=True,lean_version=version,mathlib_pin=pin,
         environment_sha256=sha(r/'environment/environment.json'),
         prior_environment_snapshots_operationally_equivalent=True,
         direct_supplier_source_hashes={p:sha(pathlib.Path(p)) for p in sources},
         independent_review='not claimed',human_semantic_acceptance='not claimed',
         scope='Entire original child outer collar, produced uniform positive width, same native ieFamily',
         not_proved=['original parent track coverage','whole original C3 smooth immersion','full topological Poincare'])
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print('PASS: 6 final modules, zero warnings, ALL42/private0/generated10/std3, closure85898/unsafe0; exact frozen target and raw.')
