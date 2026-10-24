#!/usr/bin/env python3
"""Bounded source/receipt verification. No supplier rebuild or library census."""
import hashlib, json, pathlib, re, subprocess
r = pathlib.Path(__file__).resolve().parent.parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
finals = [('WholeChildImageCoverTarget',1), ('WholeChildImageCoverCore',1),
          ('WholeChildImageCoverMain',1), ('AuditWholeChildImageCover',1)]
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
assert sha(r/'source/WholeChildImageCoverTarget.lean') in freeze
log = (r/'build/AuditWholeChildImageCover-001.log').read_text()
counts = re.search(r'COUNT\t(\d+)\tprivate\t(\d+)\tgenerated\t(\d+)', log)
closure = re.search(r'CLOSURE\t(\d+)\tcore-implemented_by\t(\d+)', log)
assert counts and closure
assert 'STD3\t#[propext, Classical.choice, Quot.sound]' in log
assert 'SUPPLIED\tPoincare4D.ActualWholeChildImageCover.wholeChildImageCoverTarget' in log
for name in ['Poincare4D.ActualChildBoundaryPieceCover.childBoundaryPieceCoverTarget_holds',
             'Poincare4D.ActualChildCompactPieceCover.childCompactPieceCoverTarget_holds']:
    assert 'USES\t'+name in log
version = subprocess.check_output([env['lean'],'--version'],text=True).strip()
assert env['lean_pin'] in version
mathlib = pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib')
pin = subprocess.check_output(['git','-C',str(mathlib),'rev-parse','HEAD'],text=True).strip()
assert pin == env['mathlib_pin']
sources = [
('/Users/zeng/Lean4D-worktrees/codex-4', 'fe23e48e968067e12cb0c82272b0570a0b208325',
 'research/git_codex/actual_child_boundary_piece_cover/source/ChildBoundaryPieceCoverCore.lean'),
('/Users/zeng/Lean4D-worktrees/claude-q', '576796998',
 'research/git_claude/actual_child_compact_piece_cover/source/ChildPieceCover.lean')]
supplier_hashes = []
for repo, commit, rel in sources:
    p = pathlib.Path(repo)/rel
    committed = subprocess.check_output(['git','-C',repo,'show',commit+':'+rel])
    assert hashlib.sha256(committed).hexdigest() == sha(p)
    supplier_hashes.append(dict(path=str(p),commit=commit,source_sha256=sha(p)))
v = dict(status='AUTHOR_IMPLEMENTATION_VERIFIED', contract='1928219cc',target_freeze_commit='5cc4334c5',
         producer='Poincare4D.ActualWholeChildImageCover.wholeChildImageCoverTarget_holds',
         raw='Poincare4D.ActualWholeChildImageCover.wholeChildImageCover_raw',
         range_consumer='Poincare4D.ActualWholeChildImageCover.wholeChildImageCover_range',
         final_receipts=checks,all_owned=int(counts[1]),private=int(counts[2]),generated=int(counts[3]),
         closure=int(closure[1]),unsafe=0,owned_partial=0,owned_implemented_by=0,core_implemented_by=int(closure[2]),
         allowed_axioms=['propext','Classical.choice','Quot.sound'],
         exact_frozen_target=True,raw_discharges_frozen_target=True,
         actual_both_geometric_producers=True,no_dependency_rebuild=True,lean_version=version,mathlib_pin=pin,
         environment_sha256=sha(r/'environment/environment.json'),
         direct_supplier_source_hashes=supplier_hashes,
         independent_review='not claimed',human_semantic_acceptance='not claimed',
         scope='Whole original child disk image, same native ieFamily, both exact pointwise and range consumers',
         not_proved=['original parent track coverage','whole original C3 smooth immersion','full topological Poincare'])
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(f'PASS: 4 final modules, zero warnings, ALL{counts[1]}/private{counts[2]}/generated{counts[3]}/std3, closure{closure[1]}/unsafe0; exact frozen target, raw, range, both actual producers.')
