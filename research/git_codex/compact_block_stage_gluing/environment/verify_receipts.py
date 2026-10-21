#!/usr/bin/env python3
"""Verify final source-bound receipts without rebuilding unchanged libraries."""
import collections
import hashlib
import json
import pathlib
import re

root = pathlib.Path(__file__).resolve().parent.parent
hashof = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
modules = ['CompactBlockStageTarget', 'CompactBlockStageCore',
           'CompactBlockStageConsumer', 'GateCompactBlockStage']
finals = []
attempts = []
for module in modules:
    files = sorted((root / 'build').glob(module + '-*.json'))
    assert files, module
    for file in files:
        old = json.loads(file.read_text())
        for path_key, hash_key in [('source_snapshot', 'source_snapshot_sha256'),
                                   ('log_path', 'log_sha256'),
                                   ('environment_snapshot', 'environment_sha256')]:
            assert hashof(pathlib.Path(old[path_key])) == old[hash_key], (file, path_key)
        attempts.append(dict(receipt=str(file), exit_code=old['exit_code'],
                             watchdog_reason=old['watchdog_reason']))
    file = files[-1]
    data = json.loads(file.read_text())
    assert data['exit_code'] == 0 and data['watchdog_reason'] is None, file
    assert data['source_sha256'] == data['source_sha256_after'] == hashof(
        root / 'source' / (module + '.lean')), file
    assert data['environment_sha256'] == data['environment_sha256_after'] == hashof(
        root / 'environment/environment.json'), file
    assert data['wrapper_sha256'] == hashof(root / 'environment/build.py'), file
    assert data['olean_sha256'] == hashof(pathlib.Path(data['olean_path'])), file
    finals.append(dict(module=module, receipt=str(file),
                       source_sha256=data['source_sha256'],
                       olean_sha256=data['olean_sha256'],
                       peak_rss_bytes=data['peak_rss_bytes']))

assert set(p.stem for p in (root / 'source').glob('*.lean')) == set(modules)
freeze = json.loads((root / 'environment/target-freeze-002.json').read_text())
assert freeze['sha256'] == finals[0]['source_sha256']
gate = json.loads(pathlib.Path(finals[-1]['receipt']).read_text())
log = pathlib.Path(gate['log_path']).read_text()
counts = collections.Counter()
names = set()
generated = private = 0
for line in log.splitlines():
    if not line.startswith('AUDIT\t'):
        continue
    _, module, name, is_private, is_generated, axioms = line.split('\t')
    assert name not in names
    names.add(name)
    counts[module] += 1
    private += is_private == 'true'
    generated += is_generated == 'true'
    dependencies = set(re.findall(r'[A-Za-z_][A-Za-z_0-9.]*', axioms))
    assert dependencies <= {'propext', 'Classical.choice', 'Quot.sound'}, (name, dependencies)
assert counts == {'CompactBlockStageTarget': 28, 'CompactBlockStageCore': 32,
                  'CompactBlockStageConsumer': 3}, counts
assert '\nCOUNT\t63\n' in log
assert '\nGATE_CURRENT\tGateCompactBlockStage\t0\n' in log
assert '\nSTD3\t#[propext, Classical.choice, Quot.sound]\n' in log

original = pathlib.Path('/Users/zeng/Lean4D-worktrees/codex/research/git_codex/'
                        'universe_actual_puncture_smoothing/ActualProductEndpointUniverse.lean')
old_text = original.read_text()
new_text = (root / 'source/CompactBlockStageConsumer.lean').read_text()
old_binder = old_text[old_text.index('(product : ∀'):old_text.index(
    '      Nonempty (CappedCylinder')].replace('(product : ∀', '(charts : ∀', 1)
new_binder = new_text[new_text.index('(charts : ∀'):new_text.index(
    '      ActualCompactBlockCharts p U)')]
assert old_binder == new_binder, 'Original endpoint hypotheses changed'

toolchain = json.loads((root / 'environment/toolchain.json').read_text())
assert toolchain['exit_code'] == 0
assert '4.35.0,' in toolchain['stdout'] and 'Release' in toolchain['stdout']
assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in toolchain['stdout']
config = json.loads((root / 'environment/environment.json').read_text())
assert toolchain['lean_sha256'] == hashof(pathlib.Path(config['lean']))

result = dict(status='AUTHOR_VERIFIED_CONDITIONAL_Q1', final_receipts=finals,
              all_attempts=attempts, audited_declarations=len(names),
              module_counts=dict(counts), generated_declarations=generated,
              private_declarations=private, gate_current_declarations=0,
              allowed_axioms=['propext', 'Classical.choice', 'Quot.sound'],
              original_endpoint_hypotheses_byte_equal=True,
              endpoint_source=str(original), endpoint_source_sha256=hashof(original),
              actual_geometry_residual='Poincare4D.CompactBlockStage.ActualCompactBlockCharts p U',
              no_original_poincare_completion_claim=True,
              verification_script_sha256=hashof(pathlib.Path(__file__)))
(root / 'verification.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(dict(status=result['status'], audited_declarations=len(names),
                      module_counts=dict(counts), generated_declarations=generated,
                      private_declarations=private,
                      original_endpoint_hypotheses_byte_equal=True,
                      receipt=str(root / 'verification.json')), indent=2))
