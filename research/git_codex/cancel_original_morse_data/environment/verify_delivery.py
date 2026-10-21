#!/usr/bin/env python3
"""Source-bound validation of the three checkpoints and actual final assembly."""
import collections
import datetime
import hashlib
import json
import pathlib
import re

root = pathlib.Path(__file__).resolve().parent.parent
hashof = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
modules = ['CancelOriginalMorseTarget', 'CancelOriginalSublevels', 'CancelOriginalAmbient',
           'CancelOriginalOpenEndsCore', 'CancelOriginalMorseFinalTarget',
           'CancelOriginalMorseFinal', 'CancelOriginalMorseConsumer', 'AuditCancelOriginalMorse']
finals = []
attempts = []
for module in modules:
    files = sorted((root / 'build').glob(module + '-*.json'))
    assert files, module
    for file in files:
        r = json.loads(file.read_text())
        for path_key, hash_key in [('source_snapshot', 'source_snapshot_sha256'),
                                   ('log_path', 'log_sha256'),
                                   ('environment_snapshot', 'environment_sha256')]:
            assert hashof(pathlib.Path(r[path_key])) == r[hash_key], (file, path_key)
        attempts.append(dict(receipt=str(file), exit_code=r['exit_code'],
                             watchdog_reason=r['watchdog_reason']))
    file = files[-1]
    r = json.loads(file.read_text())
    assert r['exit_code'] == 0 and r['watchdog_reason'] is None, file
    assert r['source_sha256'] == r['source_sha256_after'] == hashof(
        root / 'source' / (module + '.lean')), file
    assert r['environment_sha256'] == r['environment_sha256_after'], file
    assert r['wrapper_sha256'] == hashof(root / 'environment/build.py'), file
    assert r['olean_sha256'] == hashof(pathlib.Path(r['olean_path'])), file
    finals.append(dict(module=module, receipt=str(file), source_sha256=r['source_sha256'],
                       olean_sha256=r['olean_sha256'], environment_sha256=r['environment_sha256'],
                       peak_rss_bytes=r['peak_rss_bytes']))
assert set(p.stem for p in (root / 'source').glob('*.lean')) == set(modules)
assert finals[-1]['environment_sha256'] == hashof(root / 'environment/environment.json')
freeze = json.loads((root / 'environment/target-freeze.json').read_text())
assert freeze['sha256'] == finals[0]['source_sha256']
source = pathlib.Path(freeze['original_data_source'])
assert freeze['original_data_source_sha256'] == hashof(source)
literal = root / 'environment/OriginalMorseData.literal.txt'
assert freeze['original_data_literal_sha256'] == hashof(literal)
txt = source.read_text()
assert txt[txt.index('structure OriginalMorseData'):txt.index('\ndef RegularAt')] == literal.read_text()
freeze_final = json.loads((root / 'environment/final-target-freeze.json').read_text())
assert freeze_final['sha256'] == finals[4]['source_sha256']
raw_final = (root / 'source/CancelOriginalMorseFinalTarget.lean').read_text().split(
    'def cancelOriginalMorseTarget : Prop :=', 1)[1]
assert 'singlePairOpenEndTarget' not in raw_final
assert 'OriginalMorseData U (assemble g f) f₀ f₁' in raw_final

for file in sorted(root.glob('CHECKPOINT*.json')):
    cp = json.loads(file.read_text())
    for rec in cp.get('receipts', []):
        assert rec['sha256'] == hashof(pathlib.Path(rec['path']))
    if 'receipt' in cp:
        assert cp['receipt_sha256'] == hashof(pathlib.Path(cp['receipt']))

root_refs = json.loads((root / 'environment/root-open-end-supplier.json').read_text())
for rec in root_refs:
    assert rec['receipt_sha256'] == hashof(pathlib.Path(rec['receipt']))
    assert rec['source_sha256'] == hashof(pathlib.Path(rec['source']))
    assert rec['olean_sha256'] == hashof(pathlib.Path(rec['olean']))

gate = json.loads(pathlib.Path(finals[-1]['receipt']).read_text())
log = pathlib.Path(gate['log_path']).read_text()
counts = collections.Counter()
names = set()
generated = private = 0
for line in log.splitlines():
    if not line.startswith('AUDIT\t'):
        continue
    _, module, name, is_private, is_generated, axioms = line.split('\t')
    assert name not in names and module in modules
    names.add(name)
    counts[module] += 1
    generated += is_generated == 'true'
    private += is_private == 'true'
    assert set(re.findall(r'[A-Za-z_][A-Za-z_0-9.]*', axioms)) <= {
        'propext', 'Classical.choice', 'Quot.sound'}, (name, axioms)
assert set(counts) == set(modules[:-1]), counts
for module, count in counts.items():
    assert f'\nMODULE\t{module}\t{count}\n' in log
assert f'\nCOUNT\t{len(names)}\n' in log
assert '\nGATE_CURRENT\tAuditCancelOriginalMorse\t0\n' in log
assert '\nSTD3\t#[propext, Classical.choice, Quot.sound]\n' in log

tool = json.loads((root / 'environment/toolchain.json').read_text())
cfg = json.loads((root / 'environment/environment.json').read_text())
assert tool['exit_code'] == 0 and '4.35.0,' in tool['stdout'] and 'Release' in tool['stdout']
assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in tool['stdout']
assert tool['lean_sha256'] == hashof(pathlib.Path(cfg['lean']))

result = dict(status='AUTHOR_VERIFIED_SELECTED_PAIR_ORIGINAL_MORSE_PRESERVATION',
    verified_at=datetime.datetime.now(datetime.timezone.utc).isoformat(), final_receipts=finals,
    all_attempts=attempts, audited_declarations=len(names), module_counts=dict(counts),
    private_declarations=private, generated_declarations=generated, gate_current_declarations=0,
    allowed_axioms=['propext', 'Classical.choice', 'Quot.sound'],
    three_checkpoints=[str(p) for p in sorted(root.glob('CHECKPOINT*.json'))],
    original_morse_data_literal_unchanged=True, frozen_targets_unchanged=True,
    temporary_core_input='singlePairOpenEndTarget, retained explicitly in conditional Core',
    actual_final_discharges_temporary_input=True,
    actual_supplier='Poincare4D.NativeRelativeCriticalSwap.NativeOpenEndPair.nativeOpenEndPairTarget_holds',
    final='Poincare4D.NativeRelativeCriticalSwap.CancelOriginalMorse.cancelOriginalMorseTarget_holds',
    actual_consumer='Poincare4D.NativeRelativeCriticalSwap.CancelOriginalMorse.actualCountableInputsConsumer',
    residual_scope=['actual all-pair selection', 'disjoint locally finite window scheduling',
                    'global normalization/2-3 presentation', 'DET/Casson and geometric cancellation',
                    'same-W product and original Poincare theorem'],
    verification_script_sha256=hashof(pathlib.Path(__file__)))
(root / 'verification.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({key: result[key] for key in ['status', 'audited_declarations', 'module_counts',
    'private_declarations', 'generated_declarations', 'actual_final_discharges_temporary_input']}, indent=2))
