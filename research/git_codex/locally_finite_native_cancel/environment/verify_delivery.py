#!/usr/bin/env python3
"""Verify the final source/objects, complete receipts and full ownership gate."""
import collections
import datetime
import hashlib
import json
import pathlib
import re

root = pathlib.Path(__file__).resolve().parent.parent
hashof = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
modules = ['NativeLocallyFiniteCancelTarget', 'NativeLocallyFiniteCancelCore',
           'NativeLocallyFiniteCancelProper', 'NativeLocallyFiniteCancelFinal',
           'NativeLocallyFiniteCancelConsumer', 'AuditNativeLocallyFiniteCancel']
config = root / 'environment/environment.json'
wrapper = root / 'environment/build.py'
finals = []
attempts = []
for module in modules:
    files = sorted((root / 'build').glob(module + '-*.json'))
    assert files, module
    for file in files:
        old = json.loads(file.read_text())
        for pkey, hkey in [('source_snapshot', 'source_snapshot_sha256'),
                          ('log_path', 'log_sha256'),
                          ('environment_snapshot', 'environment_sha256')]:
            assert hashof(pathlib.Path(old[pkey])) == old[hkey], (file, pkey)
        attempts.append(dict(receipt=str(file), exit_code=old['exit_code'],
                             watchdog_reason=old['watchdog_reason']))
    file = files[-1]
    data = json.loads(file.read_text())
    assert data['exit_code'] == 0 and data['watchdog_reason'] is None, file
    assert data['source_sha256'] == data['source_sha256_after'] == hashof(
        root / 'source' / (module + '.lean')), file
    assert data['environment_sha256'] == data['environment_sha256_after'] == hashof(config), file
    assert data['wrapper_sha256'] == hashof(wrapper), file
    assert data['olean_sha256'] == hashof(pathlib.Path(data['olean_path'])), file
    finals.append(dict(module=module, receipt=str(file), source_sha256=data['source_sha256'],
                       olean_sha256=data['olean_sha256'], peak_rss_bytes=data['peak_rss_bytes']))
assert set(p.stem for p in (root / 'source').glob('*.lean')) == set(modules)
freeze = json.loads((root / 'environment/target-freeze.json').read_text())
assert freeze['sha256'] == finals[0]['source_sha256']
checkpoint = json.loads((root / 'CHECKPOINT_CORE.json').read_text())
for rec in checkpoint['receipts']:
    assert rec['sha256'] == hashof(pathlib.Path(rec['path']))

gate_receipt = json.loads(pathlib.Path(finals[-1]['receipt']).read_text())
log = pathlib.Path(gate_receipt['log_path']).read_text()
counts = collections.Counter()
names = set()
generated = private = 0
for line in log.splitlines():
    if not line.startswith('AUDIT\t'):
        continue
    _, module, name, is_private, is_generated, axioms = line.split('\t')
    assert name not in names, name
    assert module in modules
    names.add(name)
    counts[module] += 1
    private += is_private == 'true'
    generated += is_generated == 'true'
    dependencies = set(re.findall(r'[A-Za-z_][A-Za-z_0-9.]*', axioms))
    assert dependencies <= {'propext', 'Classical.choice', 'Quot.sound'}, (name, dependencies)
assert set(counts) == set(modules[:-1]), counts
for module, count in counts.items():
    assert f'\nMODULE\t{module}\t{count}\n' in log
assert f'\nCOUNT\t{len(names)}\n' in log
assert '\nGATE_CURRENT\tAuditNativeLocallyFiniteCancel\t0\n' in log
assert '\nSTD3\t#[propext, Classical.choice, Quot.sound]\n' in log

toolchain = json.loads((root / 'environment/toolchain.json').read_text())
cfg = json.loads(config.read_text())
assert toolchain['exit_code'] == 0 and '4.35.0,' in toolchain['stdout']
assert 'Release' in toolchain['stdout']
assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in toolchain['stdout']
assert toolchain['lean_sha256'] == hashof(pathlib.Path(cfg['lean']))

result = dict(status='AUTHOR_VERIFIED_RAW_SELECTED_COUNTABLE_FAMILY',
    verified_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    final_receipts=finals, all_attempts=attempts, audited_declarations=len(names),
    module_counts=dict(counts), generated_declarations=generated, private_declarations=private,
    gate_current_declarations=0, allowed_axioms=['propext', 'Classical.choice', 'Quot.sound'],
    frozen_target_unchanged=True,
    final_declaration='Poincare4D.NativeRelativeCriticalSwap.NativeLocallyFiniteCancelFinal.nativeLocallyFiniteCancelTarget_holds',
    raw_input='Original RawCancelPair family on disjoint, locally finite closed numerical windows',
    successful_modification_or_reach_input_in_final=False,
    properness='IsProperMap g implies IsProperMap the same assembled function; arbitrary compact target K',
    residual_scope=['actual all-pair selection', 'global window scheduling and proper normalization',
                    'relative physical-end fixing for the individual producer',
                    'geometric handle cancellation', 'DET/Casson and final same-W product',
                    'original Poincare theorem'],
    verification_script_sha256=hashof(pathlib.Path(__file__)))
(root / 'verification.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({key: result[key] for key in ['status', 'audited_declarations', 'module_counts',
                                            'generated_declarations', 'private_declarations',
                                            'frozen_target_unchanged']}, indent=2))
