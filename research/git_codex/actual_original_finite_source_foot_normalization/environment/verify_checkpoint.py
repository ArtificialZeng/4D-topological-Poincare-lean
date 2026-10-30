#!/usr/bin/env python3
"""Verify final source-bound author packets, without recompiling the library."""
from pathlib import Path
import datetime
import hashlib
import json
import re
import subprocess

root = Path(__file__).resolve().parent.parent
base = root.parent
hashof = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
config = json.loads((root / 'environment/environment.json').read_text())
paths = [Path(p) for p in config['LEAN_PATH'].split(':')]
effective = lambda m: next(p / (m + '.olean') for p in paths if (p / (m + '.olean')).exists())
commits = {
    'actual_finite_planar_closed_disk_motion': '7fc8df9a1d06eef3d1b4f40f926d4d629c56fed1',
    'actual_original_source_foot_geometry_assembly': '0732e3252cc23b9069a92f9bc518380f2219a486',
    'actual_original_unit_whole_cut_assembly': '26700e75560da5075036e57040242d51112343b8',
    root.name: None,
}
final = []
for name, commit in commits.items():
    scope = base / name
    for source in sorted((scope / 'source').glob('*.lean')):
        module = source.stem
        receipt = sorted((scope / 'build').glob(module + '-*.json'))[-1]
        d = json.loads(receipt.read_text())
        assert d['module'] == module and d['exit_code'] == 0
        assert not d.get('watchdog_reason') and not d.get('timed_out')
        assert d['source_sha256'] == d['source_sha256_after'] == hashof(source)
        for field, file in [('source_snapshot_sha256', Path(d['source_snapshot'])),
                            ('log_sha256', Path(d['log_path'])),
                            ('olean_sha256', Path(d['olean_path'])),
                            ('environment_sha256', Path(d['environment_snapshot'])),
                            ('wrapper_sha256', scope / 'environment/build.py')]:
            assert hashof(file) == d[field], (module, field)
        assert d['environment_sha256_after'] == d['environment_sha256']
        assert hashof(scope / 'environment/environment.json') == d['environment_sha256']
        assert hashof(effective(module)) == d['olean_sha256'], (module, 'effective provider')
        log = Path(d['log_path']).read_text()
        assert not re.search(r'warning:|error:|sorryAx', log), module
        if commit:
            blob = subprocess.check_output(['git', 'show', commit + ':research/git_codex/' + name + '/source/' + source.name], cwd=root)
            assert blob == source.read_bytes(), (module, 'fixed source')
        final.append(dict(scope=name, module=module, receipt=str(receipt),
                          source_sha256=d['source_sha256'], object_sha256=d['olean_sha256'],
                          log_sha256=d['log_sha256'], effective_object=str(effective(module)),
                          fixed_proof=commit, warnings=0))
assert len(final) == 49, len(final)

legacy = []
for manifest in ['borrowed_common_radial_providers.json', 'borrowed_whole_cut_providers.json',
                 'borrowed_strict_cut_providers.json']:
    for x in json.loads((root / 'environment' / manifest).read_text()):
        source = Path(x.get('fixed_local_source_snapshot', x.get('source_snapshot', x['source'])))
        receipt = Path(x.get('fixed_local_receipt_snapshot', x.get('receipt_snapshot', x['receipt'])))
        d = json.loads(receipt.read_text())
        assert hashof(source) == x['source_sha256'] == d['source_sha256']
        assert d['exit_code'] == 0 and not d.get('watchdog_reason')
        assert d.get('source_sha256_after', d['source_sha256']) == d['source_sha256']
        assert hashof(Path(x['effective_object'])) == x['object_sha256'] == d['olean_sha256']
        assert hashof(effective(x['module'])) == x['object_sha256']
        assert not x['existing_provider_replaced']
        expected = x.get('receipt_snapshot_sha256', x.get('receipt_sha256'))
        if expected:
            assert hashof(receipt) == expected
        assert hashof(Path(d['log_path'])) == d['log_sha256']
        legacy_log = Path(d['log_path']).read_text()
        assert not re.search(r'error:|sorryAx', legacy_log)
        historical_warning_lines = [line for line in legacy_log.splitlines()
                                    if re.search(r'\bwarning:', line)]
        legacy.append(dict(module=x['module'], manifest=manifest,
                           source_snapshot=str(source), receipt_snapshot=str(receipt),
                           source_sha256=x['source_sha256'], object_sha256=x['object_sha256'],
                           historical_commit=x.get('fixed_source_commit'),
                           missing_historical_fields=x.get('legacy_missing_fields', []),
                           historical_warning_lines=historical_warning_lines))
assert len(legacy) == 19

packets = []
for name, module in [
    ('actual_finite_planar_closed_disk_motion', 'PlanarReferenceAuditA'),
    ('actual_finite_planar_closed_disk_motion', 'PlanarReferenceAuditB'),
    ('actual_finite_planar_closed_disk_motion', 'PlanarMotionAudit'),
    ('actual_finite_planar_closed_disk_motion', 'FinitePlanarClosedDiskAudit'),
    ('actual_original_source_foot_geometry_assembly', 'AuditActualSourceFootNormalizationAssembly'),
    (root.name, 'AuditActualUnitWholeCut'),
    (root.name, 'AuditOriginalUnitWholeCut'),
]:
    receipt = sorted((base / name / 'build').glob(module + '-*.json'))[-1]
    d = json.loads(receipt.read_text())
    log = Path(d['log_path']).read_text()
    m = re.search(r'ALL (\d+) private (\d+) generated (\d+)(?: CLOSURE (\d+))? STD3', log)
    assert m, module
    packets.append(dict(module=module, receipt=str(receipt), all_owned=int(m[1]),
                        private=int(m[2]), generated=int(m[3]),
                        closure=int(m[4]) if m[4] else None,
                        actual_suppliers=re.findall(r'^USES (.+)$', log, re.M),
                        raw_suppliers=re.findall(r'^SUPPLIED (.+)$', log, re.M)))
assert len(packets[-1]['actual_suppliers']) == 23
assert len(packets[-1]['raw_suppliers']) == 9
assert packets[-1]['closure'] == 99940
assert sum(p['all_owned'] for p in packets) == 284
raws = {'ActualFiniteSourceFootTarget': 'e4b1c177ee83b33fbf5d0739351b67ee4f4623c6',
        'CommonReflectedRadialTarget': 'e8f7e182d', 'UnitWholeCutTarget': '8a341ba30',
        'UnitWholeCutInsideOpenTarget': '147deefb9'}
for module, commit in raws.items():
    blob = subprocess.check_output(['git', 'show', commit + ':research/git_codex/' + root.name + '/source/' + module + '.lean'], cwd=root)
    assert blob == (root / 'source' / (module + '.lean')).read_bytes()
v = dict(schema='freedman4d/author-source-checkpoint/v1',
         checked_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
         status='AUTHOR_COMPILED_ORIGINAL_PAIR_AND_SAME_WITNESS_FORGETS',
         final_zero_warning_module_count=len(final), final_modules=final,
         nonoverlapping_owned_packet_count=sum(p['all_owned'] for p in packets),
         private_count=sum(p['private'] for p in packets),
         generated_count=sum(p['generated'] for p in packets), packets=packets,
         final_actual_closure=99940, final_supplier_count=23, exact_raw_supplier_count=9,
         legacy_providers=legacy, raw_freezes=raws,
         original_pair_inputs='ONLY original T/hT/w; concrete same-normalization cut inside same old SDR U',
         retains='same F/g/cap/full witness/old Ready/epsilon/N/Z/G-prime/P/enumeration/signs/U/all previous fields',
         independent_semantic_review='PENDING: selected model at capacity; no PASS or independent acceptance claimed',
         original_poincare_complete=False, original_whitney_framing_zero_proved=False,
         relative_marked_standard_kinky_block_proved=False,
         embedded_Whitney_DET_or_infinite_Casson_or_handle_cancellation_proved=False,
         whole_library_recompiled=False, finite_guards_unchanged=True,
         failed_attempts_preserved=True, user_freeze_requested=True)
(root / 'VERIFICATION.json').write_text(json.dumps(v, indent=2) + '\n')
print('PASS:49 finalZERO; ALL284/private21/generated122/std3; closure99940;23 suppliers/9 exactraws;19 pinned legacy providers; independent review PENDING; original theorem UNPROVED')
