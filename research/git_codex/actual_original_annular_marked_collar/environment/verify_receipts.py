#!/usr/bin/env python3
"""Bind actual original annular sources and three prior author packets."""
from pathlib import Path
import hashlib
import json
import re
import subprocess

root = Path(__file__).resolve().parent.parent
base = root.parent
digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
config = json.loads((root / 'environment/environment.json').read_text())
paths = [Path(x) for x in config['LEAN_PATH'].split(':')]
packets = [
    ('actual_unit_cap_whole_outer_mark', '08bd8c7c5951d8f4705737355e49da3c34da14d9', 'AuditUnitCapOuter'),
    ('actual_annular_normal_jet_isotopy', 'db770fc516fff71c1654383337fe21e5e17f9ed6', 'AuditAnnularJet'),
    ('actual_same_g_annular_jet_room', '5cdb2d110e6b7f0e22031cb5f37363e01e628abc', 'AuditSameGAnnularJet'),
    (root.name, None, 'AuditOriginalAnnularCollar'),
]
rows = []
gates = []
for scope, commit, gate in packets:
    directory = base / scope
    for source in sorted((directory / 'source').glob('*.lean')):
        receipt = sorted((directory / 'build').glob(source.stem + '-*.json'))[-1]
        d = json.loads(receipt.read_text())
        assert d['exit_code'] == 0 and not d.get('watchdog_reason') and not d.get('timed_out')
        assert d['source_sha256'] == d['source_sha256_after'] == digest(source)
        for key, file in [('source_snapshot_sha256', Path(d['source_snapshot'])),
                          ('log_sha256', Path(d['log_path'])),
                          ('olean_sha256', Path(d['olean_path'])),
                          ('environment_sha256', Path(d['environment_snapshot'])),
                          ('wrapper_sha256', directory / 'environment/build.py')]:
            assert digest(file) == d[key], (source, key)
        assert digest(directory / 'environment/environment.json') == d['environment_sha256'] == d['environment_sha256_after']
        effective = next(p / (source.stem + '.olean') for p in paths if (p / (source.stem + '.olean')).exists())
        assert digest(effective) == d['olean_sha256'], (source, 'effective provider')
        assert not re.search('warning:|error:|sorryAx', Path(d['log_path']).read_text())
        if commit:
            assert subprocess.check_output(['git', 'show', commit + ':research/git_codex/' + scope + '/source/' + source.name], cwd=root) == source.read_bytes()
        rows.append(dict(scope=scope, module=source.stem, receipt=str(receipt),
                         source_sha256=d['source_sha256'], object_sha256=d['olean_sha256'],
                         effective_object=str(effective), fixed_proof=commit, warnings=0))
    receipt = sorted((directory / 'build').glob(gate + '-*.json'))[-1]
    log = Path(json.loads(receipt.read_text())['log_path']).read_text()
    m = re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3', log)
    assert m, gate
    gates.append(dict(module=gate, receipt=str(receipt), owned=int(m[1]),
                      private=int(m[2]), generated=int(m[3]), actual_closure=int(m[4]),
                      actual_suppliers=re.findall(r'^USES (.+)$', log, re.M),
                      literal_targets=re.findall(r'^SUPPLIED (.+)$', log, re.M)))
assert len(rows) == 21
assert len(gates[-1]['actual_suppliers']) == 10
assert len(gates[-1]['literal_targets']) == 4
raw = '19d71aa9a761df65f2d83422f8e6897c55eb9697'
assert subprocess.check_output(['git', 'show', raw + ':research/git_codex/' + root.name + '/source/OriginalAnnularCollarTarget.lean'], cwd=root) == (root / 'source/OriginalAnnularCollarTarget.lean').read_bytes()
old = (base / 'actual_unit_cap_whole_outer_mark/source/OriginalUnitWholeOuterTarget.lean').read_text()
new = (root / 'source/OriginalAnnularCollarTarget.lean').read_text()
old_body = old[old.index('def OriginalUnitWholeOuterReady'):old.index('def originalUnitWholeOuterFromReadyTarget')]
new_body = new[new.index('def OriginalAnnularMarkedCollarReady'):new.index('def originalAnnularMarkedCollarFromReadyTarget')]
new_body = new_body.replace('OriginalAnnularMarkedCollarReady', 'OriginalUnitWholeOuterReady').replace('NormalizedRealizedWithAnnularMarkedCollar', 'NormalizedRealizedWithUnitWholeOuter')
assert old_body == new_body, 'Changed old Ready beyond its named enhanced predicate'
v = dict(status='AUTHOR_COMPILED_ORIGINAL_ONLY_ANNULAR_MARKED_COLLAR',
         final_zero_warning_module_count=len(rows), final_modules=rows,
         owned=sum(x['owned'] for x in gates), private=sum(x['private'] for x in gates),
         generated=sum(x['generated'] for x in gates), packets=gates,
         original_actual_closure=gates[-1]['actual_closure'],
         original_required_suppliers=10, original_literal_frozen_targets=4,
         root_raw=raw, whole_old_ready_body_preserved=True,
         strong_forget='originalAnnularMarkedCollarWholeOuterPairForget returns originalUnitWholeOuterPairTarget on same F/g/old Ready',
         original_inputs='ONLY existing original T/hT/w; no hAnnular/room/isotopy/frame-nullhomotopy success input',
         retained='same F/g/cap/epsilon/N/Z/G-prime/old fields/actual Dov/U/concrete whole-outer-cut callbacks',
         actual_family='jointly smooth physical G.H(Psi_t) all-time open embeddings in SAME U; initial G.H(z,A(z)w), terminal Gamma',
         independent_review='PENDING fixed final original proof SHA; generic/actual producer review reported PASS separately',
         round_normal_disk_or_ambient_extension_or_zero_framing_claimed=False,
         relative_standard_block_Whitney_DET_infinite_Casson_cancellation_proved=False,
         original_theorem_complete=False, whole_library_rebuilt=False,
         finite_guards_unchanged=True, failed_attempts_preserved=True)
(root / 'VERIFICATION.json').write_text(json.dumps(v, indent=2) + '\n')
print('PASS:21finalZERO;ALL'+str(v['owned'])+'/std3; originalclosure'+str(v['original_actual_closure'])+';10suppliers/4frozenraws; same old whole-outer Ready preserved; ORIGINAL THEOREM UNPROVED')
