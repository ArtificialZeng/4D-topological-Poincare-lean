#!/usr/bin/env python3
"""Bounded actual same-G rounding validation; no whole-library rebuild."""
from pathlib import Path
import hashlib
import json
import re
import subprocess

root = Path(__file__).resolve().parent.parent
h = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
config = json.loads((root / 'environment/environment.json').read_text())
parent = json.loads((root / 'environment/parent_environment.json').read_text())
assert config['watchdog'] == parent['watchdog']
paths = [Path(p) for p in config['LEAN_PATH'].split(':')]
modules = ['SameGNormalDiskTarget', 'SameGNormalDiskCore', 'SameGNormalDiskMain', 'AuditSameGNormalDisk']
rows = []
for module in modules:
    source = root / 'source' / (module + '.lean')
    receipt = sorted((root / 'build').glob(module + '-*.json'))[-1]
    d = json.loads(receipt.read_text())
    assert d['exit_code'] == 0 and not d.get('watchdog_reason') and not d.get('timed_out')
    assert d['source_sha256'] == d['source_sha256_after'] == h(source)
    assert h(Path(d['source_snapshot'])) == d['source_snapshot_sha256'] == d['source_sha256']
    assert h(Path(d['log_path'])) == d['log_sha256']
    assert h(root / 'environment/build.py') == d['wrapper_sha256']
    assert h(Path(d['environment_snapshot'])) == d['environment_sha256']
    assert h(root / 'environment/environment.json') == d['environment_sha256_after'] == d['environment_sha256']
    effective = next(p / (module + '.olean') for p in paths if (p / (module + '.olean')).exists())
    assert h(effective) == d['olean_sha256'] == h(Path(d['olean_path']))
    assert not re.search(r'warning:|error:|sorryAx', Path(d['log_path']).read_text())
    rows.append(dict(module=module, receipt=str(receipt), source_sha256=d['source_sha256'],
                     object_sha256=d['olean_sha256'], log_sha256=d['log_sha256'], warnings=0))
pins = json.loads((root / 'environment/explicit_generic_providers.json').read_text())
assert not pins['existing_provider_replaced'] and len(pins['new_generic']) == 4
for x in pins['new_generic']:
    assert h(Path(x['source'])) == x['source_sha256']
    effective = next(p / (x['module'] + '.olean') for p in paths if (p / (x['module'] + '.olean')).exists())
    assert h(effective) == x['object_sha256'] == h(Path(x['provider']))
    receipt = json.loads(Path(x['receipt']).read_text())
    assert receipt['exit_code'] == 0 and receipt['source_sha256'] == x['source_sha256']
raw = '94d73bc9c5c8a23fe144c2b077124f192b885826'
assert subprocess.check_output(['git', 'show', raw + ':research/git_codex/' + root.name + '/source/SameGNormalDiskTarget.lean'], cwd=root) == (root / 'source/SameGNormalDiskTarget.lean').read_bytes()
audit = json.loads((root / 'build/AuditSameGNormalDisk-001.json').read_text())
log = Path(audit['log_path']).read_text()
g = re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3', log)
assert g
uses = re.findall(r'^USES (.+)$', log, re.M)
assert len(uses) == 14
assert 'SUPPLIED Poincare4D.ActualSameGNormalDiskRounding.sameGNormalDiskRoundingTarget_holds Poincare4D.ActualSameGNormalDiskRounding.sameGNormalDiskRoundingTarget' in log
v = dict(status='AUTHOR_COMPILED_ACTUAL_SAME_G_WHOLE_NORMAL_DISK_ROUNDING',
         final_zero_warning_module_count=4, final_modules=rows,
         owned=int(g[1]), private=int(g[2]), generated=int(g[3]), actual_closure=int(g[4]),
         actual_suppliers=uses, exact_raw_supplier_count=1, raw_freeze=raw,
         generic_providers=pins['new_generic'], generic_success_input_discharged=True,
         actual_operator='normalBlock SAME Dov.coordinates theta.val',
         operator_continuity_and_invertibility_supplied=True,
         whole_product_homeomorphism=True, inverse_and_literal_radial_formulas=True,
         same_G_same_Xi_same_U_preserved=True, explicit_sigma='SAME Dov.tube.radius/2',
         positive_strict_smaller_radius=True, entire_closed_physical_embedding=True,
         physical_whole_image_in_same_U=True, physical_cap_zero_fixed=True,
         successful_rounding_or_marked_block_input=False,
         native_smoothness_at_normal_zero_claimed=False,
         Gamma_equality_claimed=False, normal_loop_zero_claimed=False,
         ambient_isotopy_extension_claimed=False,
         original_T_only_full_ledger_consumer_in_this_scope=False,
         original_poincare_complete=False, independent_semantic_review='PENDING',
         whole_library_recompiled=False, finite_guards_unchanged=True,
         all_failed_attempts_preserved=True)
(root / 'VERIFICATION.json').write_text(json.dumps(v, indent=2) + '\n')
print('4 finalZERO; ALL' + str(v['owned']) + '/private' + str(v['private']) + '/generated' + str(v['generated']) + '/std3; closure' + str(v['actual_closure']) + ';14suppliers/1exactraw; original theorem UNPROVED')
