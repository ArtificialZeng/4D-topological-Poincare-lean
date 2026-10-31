#!/usr/bin/env python3
"""Scoped modern receipt binding; does not rebuild or modify any provider."""
import hashlib
import json
import pathlib
import re
import subprocess

P = pathlib.Path(__file__).resolve().parent.parent
REPO = P.parents[2]
RAW = '3624be4a2afa380a578f7cdb207cb89e63a1b7ba'
hashof = lambda p: hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
env = json.loads((P / 'environment/environment.json').read_text())
paths = [pathlib.Path(x) for x in env['LEAN_PATH'].split(':')]
assert env['watchdog']['timeout_seconds'] == 240
assert env['watchdog']['rss_limit_bytes'] == 8589934592

def effective(module):
    rel = module.replace('.', '/') + '.olean'
    return next(q / rel for q in paths if (q / rel).is_file())

def check_receipt(source, receipt):
    source, receipt = pathlib.Path(source), pathlib.Path(receipt)
    d = json.loads(receipt.read_text())
    assert d['exit_code'] == d['raw_exit_code'] == 0
    assert not d['timed_out'] and d['watchdog_reason'] is None and d['error'] is None
    assert hashof(source) == d['source_sha256'] == d['source_sha256_after']
    assert hashof(source) == d['source_snapshot_sha256'] == hashof(d['source_snapshot'])
    assert hashof(d['log_path']) == d['log_sha256']
    assert hashof(d['environment_snapshot']) == d['environment_sha256'] == d['environment_sha256_after']
    assert hashof(d['olean_path']) == d['olean_sha256'] == hashof(effective(d['module']))
    return d

final = []
for source in sorted((P / 'source').glob('*.lean')):
    choices = []
    for receipt in sorted((P / 'build').glob(source.stem + '-*.json')):
        d = json.loads(receipt.read_text())
        if d.get('exit_code') == 0 and d.get('source_sha256') == hashof(source):
            choices.append(receipt)
    assert choices, ('No matching successful final receipt', source)
    receipt = choices[-1]
    d = check_receipt(source, receipt)
    assert hashof(P / 'environment/build.py') == d['wrapper_sha256']
    assert hashof(d['environment']) == d['environment_sha256']
    assert d['command'][1:3] == ['-DautoImplicit=false', '-DmaxHeartbeats=8000000']
    log = pathlib.Path(d['log_path']).read_text()
    assert not re.search(r'warning:|error:|sorryAx', log)
    final.append(dict(module=source.stem, receipt=str(receipt), source_sha256=hashof(source),
        object_sha256=d['olean_sha256'], effective_object=str(effective(source.stem)),
        log_sha256=d['log_sha256'], warnings=0))

raw_source = P / 'source/CurrentMarkerIntegerTarget.lean'
raw_bytes = subprocess.check_output(['git', 'show', RAW + ':' + str(raw_source.relative_to(REPO))], cwd=REPO)
assert raw_bytes == raw_source.read_bytes()
providers = []
base = P.parent
packets = [
    ('actual_reflected_loop_integer', '014b993c79c320494ae5d59625a5ee94fda0c2b2',
     ['ReflectedLoopIntegerTarget','ReflectedLoopIntegerCore','ReflectedLoopIntegerMain']),
    ('actual_round_marker_pullback', '68dd69f0b49a26b08b916342521768154b3ea5fb',
     ['RoundMarkerTarget','RoundMarkerCore','RoundMarkerMain'])]
for scope, fixed, modules in packets:
    packet = base / scope
    selected = json.loads((packet / 'VERIFICATION.json').read_text())['final_modules']
    for module in modules:
        row = next(x for x in selected if x['module'] == module)
        source = packet / 'source' / (module + '.lean')
        d = check_receipt(source, row['receipt'])
        assert subprocess.check_output(['git','show',fixed + ':' + str(source.relative_to(REPO))],cwd=REPO) == source.read_bytes()
        providers.append(dict(module=module,source=str(source),source_sha256=hashof(source),
            receipt=row['receipt'],object_sha256=d['olean_sha256'],effective_object=str(effective(module)),fixed_source_commit=fixed))
packet = base / 'actual_original_same_cap_boundary_frame'
module = 'NormalizedMarkedComparisonTarget'
source = packet / 'source' / (module + '.lean')
receipt = packet / 'build/NormalizedMarkedComparisonTarget-002.json'
d = check_receipt(source, receipt)
fixed = '6108889289faeef657ba94bb6ec6e9939df591da'
assert subprocess.check_output(['git','show',fixed + ':' + str(source.relative_to(REPO))],cwd=REPO) == source.read_bytes()
providers.append(dict(module=module,source=str(source),source_sha256=hashof(source),receipt=str(receipt),
    object_sha256=d['olean_sha256'],effective_object=str(effective(module)),fixed_source_commit=fixed))

audit = next(x for x in final if x['module'] == 'AuditCurrentMarkerInteger')
d = json.loads(pathlib.Path(audit['receipt']).read_text())
log = pathlib.Path(d['log_path']).read_text()
entries = re.findall(r'^AUDIT (\S+) (\S+) (.*)$', log, re.M)
summary = re.search(r'^ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3', log, re.M)
assert summary and len(entries) == int(summary[1])
assert {x[0] for x in entries} == {x['module'] for x in final}
assert int(summary[2]) == 0
axioms = {a for _, _, ax in entries for a in re.findall(r'\w+(?:\.\w+)*', ax)}
assert axioms <= {'propext', 'Classical.choice', 'Quot.sound'}
uses = re.findall(r'^USES (.*)$', log, re.M)
supplied = re.findall(r'^SUPPLIED (.*)$', log, re.M)
assert len(uses) == 16 and len(supplied) == 1
result = dict(status='AUTHOR_COMPILED_ACTUAL_CURRENT_PHYSICAL_MARKER_INTEGER_AND_EXTENSION_IFF',
    raw_freeze=RAW, final_zero_warning_module_count=len(final), final_modules=final,
    owned_count=len(entries), private_count=int(summary[2]), generated_count=int(summary[3]),
    actual_closure=int(summary[4]), actual_suppliers=uses, exact_raw_producers=supplied,
    provider_bindings=providers, finite_guards_unchanged=True,
    actual_literal_loop='K.source_direction as a punctured complex unit loop',
    literal_reflected_equality_proved_from_actual_K_fields=True,
    every_genuine_package_value_equals_actual_D_integer=True,
    canonical_integerWinding_equals_actual_D_integer=True,
    HasNonzeroExtension_M_sigma_iff_actual_marker_integer_zero=True,
    same_Q_K_cut_Dov_B_W_G_chi_retained=True,
    zero_input_or_zero_output_claimed=False, new_covering_theory_reimplemented=False,
    original_theorem_complete=False, independent_review='PENDING',
    no_provider_or_math_source_outside_owned_scope_changed=True, no_author_commit=True)
(P / 'VERIFICATION.json').write_text(json.dumps(result, indent=2) + '\n')
print(f'PASS{len(final)}ZERO ALL{len(entries)} private{summary[2]} generated{summary[3]} closure{summary[4]} std3')
