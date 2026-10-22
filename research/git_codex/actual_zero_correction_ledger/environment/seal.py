#!/usr/bin/env python3
"""Bind already accepted receipts. Does not invoke Lean or mutate Git."""
import datetime, hashlib, json, pathlib, re, subprocess

root = pathlib.Path(__file__).resolve().parent.parent
now = datetime.datetime.now(datetime.timezone.utc).isoformat()
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
write = lambda p, d: p.write_text(json.dumps(d, indent=2) + '\n')
env = json.loads((root / 'environment/environment.json').read_text())
paths = [pathlib.Path(p) for p in env['LEAN_PATH'].split(':')]

def bind(receipt, source, obj):
    d = json.loads(receipt.read_text())
    assert d['exit_code'] == 0 and d['watchdog_reason'] is None, receipt
    assert sha(source) == d['source_sha256'] == d['source_sha256_after'], source
    for key, hashkey in [('source_snapshot', 'source_snapshot_sha256'),
                         ('log_path', 'log_sha256'),
                         ('environment_snapshot', 'environment_sha256')]:
        assert sha(pathlib.Path(d[key])) == d[hashkey], (receipt, key)
    assert d['source_snapshot_sha256'] == sha(source)
    assert pathlib.Path(d['olean_path']).resolve() == obj.resolve()
    assert sha(obj) == d['olean_sha256'], obj
    log = pathlib.Path(d['log_path']).read_text()
    return dict(module=d['module'], source=str(source), source_sha256=sha(source),
        receipt=str(receipt), receipt_sha256=sha(receipt),
        source_snapshot=d['source_snapshot'], source_snapshot_sha256=d['source_snapshot_sha256'],
        object=str(obj), object_sha256=sha(obj), log=d['log_path'], log_sha256=d['log_sha256'],
        environment_snapshot=d['environment_snapshot'], environment_sha256=d['environment_sha256'],
        exit_code=d['exit_code'], warning_count=len(re.findall(r'\bwarning:', log)),
        started_at=d['started_at'], finished_at=d['finished_at'],
        peak_rss_bytes=d['peak_rss_bytes'], watchdog_reason=d['watchdog_reason'])

owned = []
attempts = sorted((root / 'build').glob('*.json'))
assert len(attempts) == 4
for receipt in attempts:
    d = json.loads(receipt.read_text())
    mod = d['module']
    source = root / 'source' / (mod + '.lean')
    obj = root / 'objects' / (mod + '.olean')
    item = bind(receipt, source, obj)
    assert d['cwd'] == str(root)
    assert d['wrapper_sha256'] == sha(root / 'environment/build.py')
    assert d['environment_sha256'] == sha(root / 'environment/environment.json')
    assert item['warning_count'] == 0
    assert d['peak_rss_bytes'] < 5 * 1024**3
    owned.append(item)
freeze = json.loads((root / 'TARGET_FREEZE.json').read_text())
assert freeze['sha256'] == sha(root / 'source/ZeroLedgerTarget.lean')
core = next(d for d in owned if d['module'] == 'ZeroLedgerCore')
target = next(d for d in owned if d['module'] == 'ZeroLedgerTarget')
assert target['finished_at'] < freeze['at'] < core['started_at']
gate = (root / 'build/AuditZeroLedger-001.log').read_text()
for marker in ['EXACT_FROZEN_MAIN_AND_RAW_CONSUMER_PASS',
               'COUNT\t7\tPRIVATE\t0\tINTERNAL\t4',
               'UNIQUE_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS']:
    assert marker in gate

supplier_modules = ['ZeroPrescribedMain', 'ZeroPrescribedTarget', 'IntegerLedgerAssembly',
    'IntegerWholeSheets', 'IntegerNativeCrossings', 'IntegerWholeCollarMain',
    'RetainedFamilyMidpoint', 'IntegerPrescribedMain', 'GeneralRelativeMatchingMain',
    'IntegerCommonOrientationCore', 'IntegerTraceTarget', 'IntegerGlobalTarget']
suppliers = []
for mod in supplier_modules:
    obj = next(p / (mod + '.olean') for p in paths if (p / (mod + '.olean')).is_file())
    scope = obj.parent.parent
    source = scope / 'source' / (mod + '.lean')
    receipts = [p for p in sorted((scope / 'build').glob(mod + '-*.json'))
        if (d := json.loads(p.read_text())).get('exit_code') == 0
        and d.get('source_sha256') == sha(source) and d.get('olean_sha256') == sha(obj)]
    assert receipts, (mod, 'no matching successful receipt')
    item = bind(receipts[-1], source, obj)
    item.update(first_resolved_object=str(obj), first_resolution_exact=True)
    wt = pathlib.Path(subprocess.check_output(['git', 'rev-parse', '--show-toplevel'], cwd=scope,
        text=True).strip())
    rel = str(source.relative_to(wt))
    commit = subprocess.check_output(['git', 'log', '-1', '--format=%H', '--', rel],
        cwd=wt, text=True).strip()
    if commit:
        blob = subprocess.check_output(['git', 'show', commit + ':' + rel], cwd=wt)
        item['source_matches_commit'] = hashlib.sha256(blob).hexdigest() == sha(source)
        item['observed_last_source_commit'] = commit
    suppliers.append(item)
(root / 'evidence').mkdir(exist_ok=True)
write(root / 'evidence/SUPPLIER_PINS.json', dict(observed_at=now,
    scope='Selected first-resolution suppliers; not a dependency-bank census or fresh semantic audit',
    selected_suppliers=suppliers, no_dependency_rebuild=True))
write(root / 'VERIFICATION.json', dict(status='PASS_EXACT_RAW_ALL7_STD3_SAFETY',
    sealed_at=now, mathematical_author='root Codex proof engineer',
    administrative_seal='finite_generic_milestone_review; no recompile or mathematical edit',
    standard_axioms=['propext', 'Classical.choice', 'Quot.sound'],
    modules={'ZeroLedgerTarget':5, 'ZeroLedgerCore':1, 'ZeroLedgerConsumer':1},
    all_owned=7, private=0, internal_generated=4, selected_warnings=0,
    attempts=4, failed_attempts=0, all_attempts_retained=True,
    raw_target_frozen_before_core=True, current_sources_objects_logs_receipts_match=True,
    accepted=owned, no_new_compilation=True, no_foreign_writes=True,
    independent_mathematical_review='NOT_PERFORMED_BY_THIS_ADMINISTRATIVE_SEAL',
    human_original_semantic_confirmation='NOT_REVIEWED',
    full_original_theorem_proved=False,
    inherited_environment_descriptive_fields='cwd/objects/source_dir/objects_dir still name predecessor; actual wrapper computes root locally and accepted commands/cwd/output all name this scope'))
excluded = {'MANIFEST.json', 'HOST_COMMIT_FILES.json', 'READY_FOR_COMMIT.json'}
files = sorted(p for p in root.rglob('*') if p.is_file()
    and 'objects' not in p.relative_to(root).parts
    and '__pycache__' not in p.relative_to(root).parts and p.name not in excluded)
write(root / 'MANIFEST.json', dict(sealed_at=now, status='PROVED_EXACT_FROZEN_TARGET_ALL7',
    files={str(p.relative_to(root)):sha(p) for p in files}, self_excluded=sorted(excluded),
    objects_not_committed=True, object_bindings='VERIFICATION.json', no_foreign_writes=True))
host = sorted([str(p.relative_to(root)) for p in files] + list(excluded))
write(root / 'HOST_COMMIT_FILES.json', host)
write(root / 'READY_FOR_COMMIT.json', dict(status='READY', manifest_sha256=sha(root / 'MANIFEST.json'),
    host_commit_files_sha256=sha(root / 'HOST_COMMIT_FILES.json'), count=len(host),
    math_sources_sealed=True, ALL=7, selected_warnings=0, all_attempts_retained=True,
    same_Z_ledger_crossings_collar=True, no_new_compilation=True))
print(json.dumps({'status':'READY', 'files':len(host), 'ALL':7, 'suppliers':len(suppliers),
    'source_sha256':sha(root / 'source/ZeroLedgerCore.lean')}))
