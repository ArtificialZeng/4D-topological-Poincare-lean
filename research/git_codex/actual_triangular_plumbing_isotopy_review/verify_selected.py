"""Bounded read-only binding check; no Lean or whole-bank/predecessor scan."""
import datetime, hashlib, json, pathlib, re, subprocess

OWN = pathlib.Path(__file__).resolve().parent
REPO = pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-4')
ROOT = REPO / 'research/git_codex/actual_triangular_plumbing_isotopy'
COMMIT = '46b836623251d07cf116d20e800755510e67fa53'
sha = lambda p: hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
load = lambda p: json.loads(pathlib.Path(p).read_text())


def pin(p, expected=None, git=False):
    p = pathlib.Path(p)
    h = sha(p)
    if expected is not None:
        assert h == expected, str(p)
    result = {'path': str(p), 'sha256': h}
    if git:
        rel = p.relative_to(REPO).as_posix()
        blob = subprocess.check_output(['git', 'show', f'{COMMIT}:{rel}'], cwd=REPO)
        assert hashlib.sha256(blob).hexdigest() == h, ('Git binding', rel)
        result['git_commit'] = COMMIT
    return result


index = load(ROOT / 'RECEIPTS.json')
manifest = load(ROOT / 'MANIFEST.json')
cfg = load(ROOT / 'environment/environment.json')
paths = [pathlib.Path(p) for p in cfg['LEAN_PATH'].split(':')]


def check_receipt(path, expected, owned):
    rp = pin(path, expected, owned)
    r = load(path)
    assert r['exit_code'] == 0 and not r['timed_out'] and not r.get('watchdog_reason')
    src = next(p for p in r['command'] if p.endswith('.lean'))
    s = pin(src, r['source_sha256'], owned)
    assert r['source_sha256_after'] == s['sha256']
    snapshot = pin(r['source_snapshot'], r['source_snapshot_sha256'], owned)
    assert snapshot['sha256'] == s['sha256']
    obj = pin(r['olean_path'], r['olean_sha256'])
    rel = pathlib.Path(*r['module'].split('.')).with_suffix('.olean')
    selected = next(p / rel for p in paths if (p / rel).is_file())
    assert sha(selected) == obj['sha256'], ('First resolution', selected)
    log = pin(r['log_path'], r['log_sha256'], owned)
    env = pin(r.get('environment_snapshot') or r['environment'], r['environment_sha256'], owned)
    warnings = [line for line in pathlib.Path(r['log_path']).read_text().splitlines() if 'warning:' in line]
    if owned:
        assert r['wrapper_sha256'] == sha(ROOT / 'environment/build.py')
        assert r['peak_rss_bytes'] < cfg['watchdog']['rss_limit_bytes']
        assert (datetime.datetime.fromisoformat(r['finished_at']) -
                datetime.datetime.fromisoformat(r['started_at'])).total_seconds() < 240
        assert '-DmaxHeartbeats=8000000' in r['command']
    return {'module': r['module'], 'receipt': rp, 'source': s,
            'snapshot': snapshot, 'object': obj, 'first_selected_object': str(selected),
            'log': log, 'environment': env, 'warnings': warnings,
            'peak_rss_bytes': r.get('peak_rss_bytes'), 'exit_code': 0,
            'started_at': r['started_at'], 'finished_at': r['finished_at']}


owned = [check_receipt(a['receipt'], a['receipt_sha256'], True)
         for a in index['attempts'] if a['exit_code'] == 0]
assert len(owned) == 16 and len({a['module'] for a in owned}) == 16
suppliers = []
for p in load(ROOT / 'environment/reference-inputs.json'):
    s = check_receipt(p['receipt'], p['receipt_sha256'], False)
    for name, key in [('source', 'source_sha256'), ('olean', 'olean_sha256'), ('receipt', 'receipt_sha256')]:
        pin(p[name], p[key])
        pin(p[name + '_snapshot'], p[key], name != 'olean')
    assert s['source']['sha256'] == p['source_sha256']
    assert s['object']['sha256'] == p['olean_sha256']
    suppliers.append(s)
assert len(suppliers) == 3

freeze = load(ROOT / 'environment/target-freeze.json')
pin(freeze['path'], freeze['sha256'], True)
target = next(r for r in owned if r['module'] == 'TriangularIsotopyTarget')
assert freeze['sha256'] == target['source']['sha256']
assert all(target['finished_at'] < a['started_at'] for a in index['attempts']
           if a['module'] != 'TriangularIsotopyTarget')


def target_body(name):
    text = (ROOT / 'source/TriangularIsotopyTarget.lean').read_text().split('def ' + name + ' : Prop :=', 1)[1]
    return re.split(r'\n(?:/\*\*|/--|def |end )', text, 1)[0].strip()


for target_name, name, rhs in [('triangularNormalizationTarget', 'rawTriangularNormalizationConsumer', 'triangularNormalizationTarget_holds'),
                              ('signedPlumbingTransitionTarget', 'rawSignedPlumbingTransitionConsumer', 'signedPlumbingTransitionTarget_holds')]:
    text = (ROOT / 'source' / (name[0].upper() + name[1:] + '.lean')).read_text()
    body = re.search(r'theorem ' + name + r'\s*:\s*([\s\S]*?)\s*:=\s*' + rhs, text)[1]
    assert target_body(target_name).split() == body.split()
generic = target_body('signedPlumbingTransitionTarget').split('\n', 1)[1].strip()
expected = generic.replace('left', '((G.jets.left i).change)').replace('right', '((G.jets.right i).change)')
g = (ROOT / 'source/ActualGPairConsumer.lean').read_text().split('theorem rawActualGPairSignedTransitionConsumer :', 1)[1].split(' := by', 1)[0]
assert expected.split() == g[g.index('∃ L R :'):].split()

gate = next(x for x in owned if x['module'] == 'AuditActualPairConsumers')
lines = pathlib.Path(gate['log']['path']).read_text().splitlines()
decls = [l.split('\t') for l in lines if l.startswith('AUDIT\t')]
assert len(decls) == 93 and 'COUNT\t93' in lines
private = sum(x[3] == 'true' for x in decls)
internal = sum(x[4] == 'true' for x in decls)
assert private == 0 and internal == 31
assert len([x for x in lines if x.startswith('MODULE\t')]) == 12
assert all(x.endswith('\t0') for x in lines if x.startswith(('GATE_CURRENT\t', 'GATE_IMPORTED\t')))
documents = [pin(ROOT / p, git=True) for p in ['REPORT.md', 'HANDOFF.md', 'VERIFICATION.json', 'MANIFEST.json',
              'RECEIPTS.json', 'environment/target-freeze.json', 'environment/reference-inputs.json', 'environment/build.py']]
for x in owned:
    for k in ['source', 'receipt', 'snapshot', 'object', 'log', 'environment']:
        rel = pathlib.Path(x[k]['path']).relative_to(ROOT).as_posix()
        assert manifest[rel] == x[k]['sha256'], ('Manifest binding', rel)
result = {'status': 'PASS', 'checked_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
          'author_commit': COMMIT, 'owned_receipts': owned, 'suppliers': suppliers,
          'documents': documents, 'frozen_target': freeze,
          'exact_raw_and_same_G_text_comparison': 'PASS',
          'gate': {'proof_modules': 12, 'declaration_free_gates': 4, 'declarations': 93,
                   'private': private, 'internal_generated': internal,
                   'accepted_warning_count': sum(len(x['warnings']) for x in owned),
                   'gate_warning_count': sum(len(x['warnings']) for x in owned if x['module'].startswith('Audit')),
                   'std3_safety': 'REUSED_AUTHOR_PASS'},
          'watchdog_config': cfg['watchdog'], 'max_accepted_peak_rss_bytes': max(x['peak_rss_bytes'] for x in owned),
          'failure_history_reused': [{'receipt': x['receipt'], 'module': x['module'], 'exit_code': x['exit_code']}
                                     for x in index['attempts'] if x['exit_code'] != 0],
          'predecessor_109': 'Author preservation reused; not rehashed',
          'compiled': False, 'dependency_bank_scanned': False}
(OWN / 'SELECTED_BINDINGS.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({'status': result['status'], 'owned': len(owned), 'direct': len(suppliers), 'gate': result['gate']}))
