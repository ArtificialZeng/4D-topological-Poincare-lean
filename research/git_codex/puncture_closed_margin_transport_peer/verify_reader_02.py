"""Correct only the reviewer consumer's field-notation newline; retain fresh object."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, os, re, subprocess, time, traceback
W = Path(__file__).resolve().parent
A = W.parent / 'puncture_closed_margin_transport'
E = W / 'evidence'; Q = W / 'reader_02'; O = E / 'objects'
N = 'PunctureClosedMargin'; S = W / 'sources' / (N + '.lean')
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
read = lambda p: json.loads(Path(p).read_text())
assert not Q.exists(), 'Preserve all reader attempts'
Q.mkdir()
save = lambda n, v: (Q / n).write_text(json.dumps(v, indent=2) + '\n')
try:
    controls = read(E / 'hashes-before.json')
    assert all(sha(p) == h for p, h in controls.items()), 'Original inputs drifted after first reader failure'
    first_runs = read(E / 'runs.json')
    assert first_runs[0]['exit_code'] == 0
    assert first_runs[1]['exit_code'] == 0 and first_runs[1]['output_bytes'] == 0
    assert first_runs[2]['exit_code'] == 1
    old_log = Path(first_runs[2]['log']).read_text()
    assert old_log.count('error:') == 1 and 'Invalid field notation: Identifier or numeral expected' in old_log
    obj = O / (N + '.olean')
    assert sha(obj) == first_runs[1]['object_sha256']
    assert sha(S) == '90b9ea9f9c5216b1da106e2552ec005dd711610ef1de0302c681554775009ccd'
    old_reader = E / 'AllOwned.input'; reader = Q / 'AllOwned.input'
    before = old_reader.read_text()
    pattern = 'PunctureClosedMargin.identitySeedChart_closed_margin).\n   toRayTubeChart.toAnchoredFlatChartFamily'
    replacement = 'PunctureClosedMargin.identitySeedChart_closed_margin).toRayTubeChart.toAnchoredFlatChartFamily'
    assert before.count(pattern) == 1
    reader.write_text(before.replace(pattern, replacement))
    save('CORRECTION.json', {'original_reader': str(old_reader), 'original_reader_sha256': sha(old_reader),
         'corrected_reader_sha256': sha(reader), 'exact_old': pattern, 'exact_new': replacement,
         'source_changed': False, 'fresh_object_recompiled': False,
         'cause': 'Reviewer consumer Lean field-dot newline parsing; not author proof failure'})
    for p in [Path(__file__), reader, Q / 'CORRECTION.json', E / 'runs.json', E / 'failure.json']:
        controls[str(p.resolve(strict=True))] = sha(p)
    fresh_family = {str(p): sha(p) for p in O.glob(N + '.*') if p.is_file() and not p.is_symlink()}
    controls.update(fresh_family)
    for row in first_runs:
        controls[row['log']] = row['log_sha256']
    save('hashes-before.json', controls)
    meta = read(E / 'environment.json')
    env = {k: v for k, v in os.environ.items() if k in {
        'PATH', 'HOME', 'USER', 'LOGNAME', 'TMPDIR', 'TMP', 'TEMP', 'LANG', 'LC_ALL', 'LC_CTYPE', 'TZ'}}
    env['PYTHONDONTWRITEBYTECODE'] = '1'; env['LEAN_PATH'] = meta['LEAN_PATH']
    cmd = [meta['tool'], '-DautoImplicit=false', '-DmaxHeartbeats=4000000', '--stdin']
    start = time.monotonic()
    p = subprocess.run(cmd, cwd=W, env=env, input=reader.read_text(), text=True, capture_output=True, timeout=300)
    text = p.stdout + p.stderr; log = Q / 'native-all-owned-and-literal-consumers.log'; log.write_text(text)
    run = {'label': 'reader-02-native-all-owned-and-literal-consumers', 'argv': cmd,
           'exit_code': p.returncode, 'seconds': time.monotonic() - start,
           'source_sha256': sha(reader), 'log': str(log), 'log_sha256': sha(log),
           'output_bytes': len(text.encode()), 'warning_headers': len(re.findall(r'\bwarning:', text)),
           'error_headers': len(re.findall(r'\berror:', text))}
    save('run.json', run)
    print(run, flush=True)
    assert p.returncode == 0 and not re.search(r'\berror:|sorryAx|declaration uses .sorry.', text), text[-12000:]
    pairs = read(E / 'inherited-source-object-pairs.json')
    families = read(E / 'native-family-bindings.json'); aliases = read(E / 'namespace-aliases.json')
    actual = {}; decl = []; coverage = None
    for line in text.splitlines():
        if line.startswith('LOAD\t'):
            _, m, path = line.split('\t'); assert m not in actual; actual[m] = path
        elif line.startswith('DECL\t'):
            _, n, internal, private, axioms = line.split('\t')
            decl.append({'name': n, 'internal': internal == 'true', 'private': private == 'true', 'axioms': axioms})
        elif line.startswith('COVERAGE\t'):
            _, stored, indexed = line.split('\t'); coverage = {'stored': int(stored), 'indexed': int(indexed)}
    assert set(actual) == set(pairs) | {N} and actual[N] == str(obj) and not obj.is_symlink()
    assert len(decl) == len({d['name'] for d in decl}) == coverage['stored'] == coverage['indexed'] == 28
    assert sum(not d['internal'] and not d['private'] for d in decl) == 16
    assert sum(d['internal'] for d in decl) == 12 and not any(d['private'] for d in decl)
    assert {d['name'] for d in decl} == {d['name'] for d in read(A / 'evidence/all-owned.json')}
    for m, r in pairs.items():
        assert actual[m] == r['selected_object'] and str(Path(actual[m]).resolve(strict=True)) == r['physical_object']
    for selected, physical in aliases.items(): assert str(Path(selected).resolve(strict=True)) == physical
    after = {p: sha(p) for p in controls}; save('hashes-after.json', after)
    assert after == controls
    assert sha(obj) == first_runs[1]['object_sha256']
    fp = {N: {'source': str(S), 'source_sha256': sha(S), 'physical_object': str(obj),
              'selected_object': str(obj), 'object_sha256': sha(obj),
              'role': 'INDEPENDENT_PEER_FRESH_COMPLETE_SOURCE', 'family': fresh_family}}
    save('actual-loader.json', actual); save('all-owned.json', decl); save('coverage.json', coverage)
    save('fresh-source-object-pairs.json', fp); save('actual-source-object-pairs.json', pairs | fp)
    v = {'status': 'INDEPENDENT_PUNCTURE_CLOSED_MARGIN_FRESH_STRICT_STD3_PASS',
         'at': datetime.now(timezone.utc).isoformat(), 'source_sha256': sha(S),
         'source_lines': len(S.read_text().splitlines()), 'target_object_sha256': sha(obj),
         'object_matches_author': sha(obj) == read(A / 'evidence/fresh-source-object-pairs.json')[N]['object_sha256'],
         'fresh_whole_sources': 1, 'new_reference_builds': 0,
         'same_fresh_object_retained_after_reader_correction': True,
         'all_owned': 28, 'public': 16, 'internal_generated': 12, 'private': 0,
         'native_stored_indexed_sets_equal': True, 'all_private_generated_included': True,
         'standard_three_only': True, 'strict_safety': True,
         'actual_loader': len(actual), 'old_selected_modules': len(pairs),
         'actual_rebuilt277_overlap': read(E / 'fresh277-overlap.json')['actual_overlap'],
         'native_family_files': len(families), 'controlled_hashes': len(controls),
         'before_after_fixed': True, 'source_zero_diagnostics': True,
         'successful_reader_warning_headers': run['warning_headers'],
         'first_reader_failure_preserved': True, 'first_reader_failure_is_author_math_failure': False,
         'whole_halfspace_literal_consumer_compiled': True,
         'same_F_and_center_literal_consumer_compiled': True,
         'actual_seed_Unit_anchored_consumer_compiled': True,
         'arbitrary_index_anchored_family_without_whole_domain_LF_claimed': False,
         'author_target_or_development_fallback': False, 'root_integration_claimed': False,
         'whole_holes_or_S2_claimed': False,
         'fresh_compile': first_runs[1], 'final_reader': run}
    save('verification.json', v)
    print(json.dumps(v, indent=2), flush=True)
except BaseException as exc:
    save('failure.json', {'status': 'FAILED_READER_ATTEMPT_PRESERVED', 'exception': repr(exc),
                         'traceback': traceback.format_exc()})
    raise
