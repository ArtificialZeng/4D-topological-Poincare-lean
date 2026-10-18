"""NONAUTHOR frozen Casson008 gate. Mechanical parser/census pattern reused read-only.
Only four frozen author sources are compiled; no old declaration is reaudited.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, importlib.util, json, os, re, subprocess, sys, time

sys.dont_write_bytecode = True
R = Path(__file__).resolve().parent
ROOT = R.parents[3]
W = R.parents[1]
A = W / 'casson_whitehead_geometry/resume-008'
P = W / 'periodic_lift/resume-010'
EV = R / 'evidence'
OBJ = R / 'objects'
NAMES = ['ClaspRelativeCutBands', 'ClaspRelativeEndDisks', 'ClaspOriginalBandCoordinates', 'Audit008']
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
def save(p, d): p.write_text(json.dumps(d, indent=2, ensure_ascii=False) + '\n')
def read(p): return json.loads(p.read_text())
def absolute(p, base=ROOT): return Path(p) if Path(p).is_absolute() else base / p
spec = importlib.util.spec_from_file_location('accepted_header_helpers', R.parent / 'verify.py')
helper = importlib.util.module_from_spec(spec)
spec.loader.exec_module(helper)

def main():
    EV.mkdir(exist_ok=False)
    OBJ.mkdir(exist_ok=False)
    av = read(A / 'verification.json')
    source_hashes = read(A / 'source-sha256.json')
    cfg = read(P / 'environment.json')
    tool, cwd = Path(cfg['tool']), Path(cfg['cwd'])
    assert subprocess.check_output([str(tool), '--version'], text=True).strip() == cfg['toolchain']
    tracked = {Path(__file__).resolve(), R.parent / 'verify.py', R.parent / 'resume-003/verify.py', tool}
    protected = {}
    historical_event_streams = {}
    def lock_manifest(base, filename, exclude_events=False):
        manifest = base / filename
        d = read(manifest)
        entries = d.get('frozen_files', d.get('artifacts', d))
        assert isinstance(entries, dict) and entries
        tracked.add(manifest)
        for name, item in entries.items():
            path = absolute(name, ROOT if str(name).startswith(('research/', 'stable435/', 'toolchains/')) else base)
            h = item['sha256'] if isinstance(item, dict) else item
            if exclude_events and path.name == 'events.jsonl':
                historical_event_streams[str(path)] = dict(historical_sha256=h, observed_sha256=sha(path),
                    excluded_reason='Historical orchestrator event stream; not mathematical proof/evidence. No file changed by this reviewer.')
                continue
            assert sha(path) == h, ('frozen artifact changed', path)
            if isinstance(item, dict) and 'bytes' in item: assert path.stat().st_size == item['bytes']
            tracked.add(path.resolve())
        protected[str(manifest)] = dict(sha256=sha(manifest), artifact_count=len(entries))
    lock_manifest(A, 'artifact-sha256.json')
    tracked.add(A / 'STEERING.md')
    receipts = {}
    peers = [(P, 'FINAL_REVIEW_FREEZE.json'), (W / 'periodic_lift/resume-009', 'FINAL_REVIEW_FREEZE.json'),
        (W / 'periodic_lift/resume-008', 'FINAL_REVIEW_FREEZE.json'),
        (ROOT / 'research/parallel_codex/casson_clasp_intersection_independent', 'FINAL_REVIEW_FREEZE.json')]
    for peer, freeze_name in peers:
        rc = peer / 'root-acceptance.json'; receipt = read(rc)
        assert receipt['status'].startswith('ROOT_ACCEPTED')
        assert sha(peer / 'verification.json') == receipt['verification_sha256']
        assert sha(peer / 'REPORT.md') == receipt['report_sha256']
        assert sha(peer / freeze_name) == receipt.get('freeze_sha256', receipt.get('final_freeze_sha256'))
        lock_manifest(peer, freeze_name)
        tracked.add(rc)
        receipts[str(peer)] = dict(receipt_sha256=sha(rc), verification_sha256=sha(peer / 'verification.json'),
            freeze_sha256=sha(peer / freeze_name), status=receipt['status'])
    old003 = W / 'casson_whitehead_geometry/resume-003'
    rc = old003 / 'root-acceptance.json'; receipt = read(rc)
    peer003 = W / 'periodic_lift/resume-005'
    assert receipt['status'] == 'ROOT_ACCEPTED_BOUNDED_SCOPE'
    assert sha(peer003 / 'verification.json') == receipt['review_sha256']
    lock_manifest(peer003, 'final-review-artifact-sha256.json')
    tracked.add(rc)
    receipts[str(peer003)] = dict(receipt=str(rc), receipt_sha256=sha(rc), verification_sha256=receipt['review_sha256'])
    for i in range(3, 8):
        old = W / f'casson_whitehead_geometry/resume-{i:03}'
        if (old / 'artifact-sha256.json').is_file(): lock_manifest(old, 'artifact-sha256.json', exclude_events=True)
    # Preserve the preceding contract003 as frozen evidence, not a mathematical prerequisite.
    lock_manifest(R.parent / 'resume-003', 'FINAL_FREEZE.json')
    prior_sources = {n: absolute(d['source']) for n, d in read(P / 'PREREQUISITE_PROVENANCE.json').items()}
    prior_records = read(P / 'PREREQUISITE_PROVENANCE.json')
    pf = read(P / 'SOURCE_FREEZE.json')
    pv = read(P / 'verification.json')
    for n, d in pf['sources'].items():
        prior_sources[n] = absolute(d['source'])
        prior_records[n] = dict(source=d['source'], source_sha256=d['sha256'],
            independent_object=str(P / 'objects' / (n + '.olean')), sha256=pv['fresh_object_sha256'][n])
    base = list(map(Path, cfg['LEAN_PATH'].split(':')))
    assert not any(p.is_relative_to(A) or p.is_relative_to(A.parent / 'resume-009') for p in base)
    assert all(not (p / (n + '.olean')).is_file() for p in base for n in NAMES)
    fresh = {n: A / (n + '.lean') for n in NAMES}
    for n, p in fresh.items():
        assert sha(p) == source_hashes[p.name] == av['source_sha256'][p.name]
        cleaned = re.sub(r'"(?:\\.|[^"\\])*"', '""', helper.clean(p.read_text()))
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|partial|implemented_by)\b', cleaned), n
    search = list(map(Path, cfg['source_search_paths']))
    resolved, headers = {}, {}
    def visit(n):
        if n in resolved: return
        rel = Path(*n.split('.')).with_suffix('.lean')
        path = fresh.get(n) or prior_sources.get(n) or next((p / rel for p in search if (p / rel).is_file()), None)
        assert path, ('missing source', n)
        resolved[n] = path.resolve(); headers[n] = helper.imports(path)
        for m in headers[n]: visit(m)
    for n in NAMES: visit(n)
    old_cache = read(P / 'cache-reuse.json')
    ah = read(A / 'evidence/final/source-import-headers.json')
    ao = read(A / 'evidence/final/actual-cache-hashes.json')
    assert set(resolved) == set(ao), ('author cache/header closure difference', set(resolved) ^ set(ao))
    assert set(ah) == set(fresh), ('frozen author header manifest has the four direct sources only', set(ah))
    author_source_hashes = read(A / 'evidence/final/hashes-before.json')
    cache, selections, additional = {}, {}, {}
    accepted_artifact_map = {}
    for d in old_cache.values():
        accepted_artifact_map.update({str(absolute(p)): h for p, h in d['artifacts'].items()})
    for n, path in sorted(resolved.items()):
        if n in fresh:
            assert path == Path(ah[n]['path']).resolve() and sha(path) == ah[n]['sha256'], ('author target source differs', n)
        if str(path) in author_source_hashes:
            assert sha(path) == author_source_hashes[str(path)], ('frozen author known source differs', n)
        tracked.add(path)
        if n in fresh: continue
        rel = Path(*n.split('.')).with_suffix('.olean')
        logical = next((p / rel for p in base if (p / rel).is_file()), None)
        assert logical, ('missing object', n)
        physical = logical.resolve(); sh, oh = sha(path), sha(physical)
        assert oh == ao[n]['sha256'], ('frozen author object hash differs', n)
        if n in prior_records:
            d = prior_records[n]
            assert sh == d['source_sha256'] and physical == Path(d['independent_object']).resolve() and oh == d['sha256']
            old_author_object = Path(ao[n]['resolved'])
            assert sha(old_author_object) == oh
            selections[n] = dict(source=str(path), source_sha256=sh, selected_peer_object=str(physical),
                object_sha256=oh, frozen_author_object=str(old_author_object), frozen_author_object_equal=True)
            origin = 'Exact ROOT_ACCEPTED peer prerequisite object, source and object hashes matched before selection'
        elif n in old_cache:
            d = old_cache[n]
            assert path == absolute(d['source']).resolve() and sh == d['source_sha256']
            assert physical == Path(d['resolved_path']) and oh == d['sha256']
            origin = 'Exact original native source/physical cache pair in ROOT_ACCEPTED Casson007 closure'
        else:
            assert not path.is_relative_to(ROOT / 'research') and not physical.is_relative_to(ROOT / 'research')
            origin = 'Additional original native module outside the prior accepted manifest; matches frozen008 known source/object, not prior certification'
        artifacts = {str(p): sha(p) for p in helper.family(physical) if p.is_file()}
        for p, h in artifacts.items():
            if p in accepted_artifact_map: assert h == accepted_artifact_map[p], ('accepted companion differs', p)
            tracked.add(Path(p).resolve())
        d = dict(source=str(path), source_sha256=sh, selected_path=str(logical), physical_object=str(physical),
            object_sha256=oh, artifacts=artifacts, origin=origin, reused_readonly_not_rebuilt=True)
        cache[n] = d
        if origin.startswith('Additional'): additional[n] = d
    for directory in search:
        for name in ['lean-toolchain', 'lakefile.toml', 'lakefile.lean', 'lake-manifest.json']:
            if (directory / name).is_file(): tracked.add((directory / name).resolve())
    tracked.update(p.resolve() for p in tool.parent.iterdir() if p.is_file())
    tracked.update(p.resolve() for p in tool.parent.parent.glob('lib/lean/*')
        if p.is_file() and p.suffix in {'.a', '.so', '.dylib'})
    tracked.update([P / 'environment.json', A / 'environment.json', A / 'evidence/final/environment.json'])
    env = os.environ.copy()
    for k in ['LEAN_SYSROOT', 'LEAN_SRC_PATH']: env.pop(k, None)
    env['LEAN_PATH'] = ':'.join(map(str, [OBJ] + base))
    env['PATH'] = str(tool.parent) + os.pathsep + env.get('PATH', '')
    save(EV / 'environment.json', dict(tool=str(tool), cwd=str(cwd), toolchain=cfg['toolchain'],
        LEAN_PATH=env['LEAN_PATH'], source_search_paths=list(map(str, search)), target_fallbacks=[],
        scope='Only four frozen008 sources rebuilt; five accepted peer prefixes and exact native caches reused read-only'))
    save(EV / 'source-resolution.json', {n: dict(source=str(p), sha256=sha(p), imports=headers[n]) for n, p in sorted(resolved.items())})
    save(EV / 'cache-provenance.json', cache)
    save(EV / 'prerequisite-selections.json', selections)
    save(EV / 'additional-native-closure.json', additional)
    save(EV / 'accepted-receipts.json', receipts)
    save(EV / 'protected-manifests.json', protected)
    save(EV / 'historical-event-streams.json', historical_event_streams)
    save(R / 'source-sha256.json', source_hashes)
    save(R / 'SOURCE_FREEZE.json', dict(status='FROZEN_NONAUTHOR_TARGETS_BEFORE_FRESH_BUILD',
        author=str(A), sources={n: dict(source=str(p), sha256=sha(p), lines=len(p.read_text().splitlines())) for n, p in fresh.items()},
        fresh_modules=NAMES, references_rebuilt=[], output_prefix_initially_empty=not any(OBJ.iterdir()),
        mechanically_shared_helpers=str(R.parent / 'verify.py'), predecessor_gate=str(R.parent / 'resume-003/verify.py')))
    loader = '''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames do
    liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
'''
    direct = sorted({n for m in NAMES for n in headers[m] if n not in NAMES})
    prior_input = ''.join('import ' + n + '\n' for n in direct) + loader
    auditor = 'import Audit008\n' + loader + '''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`ClaspRelativeCutBands, `ClaspRelativeEndDisks, `ClaspOriginalBandCoordinates, `Audit008]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (n, ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if targets.contains m then
        if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial declaration {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then throwError "implemented_by {n}"
        if ci matches .axiomInfo _ then throwError "Own axiom {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Disallowed axioms {n}: {axs}"
        liftIO <| IO.println s!"DECL\t{m}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
'''
    for name, data in [('prior-loader.input', prior_input), ('all-owned.input', auditor)]:
        (EV / name).write_text(data); tracked.add(EV / name)
    tracked.update([EV / 'environment.json', R / 'SOURCE_FREEZE.json', R / 'source-sha256.json'])
    before = {str(p): sha(p) for p in sorted(tracked)}
    save(EV / 'hashes-before.json', before)
    print('PREFLIGHT', len(resolved), 'headers;', len(selections), 'accepted peer objects;', len(additional), 'additional native;', len(before), 'tracked hashes', flush=True)
    runs = []
    def run(stage, source=None, out=None, stdin=None):
        cmd = [str(tool), '-DautoImplicit=false', '-DmaxHeartbeats=8000000']
        cmd += ['--root=' + str(A), str(source)] if source else ['--stdin']
        if out:
            assert not out.exists() and not out.is_symlink(); cmd += ['-o', str(out)]
        start = time.monotonic()
        q = subprocess.run(cmd, input=stdin, cwd=cwd, env=env, capture_output=True, text=True)
        log = q.stdout + q.stderr; (EV / (stage + '.log')).write_text(log)
        row = dict(stage=stage, command=cmd, exit_code=q.returncode, seconds=round(time.monotonic()-start, 3), warnings=log.count('warning:'), output_bytes=len(log.encode()))
        if out: row.update(source_sha256=sha(source), output=str(out), output_initially_absent=True, object_sha256=sha(out) if out.is_file() else None)
        runs.append(row); save(EV / 'runs.json', runs)
        print(stage, q.returncode, row['warnings'], row['output_bytes'], flush=True)
        assert q.returncode == 0 and row['warnings'] == 0 and 'error:' not in log, (stage, log)
        if out: assert not log, (stage, log)
        return log
    def loaders(log):
        d = {}
        for line in log.splitlines():
            if line.startswith('LOAD\t'):
                _, n, p = line.split('\t'); assert n not in d
                d[n] = dict(selected_path=p, physical_object=str(Path(p).resolve()), sha256=sha(p))
        return d
    old = loaders(run('prior-loader', stdin=prior_input))
    assert set(old) == set(cache)
    for n, d in old.items():
        c = cache[n]; assert d['selected_path'] == c['selected_path'] and d['physical_object'] == c['physical_object'] and d['sha256'] == c['object_sha256']
    save(EV / 'prior-loader.json', old)
    for n in NAMES: run(n, fresh[n], OBJ / (n + '.olean'))
    log = run('independent-all-owned', stdin=auditor)
    actual = loaders(log); assert set(actual) == set(resolved)
    for n, d in actual.items():
        if n in fresh:
            assert d['selected_path'] == d['physical_object'] == str(OBJ / (n + '.olean'))
            assert not (OBJ / (n + '.olean')).is_symlink()
        else: assert d == old[n]
    rows = []
    for line in log.splitlines():
        if line.startswith('DECL\t'):
            _, m, n, i, p, a = line.split('\t')
            axs = [x.strip() for x in a.strip('[]').split(',') if x.strip()]
            assert set(axs) <= {'propext', 'Classical.choice', 'Quot.sound'}
            rows.append(dict(module=m, name=n, internal=i == 'true', private=p == 'true', axioms=axs))
    assert len(rows) == len({r['name'] for r in rows}) == 107
    counts = {n: sum(r['module'] == n for r in rows) for n in NAMES}
    assert counts == {n: av['module_counts'][n]['all_compiled'] for n in NAMES}
    frozen_rows = read(A / 'evidence/final/compiled-declarations.json')
    simple = lambda r: (r['module'], r['name'], r['internal'], r['private'], sorted(r['axioms']))
    assert sorted(map(simple, rows)) == sorted(map(simple, frozen_rows))
    save(EV / 'all-owned-declarations.json', rows)
    save(EV / 'compiled-owner-census.json', {n: [r for r in rows if r['module'] == n] for n in NAMES})
    save(EV / 'author-census-comparison.json', dict(exact_names_flags_axioms_match=True, all107=True, auditor_owned_count=counts['Audit008']))
    save(EV / 'actual-loader-provenance.json', {n: dict(**d, source=str(resolved[n]), source_sha256=sha(resolved[n])) for n, d in sorted(actual.items())})
    save(EV / 'fresh-object-artifacts.json', {n: {str(p): sha(p) for p in helper.family(OBJ / (n + '.olean'))} for n in NAMES})
    (R / 'ALL_OWNED_DECLARATIONS.tsv').write_text('module\tname\tprivate\tinternal\taxioms\n' + ''.join('\t'.join([r['module'], r['name'], str(r['private']), str(r['internal']), ','.join(r['axioms'])])+'\n' for r in rows))
    after = {str(p): sha(p) for p in sorted(tracked)}; save(EV / 'hashes-after.json', after)
    assert before == after, ('readonly drift', [p for p in before if before[p] != after[p]])
    v = dict(status='NATIVE_PASS_PENDING_INDEPENDENT_MATHEMATICAL_REPORT', model='gpt-6.1-sol', model_reasoning_effort='max',
        independent_nonauthor_review=True, reviewer_authored_targets=[], fresh_whole_sources=NAMES,
        fresh_source_count=4, fresh_mathematical_lines=650, fresh_audit_lines=30, reference_sources_rebuilt=[],
        toolchain=cfg['toolchain'], whole_sources_zero_diagnostics=True, all_owned_declarations=len(rows), compiled_counts=counts,
        mathematical_declarations=101, auditor_declarations=6, internal_or_private_count=sum(r['private'] or r['internal'] for r in rows),
        private_count=sum(r['private'] for r in rows), internal_count=sum(r['internal'] for r in rows),
        allowed_axioms=['propext', 'Classical.choice', 'Quot.sound'], observed_axioms=sorted({x for r in rows for x in r['axioms']}),
        all_owned_public_private_generated_auditor_std3_safety_pass=True,
        audit_method='Independent stdin native owner census, setExporting false, recursive collectAxioms; reject own axiom/unsafe/partial/implemented_by; no old declaration census',
        recursive_source_headers=len(resolved), actual_findOLean_count=len(actual), header_loader_exact=True,
        reused_prerequisite_objects=len(cache), matched_accepted_peer_objects=len(selections),
        additional_original_native_count=len(additional), additional_native_prior_certification_claimed=False,
        no_author008_target_fallback=True, no_author009_imports=True, exact_source_object_selections=True,
        tracked_hash_count=len(before), before_after_hashes_unchanged=True, author_artifacts_unchanged=True,
        prior_frozen_proofs_reviews_and_contract003_unchanged=True, mechanically_shared_gate_infrastructure=True,
        source_freeze_sha256=sha(R / 'SOURCE_FREEZE.json'), sources=source_hashes,
        fresh_objects_equal_author_final={n: sha(OBJ / (n+'.olean')) == av['object_sha256'][n] for n in NAMES},
        ambient_relative_recognition_proved=False, casson_standardness_proved=False, original_poincare_complete=False,
        root_acceptance_performed=False, canonical_integration_performed=False, write_scope=str(R),
        runs=runs, recorded_utc=datetime.now(timezone.utc).isoformat())
    save(EV / 'native-verification.json', v)
    print('NATIVE PASS', len(rows), 'owned declarations;', len(actual), 'loaded headers;', len(before), 'unchanged hashes', flush=True)

if __name__ == '__main__': main()
