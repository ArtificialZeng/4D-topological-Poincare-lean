"""Small fresh native gate. Header parser/audit mechanics reuse the accepted review.
No mathematical result is imported from a development target; no old file is written.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, importlib.util, json, os, re, subprocess, sys, time

sys.dont_write_bytecode = True
R = Path(__file__).resolve().parent
ROOT = R.parents[2]
AUTHOR = ROOT / 'research/terminal_codex_wave_20261018/proper_flow_review/resume-003'
EV = R / 'evidence'
OBJ = EV / 'objects'
PEER = ROOT / 'research/terminal_codex_wave_20261018/parametric_compactification/resume-010'
TARGETS = ['LashofHandleContract', 'LashofContractAudit']
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()

spec = importlib.util.spec_from_file_location('accepted_gate_helpers', AUTHOR.parent / 'verify.py')
helper = importlib.util.module_from_spec(spec)
spec.loader.exec_module(helper)

def save(p, value):
    p.write_text(json.dumps(value, indent=2, ensure_ascii=False) + '\n')

def family(p):
    return sorted(a for a in p.parent.glob(p.stem + '.*') if a.is_file())

def main():
    EV.mkdir(exist_ok=False)
    OBJ.mkdir(exist_ok=False)
    cfg = json.loads((PEER / 'evidence/environment.json').read_text())
    tool = Path(cfg['tool'])
    cwd = Path(cfg['cwd'])
    version = subprocess.check_output([str(tool), '--version'], text=True).strip()
    assert version.startswith('Lean (version 4.35.0,')
    base = [Path(p) for p in cfg['LEAN_PATH'].split(':')
            if Path(p).is_relative_to(ROOT / 'stable435') or
            Path(p).is_relative_to(ROOT / 'toolchains')]
    assert base and all('/research/' not in str(p) for p in base)
    env = os.environ.copy()
    for key in ('LEAN_SYSROOT', 'LEAN_SRC_PATH'):
        env.pop(key, None)
    env['LEAN_PATH'] = ':'.join(map(str, [OBJ] + base))
    roots = [cwd, ROOT / 'stable435/differential-geometry']
    roots += sorted(p for p in (cwd / '.lake/packages').iterdir()
                    if p.is_dir() and not p.name.startswith('.'))
    roots += [tool.parent.parent / 'src/lean', tool.parent.parent / 'src/lean/lake']
    fresh = {n: AUTHOR / (n + '.lean') for n in TARGETS}
    for p in fresh.values():
        s = re.sub(r'"(?:\\.|[^"\\])*"', '""', helper.clean(p.read_text()))
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|partial|implemented_by)\b', s), p
    def old_object(n):
        relative = Path(*n.split('.')).with_suffix('.olean')
        return next((p / relative for p in base if (p / relative).is_file()), None)
    assert all(old_object(n) is None for n in fresh)
    resolved, headers, order = {}, {}, []
    def visit(n):
        if n in resolved:
            return
        relative = Path(*n.split('.')).with_suffix('.lean')
        p = fresh.get(n) or next((root / relative for root in roots if (root / relative).is_file()), None)
        assert p, ('missing source', n)
        resolved[n] = p.resolve()
        headers[n] = helper.imports(p)
        for m in headers[n]:
            visit(m)
        order.append(n)
    for n in TARGETS:
        visit(n)
    receipt = json.loads((PEER / 'root-acceptance.json').read_text())
    assert receipt['status'] == 'ROOT_ACCEPTED_ACTUAL_INDEX_TWO_RAW_ENTRY_AND_ONE_HANDLE_STEP'
    assert sha(PEER / 'verification.json') == receipt['verification_sha256']
    assert sha(PEER / 'REPORT.md') == receipt['report_sha256']
    assert sha(PEER / 'FINAL_FREEZE.json') == receipt['freeze_sha256']
    caches = [(PEER, json.loads((PEER / 'evidence/cache-reuse.json').read_text())),
              (AUTHOR.parent / 'resume-002', json.loads(
                  (AUTHOR.parent / 'resume-002/evidence/cache-provenance.json').read_text()))]
    tracked = set(resolved.values()) | {tool, Path(__file__).resolve(), AUTHOR.parent / 'verify.py'}
    acceptance = {}
    for peer in [AUTHOR.parent, AUTHOR.parent / 'resume-002', PEER]:
        ff = peer / 'FINAL_FREEZE.json'
        freeze = json.loads(ff.read_text())
        entries = freeze.get('frozen_files', freeze.get('artifacts', {}))
        assert entries
        tracked.update([ff, peer / 'root-acceptance.json'])
        for name, d in entries.items():
            p = Path(name) if Path(name).is_absolute() else peer / name
            assert sha(p) == d['sha256'] and p.stat().st_size == d['bytes'], ('accepted artifact drift', p)
            tracked.add(p.resolve())
        acceptance[str(peer)] = dict(receipt_sha256=sha(peer / 'root-acceptance.json'),
            final_freeze_sha256=sha(ff), frozen_artifact_count=len(entries))
    provenance = {}
    for n, p in sorted(resolved.items()):
        if n in fresh:
            continue
        old = old_object(n)
        assert old, ('missing object', n)
        physical = old.resolve()
        candidates = [(peer, cache[n]) for peer, cache in caches if n in cache]
        assert candidates, ('not present in accepted native closures', n)
        matches = [(peer, d) for peer, d in candidates if str(p) == d['source'] and
            sha(p) == d['source_sha256'] and str(physical) == d['physical_object'] and
            sha(physical) == d['object_sha256']]
        assert matches, ('no accepted exact source/physical cache pair', n)
        peer, prior = matches[0]
        assert str(p) == prior['source'] and sha(p) == prior['source_sha256'], ('accepted source differs', n)
        assert str(physical) == prior['physical_object'] and sha(physical) == prior['object_sha256'], ('accepted object differs', n)
        artifacts = family(physical)
        tracked.update(a.resolve() for a in artifacts)
        provenance[n] = dict(source=str(p), source_sha256=sha(p), selected_logical_object=str(old),
            physical_object=str(physical), object_sha256=sha(physical),
            origin='Exact original native source/cache pair from ROOT_ACCEPTED receipt; not rebuilt',
            matching_accepted_receipts=[str(p / 'root-acceptance.json') for p, _ in matches],
            artifacts={str(a): sha(a) for a in artifacts})
    # Extra read-only semantic sources and primary/advisory evidence, not fresh imports.
    smoothing = cwd / 'Poincare4D/Freedman/Smoothing'
    semantic = [smoothing / 'MicrobundleGerms.lean', smoothing / 'ActualPunctureTangent.lean',
        smoothing / 'ActualSmoothingConsumer.lean', smoothing / 'Microbundle/BundleMapRepresentatives.lean',
        smoothing / 'Microbundle/HornRepresentativeExtension.lean']
    semantic += [smoothing / ('OpenImmersion/' + n + '.lean') for n in
        ['FormalImmersionSeed', 'FormalImmersionPullback', 'FormalImmersionReverse', 'ActualLocalImmersion',
         'NearbyRegularImmersion', 'LocalHomeomorphSmoothing', 'OpenImmersionConsumer']]
    source_dir = ROOT / 'research/parallel_codex/open_smoothing_source/sources'
    semantic += [source_dir / n for n in ['lashof_aarhus1970_pp282_355.pdf',
        'lashof_aarhus1970_pp282_355.txt', 'aarhus1970_volume2.djvu', 'aarhus1970_volume2.txt']]
    semantic += [ROOT / 'research/claude_coordination/consultation-013-independent-review.md',
        ROOT / 'research/claude_guidance/consultation-015.md',
        ROOT / 'research/parallel_codex/edwards_kirby_finite_gluing/HandleRawEntry.lean',
        ROOT / 'research/parallel_codex/edwards_kirby_periodization/next-global-consumer-review/REPORT.md']
    semantic += [ROOT / f'research/parallel_codex/edwards_kirby_periodization/next-global-consumer-review/aarhus-p{p}.png'
        for p in [318, 319, 320, 321]]
    tracked.update(semantic)
    for root in [cwd, ROOT / 'stable435/differential-geometry'] + roots[2:-2]:
        for name in ['lean-toolchain', 'lake-manifest.json', 'lakefile.toml', 'lakefile.lean']:
            if (root / name).is_file():
                tracked.add((root / name).resolve())
    tracked.update(p.resolve() for p in tool.parent.iterdir() if p.is_file())
    tracked.update(p.resolve() for p in tool.parent.parent.glob('lib/lean/*')
                   if p.is_file() and p.suffix in {'.dylib', '.so', '.a'})
    save(EV / 'environment.json', dict(tool=str(tool), cwd=str(cwd), LEAN_PATH=env['LEAN_PATH'],
        source_search_paths=list(map(str, roots)), accepted_pair_receipts=[str(p / 'root-acceptance.json') for p, _ in caches],
        research_object_prefixes=[], target_fallbacks=[], namespace_shadowing=False))
    save(EV / 'source-resolution.json', {n: dict(source=str(p), sha256=sha(p), imports=headers[n])
        for n, p in sorted(resolved.items())})
    save(EV / 'cache-provenance.json', provenance)
    save(EV / 'accepted-receipts.json', acceptance)
    # Bind the immutable author deliverable without writing any of it.
    authorfreeze = json.loads((AUTHOR/'FINAL_FREEZE.json').read_text())
    for name, d in authorfreeze['frozen_files'].items():
        p = AUTHOR/name
        assert sha(p) == d['sha256'] and p.stat().st_size == d['bytes'], ('author frozen drift', p)
        tracked.add(p.resolve())
    tracked.update([AUTHOR/'FINAL_FREEZE.json', AUTHOR/'verification.json', AUTHOR/'SOURCE_FREEZE.json'])
    save(EV / 'author-freeze-match.json', dict(source_count=2, frozen_artifact_count=len(authorfreeze['frozen_files']), all_match=True, source_freeze_sha256=sha(AUTHOR/'SOURCE_FREEZE.json'), final_freeze_sha256=sha(AUTHOR/'FINAL_FREEZE.json')))
    save(EV / 'semantic-inputs.json', {str(p): sha(p) for p in semantic})
    save(R / 'source-sha256.json', {p.name: sha(p) for p in fresh.values()})
    save(R / 'SOURCE_FREEZE.json', dict(status='FROZEN_CONTRACT_SOURCES_BEFORE_FRESH_NATIVE_BUILD',
        sources={n: dict(source=str(p), sha256=sha(p), lines=len(p.read_text().splitlines()),
            explicit_imports=headers[n]) for n, p in fresh.items()},
        output_prefix=str(OBJ), output_prefix_initially_empty=not any(OBJ.iterdir()),
        fresh_modules=TARGETS, reference_rebuilds=[], deep_inputs_proved=False))
    tracked.update([R / 'SOURCE_FREEZE.json', R / 'source-sha256.json', EV / 'environment.json'])
    loader = '''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames do
    liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
'''
    external = sorted({n for m in TARGETS for n in headers[m] if n not in fresh})
    prior_input = ''.join('import ' + n + '\n' for n in external) + loader
    reader_input = 'import LashofContractAudit\n' + loader + '''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`LashofHandleContract, `LashofContractAudit]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (n, ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if targets.contains m then
        if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial declaration {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then throwError "implemented_by {n}"
        if ci matches .axiomInfo _ then throwError "New axiom {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Disallowed axioms {n}: {axs}"
        liftIO <| IO.println s!"DECL\t{m}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
'''
    signatures = 'import LashofHandleContract\n' + ''.join(
        '#print LashofHandleContract.' + n + '\n' for n in ['RegularFamily', 'AgreeNear',
        'CubicalIndexOneHandleInput', 'TheoremCOpenEuclideanInput', 'identity_handle_data']) + ''.join(
        '#check LashofHandleContract.' + n + '\n' for n in ['RegularFamily.restrict',
        'RegularFamily.restrict_eval', 'RegularFamily.ofInjectiveEuclidean',
        'RegularFamily.ofInjectiveEuclidean_eval', 'AgreeNear.trans', 'actual_domains_nonempty'])
    for name, data in [('prior-loader.input', prior_input), ('all-owned.input', reader_input),
                       ('public-signatures.input', signatures)]:
        (EV / name).write_text(data)
        tracked.add(EV / name)
    before = {str(p): sha(p) for p in sorted(tracked)}
    save(EV / 'hashes-before.json', before)
    runs = []
    def run(stage, source=None, out=None, stdin=None):
        cmd = [str(tool), '-DautoImplicit=false', '-DmaxHeartbeats=8000000']
        cmd += ['--root=' + str(AUTHOR), str(source)] if source else ['--stdin']
        if out:
            assert not out.exists() and not out.is_symlink()
            cmd += ['-o', str(out)]
        t = time.monotonic()
        p = subprocess.run(cmd, input=stdin, cwd=cwd, env=env, capture_output=True, text=True)
        log = p.stdout + p.stderr
        (EV / (stage + '.log')).write_text(log)
        row = dict(stage=stage, command=cmd, exit_code=p.returncode,
            seconds=round(time.monotonic()-t, 3), warnings=log.count('warning:'), output_bytes=len(log.encode()))
        if out:
            row.update(source_sha256=sha(source), output=str(out), output_initially_absent=True,
                object_sha256=sha(out) if out.is_file() else None)
        runs.append(row)
        save(EV / 'runs.json', runs)
        print(stage, p.returncode, row['warnings'], row['output_bytes'], flush=True)
        if p.returncode:
            print(log, flush=True)
        assert p.returncode == 0 and row['warnings'] == 0 and 'error:' not in log, (stage, log)
        if out:
            assert not log, (stage, log)
        return log
    def loaders(log):
        result = {}
        for line in log.splitlines():
            if line.startswith('LOAD\t'):
                _, n, p = line.split('\t')
                assert n not in result
                result[n] = dict(selected_path=p, physical_object=str(Path(p).resolve()), sha256=sha(p))
        return result
    old = loaders(run('prior-loader', stdin=prior_input))
    assert set(old) == set(resolved) - set(TARGETS)
    for n, p in old.items():
        d = provenance[n]
        assert p['selected_path'] == d['selected_logical_object']
        assert p['physical_object'] == d['physical_object'] and p['sha256'] == d['object_sha256']
    save(EV / 'prior-loader.json', old)
    for n in TARGETS:
        run(n, fresh[n], OBJ / (n + '.olean'))
    log = run('all-owned', stdin=reader_input)
    loaded = loaders(log)
    assert set(loaded) == set(resolved)
    for n, d in loaded.items():
        if n in fresh:
            p = OBJ / (n + '.olean')
            assert d['selected_path'] == d['physical_object'] == str(p) and not p.is_symlink()
        else:
            assert d == old[n]
    rows = []
    for line in log.splitlines():
        if line.startswith('DECL\t'):
            _, m, n, i, p, a = line.split('\t')
            axs = [x.strip() for x in a.strip('[]').split(',') if x.strip()]
            rows.append(dict(module=m, name=n, internal=i == 'true', private=p == 'true', axioms=axs))
    assert rows and len(rows) == len({r['name'] for r in rows})
    assert all(set(r['axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'} for r in rows)
    counts = {n: sum(r['module'] == n for r in rows) for n in TARGETS}
    assert counts['LashofContractAudit'] == 0
    save(EV / 'all-owned-declarations.json', rows)
    save(EV / 'compiled-owner-census.json', {n: [r for r in rows if r['module'] == n] for n in TARGETS})
    save(EV / 'actual-loader-provenance.json', {n: dict(**d, source=str(resolved[n]),
        source_sha256=sha(resolved[n])) for n, d in sorted(loaded.items())})
    run('public-signatures', stdin=signatures)
    after = {str(p): sha(p) for p in sorted(tracked)}
    save(EV / 'hashes-after.json', after)
    assert before == after, ('read-only drift', [p for p in before if before[p] != after[p]])
    save(EV / 'fresh-object-artifacts.json', {n: {str(p): sha(p) for p in family(OBJ / (n + '.olean'))}
        for n in TARGETS})
    (R / 'ALL_OWNED_DECLARATIONS.tsv').write_text('module\tname\tprivate\tinternal\taxioms\n' + ''.join(
        '\t'.join([r['module'], r['name'], str(r['private']), str(r['internal']), ','.join(r['axioms'])]) + '\n'
        for r in rows))
    v = dict(status='INDEPENDENT_FRESH_TWO_SOURCE_NATIVE_PASS', independent_verification=True, target_author=False,
        task='Independent review of source-to-Lean contract and proved operations; neither B nor C is proved',
        fresh_whole_sources=TARGETS, fresh_reference_sources=[], fresh_source_count=len(TARGETS),
        toolchain=version, zero_fresh_source_diagnostics=True, compiled_counts=counts,
        all_owned_declarations=len(rows), private_count=sum(r['private'] for r in rows),
        internal_count=sum(r['internal'] for r in rows), allowed_axioms=['propext', 'Classical.choice', 'Quot.sound'],
        observed_axioms=sorted({a for r in rows for a in r['axioms']}),
        all_owned_public_private_generated_safety_pass=True, auditor_ownership_audited=True,
        audit_method='Native ownership, setExporting false, recursive collectAxioms; reject new axiom/unsafe/partial/implemented_by',
        recursive_source_header_count=len(resolved), actual_loader_count=len(loaded), reused_native_modules=len(old),
        every_reused_pair_matches_root_accepted_receipt=True, target_fallbacks=[],
        tracked_before_after_hash_count=len(before), before_after_hashes_equal=True,
        source_freeze_sha256=sha(R / 'SOURCE_FREEZE.json'), sources={p.name: sha(p) for p in fresh.values()},
        proved_operations=['identity/product regularity', 'actual open spatial restriction',
            'same-map Euclidean parametric injection-to-total-regularity adapter',
            'common-open-neighborhood germ equivalence operations', 'nonempty actual handle/collar identity data'],
        unproved_inputs=['CubicalIndexOneHandleInput', 'TheoremCOpenEuclideanInput'],
        named_gaps=['GAP-KAN: simplicial horn/cubical front-face comparison and Kan promotion',
            'C-to-B good position/squeeze/subdivision', 'other handle indices', 'compact-set E-K globalization',
            'open-manifold realization and formal/actual differential comparison'],
        theorem_B_proved=False, theorem_C_proved=False, smoothing_input_discharged=False,
        original_poincare_theorem_complete=False, root_acceptance_performed=False,
        canonical_integration_performed=False, mechanically_reused_gate_helpers=str(AUTHOR.parent / 'verify.py'),
        write_scope=str(R), runs=runs, recorded_utc=datetime.now(timezone.utc).isoformat())
    save(R / 'verification.json', v)
    print('PASS bounded contract:', len(rows), 'owned declarations;', len(loaded), 'loaded modules;',
          len(before), 'unchanged hashes', flush=True)

if __name__ == '__main__':
    main()
