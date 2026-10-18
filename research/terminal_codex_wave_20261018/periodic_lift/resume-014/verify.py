"""Independent fresh22 native product-flow/original-upper crossing gate, read-only accepted prerequisites.

Mechanical parser/build/native ownership/preservation plumbing adapted from
ROOT_ACCEPTED periodic_lift/resume-013/verify.py (itself based on accepted peer plumbing).
Author verify009.py is a provenance cross-check.
No old declaration closure is re-audited or rebuilt. All writes stay here.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, os, re, subprocess, time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
WAVE = ROOT / 'research/terminal_codex_wave_20261018'
AUTHOR = WAVE / 'proper_joint_handles/resume-009'
PEER8 = HERE.parent / 'resume-013'
PEER7 = WAVE / 'parametric_compactification/resume-012'
PEER6 = WAVE / 'proper_flow_review/resume-002'
OBJECTS = HERE / 'objects'
TOOL = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
VERSION = 'Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
load = lambda p: json.loads(Path(p).read_text())
rel = lambda p: str(Path(p).relative_to(ROOT))


def save(name, value):
    (HERE / name).write_text(json.dumps(value, indent=2, ensure_ascii=False) + '\n')


def progress(milestone, **extra):
    v = load(HERE / 'progress.json')
    v.update(status='fresh22_gate_running', milestone=milestone,
             updated=datetime.now(timezone.utc).isoformat(), **extra)
    save('progress.json', v)


def clean(text):
    result = []; offset = 0; depth = 0
    while offset < len(text):
        if text.startswith('/-', offset): depth += 1; offset += 2
        elif depth and text.startswith('-/', offset): depth -= 1; offset += 2
        elif depth: offset += 1
        elif text.startswith('--', offset):
            end = text.find('\n', offset); offset = len(text) if end < 0 else end; result.append('\n')
        else: result.append(text[offset]); offset += 1
    return ''.join(result)


def imports(path):
    result = []; prelude = False
    for line in clean(path.read_text()).splitlines():
        line = line.strip()
        if not line or line == 'module': continue
        if line == 'prelude': prelude = True; continue
        m = re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)', line)
        if not m: break
        result.extend(m[1].split())
    if not prelude and 'Init' not in result: result.insert(0, 'Init')
    return result


def main():
    assert not OBJECTS.exists(), 'New object prefix must initially be absent'
    frozen = load(HERE / 'SOURCE_FREEZE.json')
    math = frozen['mathematical_source_order']; aux = frozen['auditors']; own = math + aux
    assert len(math) == 20 and len(aux) == 2 and own == frozen['source_order']
    assert {p.stem for p in AUTHOR.glob('*.lean')} == set(own)
    af = load(AUTHOR / 'final-freeze.json')
    assert af['status'] == 'AUTHOR_COMPLETE_FROZEN_PENDING_NONAUTHOR_REVIEW'
    assert sha(AUTHOR / 'final-freeze.json') == frozen['author_final_manifest_sha256']
    assert sha(AUTHOR / 'verification.json') == frozen['author_verification_sha256']
    for name, expected in af['sha256'].items(): assert sha(AUTHOR / name) == expected
    av = load(AUTHOR / 'verification.json')
    assert av['author_complete'] and av['frozen'] and not av['independent_review']
    tracked = {Path(__file__).resolve(), HERE / 'SOURCE_FREEZE.json', TOOL, HERE / 'prepare.py',
               HERE / 'supplier-comparison.json', HERE / 'semantic-reference-source-lock.json',
               HERE / 'semantic-read-source-snapshot.json'}
    for label in ['author', 'previous']:
        fixed = load(HERE / (label + '-before.json'))
        assert all(sha(ROOT / n) == expected for n, expected in fixed.items())
        tracked.add(HERE / (label + '-before.json')); tracked.update(ROOT / n for n in fixed)

    receipts = {}; accepted_files = set()
    receipt8 = load(PEER8 / 'root-acceptance.json')
    assert receipt8['status'] == 'ROOT_ACCEPTED'
    for key, name in [('verification_sha256', 'verification.json'), ('report_sha256', 'REPORT.md'),
                      ('final_freeze_sha256', 'FINAL_REVIEW_FREEZE.json')]:
        assert receipt8[key] == sha(PEER8 / name)
    freeze8 = load(PEER8 / 'FINAL_REVIEW_FREEZE.json')
    for name, expected in {**freeze8['sources'], **freeze8['artifacts']}.items():
        assert sha(ROOT / name) == expected, ('Accepted008 source/artifact changed', name)
        accepted_files.add((ROOT / name).resolve())
    accepted_files.update([PEER8 / 'root-acceptance.json', PEER8 / 'FINAL_REVIEW_FREEZE.json'])
    receipts[rel(PEER8)] = dict(receipt_sha256=sha(PEER8 / 'root-acceptance.json'),
        verification_sha256=sha(PEER8 / 'verification.json'), freeze_sha256=sha(PEER8 / 'FINAL_REVIEW_FREEZE.json'),
        fixed_artifacts=len(freeze8['artifacts']), status=receipt8['status'])
    for peer, status, freeze_key in [
        (PEER7, 'ROOT_ACCEPTED_NATIVE_ROUNDED_ADJUNCTION_AND_COMPARISON_FAMILY', 'freeze_sha256'),
        (PEER6, 'ROOT_ACCEPTED_BOUNDED_NATIVE_ENTIRE_REGULAR_SLAB_PRODUCT', 'final_freeze_sha256')]:
        receipt = load(peer / 'root-acceptance.json'); assert receipt['status'] == status
        assert receipt['verification_sha256'] == sha(peer / 'verification.json')
        assert receipt['report_sha256'] == sha(peer / 'REPORT.md')
        assert receipt[freeze_key] == sha(peer / 'FINAL_FREEZE.json')
        ff = load(peer / 'FINAL_FREEZE.json')
        for name, record in ff['frozen_files'].items():
            assert sha(peer / name) == record['sha256'], ('Accepted peer freeze changed', str(peer), name)
            accepted_files.add((peer / name).resolve())
        accepted_files.update([peer / 'root-acceptance.json', peer / 'FINAL_FREEZE.json'])
        receipts[rel(peer)] = dict(receipt_sha256=sha(peer / 'root-acceptance.json'),
                                   verification_sha256=sha(peer / 'verification.json'),
                                   freeze_sha256=sha(peer / 'FINAL_FREEZE.json'),
                                   fixed_artifacts=len(ff['frozen_files']), status=status)
    tracked.update(accepted_files)
    cfg = load(AUTHOR / 'environment.json'); pcfg = load(PEER8 / 'environment.json')
    base = list(map(Path, pcfg['LEAN_PATH'].split(':')))
    assert base[0] == PEER8 / 'objects' and base[1] == PEER7 / 'objects' and base[2] == PEER6 / 'objects'
    for d in base:
        assert not d.is_relative_to(AUTHOR)
        assert not any(d.is_relative_to(AUTHOR.parent / ('resume-' + i)) for i in ['003', '004', '005', '006', '007', '008', '009'])
        assert all(not (d / (n + '.olean')).exists() for n in own), ('Target fallback', str(d))
    search = list(map(Path, cfg['source_search_paths']))
    assert search[0] == AUTHOR
    sources = {n: ROOT / frozen['sources'][n]['source'] for n in own}
    for n, p in sources.items():
        assert sha(p) == frozen['sources'][n]['sha256'] == av['sources'][p.name]
        assert not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b', clean(p.read_text()))
    resolved = {}
    def visit(n):
        if n in resolved: return
        if n in sources: p = sources[n]
        else:
            frag = Path(*n.split('.')).with_suffix('.lean')
            p = next((d / frag for d in search if (d / frag).is_file()), None)
            assert p, ('Missing source', n)
        resolved[n] = p.resolve()
        for dependency in imports(p): visit(dependency)
    for n in own: visit(n)
    assert set(n for n, p in resolved.items() if p.parent == AUTHOR) == set(own)
    author_prov = load(AUTHOR / 'evidence/import-provenance.json')
    author_actual = load(AUTHOR / 'evidence/actual-loader-provenance.json')
    author_locks = load(AUTHOR / 'evidence/hashes-after.json')
    assert author_locks == load(AUTHOR / 'evidence/hashes-before.json')
    peer_loader = load(PEER8 / 'actual-loader.json')
    peer_locks = load(PEER8 / 'hashes-after.json')
    assert peer_locks == load(PEER8 / 'hashes-before.json')
    assert set(resolved) - set(own) == set(author_prov)
    assert set(author_prov) == set(peer_loader) - {'NativeComparisonAxiomAudit', 'NativeComparisonAuditCheck'}
    tracked.update(resolved.values())
    cache = {}; differences = []; extra_trace_metadata = []
    for n, p in sorted(resolved.items()):
        if n in own: continue
        frag = Path(*n.split('.')).with_suffix('.olean')
        selected = next((d / frag for d in base if (d / frag).is_file()), None)
        assert selected, ('Missing accepted object', n)
        physical = selected.resolve(); source_hash = sha(p); object_hash = sha(physical)
        accepted = peer_loader[n]; old = author_prov[n]
        assert accepted['source'] == rel(p) and accepted['source_sha256'] == source_hash
        assert accepted['selected_path'] == str(selected) and accepted['physical_object'] == str(physical)
        assert accepted['sha256'] == object_hash
        assert old['source'] == str(p) and old['source_sha256'] == source_hash and old['object_sha256'] == object_hash
        if old['physical_object'] != str(physical):
            differences.append(dict(module=n, author_physical=old['physical_object'], accepted_physical=str(physical), bytes_identical=True))
        family = sorted({physical, *physical.parent.glob(physical.name + '.*'),
                         *physical.parent.glob(physical.stem + '.ir*'),
                         *physical.parent.glob(physical.stem + '.ilean'),
                         *physical.parent.glob(physical.stem + '.trace')})
        family = [q for q in family if q.is_file()]
        artifact_hashes = {}
        for artifact in family:
            value = sha(artifact); artifact_hashes[rel(artifact)] = value
            if rel(artifact) in peer_locks:
                assert peer_locks[rel(artifact)] == value, ('Accepted artifact drift', str(artifact))
            elif artifact in accepted_files:
                pass  # Exact regular peer output was validated in its accepted final freeze above.
            else:
                assert artifact.suffix == '.trace', ('Artifact lacks accepted receipt', n, str(artifact))
                extra_trace_metadata.append(rel(artifact))
            tracked.add(artifact)
        assert rel(p) in peer_locks and peer_locks[rel(p)] == source_hash
        cache[n] = dict(source=rel(p), source_sha256=source_hash,
                         selected_path=str(selected), physical_object=str(physical), sha256=object_hash,
                         header_sha256=hashlib.sha256(physical.read_bytes()[:4096]).hexdigest(),
                         artifacts=artifact_hashes,
                         accepted_exact_source_object_artifact_identity=True,
                         author_prior_source_and_object_bytes_identical=True)
    for d in [ROOT / 'stable435/formal', ROOT / 'stable435/differential-geometry',
              *[p for p in (ROOT / 'stable435/formal/.lake/packages').iterdir() if p.is_dir()]]:
        for name in ['lean-toolchain', 'lakefile.lean', 'lakefile.toml', 'lake-manifest.json']:
            p = d / name
            if p.is_file():
                tracked.add(p.resolve())
                if rel(p.resolve()) in peer_locks: assert sha(p) == peer_locks[rel(p.resolve())]
                if str(p.resolve()) in author_locks: assert sha(p) == author_locks[str(p.resolve())]
    for p in [AUTHOR / 'final-freeze.json', AUTHOR / 'environment.json',
              PEER7 / 'verify.py', PEER8 / 'verify.py', AUTHOR / 'verify009.py']:
        tracked.add(p)
    version = subprocess.check_output([str(TOOL), '--version'], text=True).strip(); assert version == VERSION
    env = os.environ.copy()
    for name in ['LEAN_SYSROOT', 'LEAN_SRC_PATH']: env.pop(name, None)
    env['LEAN_PATH'] = ':'.join(map(str, [OBJECTS, *base]))
    env['PATH'] = str(TOOL.parent) + os.pathsep + env.get('PATH', '')
    save('environment.json', dict(tool=str(TOOL), tool_sha256=sha(TOOL), toolchain=version,
        cwd=str(ROOT / 'stable435/formal'), LEAN_PATH=env['LEAN_PATH'],
        source_search_paths=list(map(str, search)), target_prefix_initially_absent=True,
        no_author003_through009_object_prefix=True, target_fallbacks=[],
        accepted008_prefix=str(PEER8 / 'objects'), accepted007_prefix=str(PEER7 / 'objects'), accepted006_prefix=str(PEER6 / 'objects')))
    tracked.add(HERE / 'environment.json')
    save('real-headers.json', {n: rel(p) for n, p in resolved.items()})
    save('real-import-edges.json', {n: imports(p) for n, p in resolved.items()})
    save('cache-reuse.json', cache)
    save('accepted-provenance.json', dict(receipts=receipts, reused_pair_count=len(cache),
        changed_to_accepted_peer_paths=differences, changed_path_count=len(differences),
        additionally_locked_trace_metadata_without_prior_proof_receipt=extra_trace_metadata,
        trace_metadata_used_as_proof_evidence=False, additional_dependencies=0,
        earlier_proofs_rebuilt=False, earlier_entire_declaration_recensus=False,
        reviewer_authored_targets=[], identified_selected_prerequisite_authorship=[]))
    tracked.add(HERE / 'accepted-provenance.json')
    loader_code = '''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  liftIO do
    for owner in env.header.moduleNames do IO.println s!"LOAD\\t{owner}\\t{← findOLean owner}"
'''
    external = sorted({n for p in sources.values() for n in imports(p) if n not in own})
    prior_input = HERE / 'prior-loader.input'
    prior_input.write_text(''.join('import ' + n + '\n' for n in external) + loader_code)
    audit_input = HERE / 'independent-all-owned.input'
    names = ', '.join('`' + n for n in own)
    audit_input.write_text('import NativeCrossingAuditCheck\n' + loader_code + '''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[''' + names + ''']
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Array Nat := targets.map (fun _ => 0)
  for (name,info) in env.constants.toList do
    if let some index := env.getModuleIdxFor? name then
      let owner := env.header.moduleNames[index.toNat]!
      if let some slot := targets.idxOf? owner then
        let impl := (Lean.Compiler.getImplementedBy? env name).isSome
        if info.isAxiom || info.isUnsafe || info.isPartial || impl then
          throwError "Rejected declaration {name}"
        let axioms ← collectAxioms name
        unless axioms.all allowed.contains do throwError "Disallowed axioms {name}: {axioms}"
        counts := counts.modify slot (· + 1)
        liftIO <| IO.println s!"OWNED\\t{owner}\\t{name}\\t{isPrivateName name}\\t{name.isInternalDetail}\\t{info.isAxiom}\\t{info.isUnsafe}\\t{info.isPartial}\\t{impl}\\t{axioms}"
  for i in [:targets.size] do
    liftIO <| IO.println s!"OWNER\\t{targets[i]!}\\t{counts[i]!}"
''')
    tracked.update([prior_input, audit_input])
    snapshot = lambda: {rel(p): sha(p) for p in sorted(tracked)}
    print('Hashing read-only fixed inputs', len(tracked), flush=True)
    before = snapshot(); save('hashes-before.json', before)
    progress('Exact ROOT_ACCEPTED008/007/006 source/object/artifact identities locked; fresh22 and independent native census starting.',
             prerequisite_count=len(cache), fixed_hash_count=len(before))
    OBJECTS.mkdir(); assert not list(OBJECTS.iterdir())
    runs = []
    def run(stage, p, output=None, empty=False):
        command = [str(TOOL), '-DmaxHeartbeats=4000000']
        data = None
        if output:
            assert not output.exists()
            command += ['--root=' + str(AUTHOR), str(p), '-o', str(output)]
        else: command += ['--stdin']; data = p.read_text()
        start = time.monotonic()
        result = subprocess.run(command, input=data, cwd=ROOT / 'stable435/formal', env=env, capture_output=True, text=True)
        log = result.stdout + result.stderr; (HERE / (stage + '.log')).write_text(log)
        row = dict(stage=stage, command=command, exit_code=result.returncode,
                   warnings=log.count('warning:'), output_bytes=len(log.encode()), seconds=round(time.monotonic() - start, 3))
        if output and output.exists(): row.update(output=rel(output), output_initially_absent=True, source_sha256=sha(p), output_sha256=sha(output))
        else: row.update(input_sha256=sha(p), reader_emits_no_object=True)
        runs.append(row); save('runs.json', runs)
        print(stage, result.returncode, row['warnings'], row['output_bytes'], flush=True)
        assert result.returncode == 0 and row['warnings'] == 0 and 'error:' not in log, log[-20000:]
        if empty: assert log == ''
        return log
    def parse_loaders(log):
        result = {}
        for line in log.splitlines():
            if line.startswith('LOAD\t'):
                _, n, p = line.split('\t'); assert n not in result
                result[n] = dict(selected_path=p, physical_object=str(Path(p).resolve()), sha256=sha(p),
                                 source=rel(resolved[n]), source_sha256=sha(resolved[n]))
        return result
    prior_actual = parse_loaders(run('PriorLoader', prior_input))
    assert set(prior_actual) == set(cache)
    for n, record in prior_actual.items():
        assert record['selected_path'] == cache[n]['selected_path']
        assert record['physical_object'] == cache[n]['physical_object'] and record['sha256'] == cache[n]['sha256']
    save('prior-loader.json', prior_actual)
    fresh_objects = {}
    author_artifacts = load(AUTHOR / 'evidence/compiled-artifacts-sha256.json')
    for n in own:
        p = sources[n]; output = OBJECTS / (n + '.olean')
        run(n, p, output, n in math)
        certified = sha(AUTHOR / 'evidence/objects' / (n + '.olean'))
        assert af['sha256']['evidence/objects/' + n + '.olean'] == certified
        fresh_objects[n] = dict(source=rel(p), source_sha256=sha(p), object=rel(output), sha256=sha(output),
                                certified_author_sha256=certified, equals_author_certified=sha(output) == certified)
        progress('Fresh complete source compiled: ' + n, compiled_source_count=len(fresh_objects))
    save('fresh-object-identities.json', fresh_objects)
    assert (HERE / (aux[1] + '.log')).read_text().strip() == 'AUDIT_MODULE_DECLARATIONS\t0'
    # The author command's math-stage loader is a separate diagnostic cross-check.
    author_math_loader = {}
    for line in (HERE / (aux[0] + '.log')).read_text().splitlines():
        if line.startswith('LOADER\t'):
            _, n, p = line.split('\t'); author_math_loader[n] = p
    assert set(author_math_loader) == set(resolved) - set(aux)
    assert len(author_math_loader) == av['actual_loader_module_count']
    log = run('IndependentAllOwned', audit_input)
    actual = parse_loaders(log); assert set(actual) == set(resolved)
    for n, record in actual.items():
        if n in own:
            expected = OBJECTS / (n + '.olean')
            assert record['selected_path'] == record['physical_object'] == str(expected)
            assert not expected.is_symlink() and record['sha256'] == fresh_objects[n]['sha256']
        else: assert record == prior_actual[n]
        if n in author_math_loader: assert author_math_loader[n] == record['selected_path']
    rows = []; owners = {}
    for line in log.splitlines():
        if line.startswith('OWNED\t'):
            _, m, n, private, internal, ax, unsafe, partial, impl, axes = line.split('\t')
            assert ax == unsafe == partial == impl == 'false'
            axioms = [a.strip() for a in axes.removeprefix('#[').removesuffix(']').split(',') if a.strip()]
            assert set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}
            rows.append(dict(module=m, name=n, private=private == 'true', internal=internal == 'true',
                             own_axiom=False, unsafe=False, partial=False, implemented_by=False, axioms=axioms))
        elif line.startswith('OWNER\t'):
            _, m, count = line.split('\t'); owners[m] = int(count)
    assert set(owners) == set(own)
    assert all(sum(r['module'] == n for r in rows) == owners[n] for n in own)
    assert all(owners[n] == 0 for n in aux)
    assert rows and len(rows) == len({r['name'] for r in rows})
    save('compiled-declarations.json', sorted(rows, key=lambda r: (r['module'], r['name'])))
    save('module-census.json', owners); save('actual-loader.json', actual)
    save('mathematical-stage-loader.json', {n: actual[n] for n in author_math_loader})
    frozen_rows = load(AUTHOR / 'evidence/all-compiled-declarations-axioms.json')
    simple = lambda r: (r['module'], r['name'], r['internal'], r['private'], sorted(r['axioms']))
    assert sorted(map(simple, rows)) == sorted(map(simple, frozen_rows))
    save('author-census-comparison.json', dict(independent_count=len(rows), author_frozen_count=len(frozen_rows),
         exact_names_internal_private_axioms_match=True, compiled_auditors_zero=True,
         author_query_not_independent_review=True))
    print('Rechecking exact read-only inputs', flush=True)
    after = snapshot(); save('hashes-after.json', after); assert before == after
    for label in ['author', 'previous']:
        fixed = load(HERE / (label + '-before.json')); current = {n: sha(ROOT / n) for n in fixed}
        save(label + '-after.json', current); assert fixed == current
    result = dict(status='INDEPENDENT_NATIVE_GATE_PASS_PENDING_SEMANTIC_REPORT',
        independent_verification=True, independent_mathematical_review_complete=False, author_verification=False,
        reviewer_authored_targets=[], identified_selected_prerequisite_authorship=[],
        model='gpt-6.1-sol', model_reasoning_effort='max', toolchain=version,
        source_order=own, mathematical_source_order=math, auditors=aux, sources=frozen['sources'],
        fresh_whole_source_count=len(own), mathematical_whole_sources=len(math), auditor_whole_sources=len(aux),
        twenty_math_logs_empty=True, all_twenty_two_zero_warnings_errors=True, all_stages_exit_zero=True,
        compiled_declaration_count=len(rows), mathematical_declarations=sum(owners[n] for n in math),
        auditor_declarations=sum(owners[n] for n in aux), module_census=owners,
        private_count=sum(r['private'] for r in rows), internal_count=sum(r['internal'] for r in rows),
        all_owned_private_generated_public_and_both_auditors_checked=True,
        allowed_axioms=['propext', 'Classical.choice', 'Quot.sound'],
        actual_axioms=sorted({a for r in rows for a in r['axioms']}),
        native_collectAxioms_pass=True, native_safety_pass=True,
        own_axioms_unsafe_partial_implemented_by_rejected=True, native_setExporting_false=True,
        independent_reader_emits_no_object=True, reviewer_compiled_helpers=0,
        source_header_count=len(resolved), full_native_loader_count=len(actual),
        mathematical_stage_loader_count=len(author_math_loader), author_mathematical_loader_count=av['actual_loader_module_count'],
        actual_loader_equals_real_headers=True, reused_accepted_prerequisite_count=len(cache),
        accepted008_007_006_receipts_and_exact_identities_verified=True,
        changed_author_old_paths_to_accepted_peers=len(differences),
        all_fresh_objects_equal_author_certified=all(v['equals_author_certified'] for v in fresh_objects.values()),
        no_author003_through009_object_prefix=True, author_target_development_fallback=False,
        additional_dependencies=0, earlier_proofs_rebuilt=False, earlier_entire_declaration_recensus=False,
        tracked_hash_count=len(before), hashes_unchanged=True, author_fixed_files_unchanged=True,
        previous_fixed_evidence_unchanged=True, final_author_manifest_checked=True,
        mechanical_gate_sources=[dict(source=rel(p), sha256=sha(p)) for p in [PEER7 / 'verify.py', PEER8 / 'verify.py', AUTHOR / 'verify009.py']],
        scope='Constructed full native product flow of accepted actual compact suspension on the same W times real line, endpoint homeomorphism on W, rounded-to-entire-original-upper transport, original lower/handle quotient attachment and unchanged original supplier. Isolated-band and both-end regularity remain conditional; no simultaneous shared-value/end-critical crossing or Poincare completion.',
        product_native_flow_proved=True, original_upper_sublevel_comparison_proved=True,
        shared_critical_values_eliminated=False, original_poincare_complete=False,
        root_acceptance_claimed=False, runs=runs, recorded_utc=datetime.now(timezone.utc).isoformat())
    result['pass'] = True; save('verification.json', result)
    print('INDEPENDENT FRESH22 PASS', len(rows), len(actual), len(author_math_loader), len(before), flush=True)


if __name__ == '__main__': main()
