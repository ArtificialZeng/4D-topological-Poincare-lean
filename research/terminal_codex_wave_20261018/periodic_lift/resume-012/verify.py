"""Nonauthor fresh15 gate with exact accepted native prerequisite reuse.

Import/comment parser and whole-build/native ownership/preservation plumbing
adapted from ROOT_ACCEPTED resume-011/verify.py and target author evidence/verify.py.
Only the fifteen targets and a zero-declaration reviewer auditor are compiled.
No old canonical declaration closure is re-audited or rebuilt.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import os
import re
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
AUTHOR = ROOT / 'research/parallel_codex/edwards_kirby_uniform_handle_step'
PROMOTION = ROOT / 'research/parallel_codex/edwards_kirby_finite_gluing/integration-image-reparam'
CLOSED = ROOT / 'research/parallel_codex/edwards_kirby_finite_gluing/closed-extension-independent'
OBJECTS = HERE / 'objects'
TOOL = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
VERSION = 'Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
AUDIT = 'IndependentUniformHandleAudit'
SPECIAL = {'Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.' + m
           for m in ['HandleImageConstancy', 'HandleSourceReparametrization']}


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def load(p):
    return json.loads(Path(p).read_text())


def rel(p):
    return str(Path(p).relative_to(ROOT))


def save(name, value):
    (HERE / name).write_text(json.dumps(value, indent=2, ensure_ascii=False) + '\n')


def clean(text):
    result = []
    offset = 0
    depth = 0
    while offset < len(text):
        if text.startswith('/-', offset):
            depth += 1
            offset += 2
        elif depth and text.startswith('-/', offset):
            depth -= 1
            offset += 2
        elif depth:
            offset += 1
        elif text.startswith('--', offset):
            end = text.find('\n', offset)
            offset = len(text) if end < 0 else end
            result.append('\n')
        else:
            result.append(text[offset])
            offset += 1
    return ''.join(result)


def imports(path):
    result = []
    prelude = False
    for line in clean(path.read_text()).splitlines():
        line = line.strip()
        if not line or line == 'module':
            continue
        if line == 'prelude':
            prelude = True
            continue
        match = re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)', line)
        if not match:
            break
        result.extend(match[1].split())
    if not prelude and 'Init' not in result:
        result.insert(0, 'Init')
    return result


def main():
    assert not OBJECTS.exists(), 'Fresh prefix must initially be absent'
    inputs = load(HERE / 'SOURCE_FREEZE.json')
    mods = inputs['source_order']
    assert len(mods) == 15 and len(set(mods)) == 15
    tracked = {Path(__file__).resolve(), HERE / 'SOURCE_FREEZE.json', TOOL}
    af = load(AUTHOR / 'FINAL_FREEZE.json')
    assert af['status'] == 'AUTHOR_FINAL_FREEZE'
    assert sha(AUTHOR / 'FINAL_FREEZE.json') == inputs['author_final_manifest_sha256']
    for name, expected in af['hashes'].items():
        assert sha(ROOT / name) == expected, ('Author final freeze changed', name)
        tracked.add(ROOT / name)
    for label in ['author', 'previous']:
        fixed = load(HERE / (label + '-before.json'))
        assert all(sha(ROOT / name) == expected for name, expected in fixed.items())
        tracked.add(HERE / (label + '-before.json'))
        tracked.update(ROOT / name for name in fixed)
    av = load(AUTHOR / 'evidence/verification.json')
    assert av['status'] == 'AUTHOR_FINAL_PASS' and av['pass']
    assert sha(AUTHOR / 'evidence/verification.json') == inputs['author_verification_sha256']
    sources = {m: ROOT / inputs['sources'][m]['source'] for m in mods}
    for m, p in sources.items():
        assert sha(p) == inputs['sources'][m]['sha256'] == av['source_sha256'][m]
        assert not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b', clean(p.read_text()))

    # Bind only exact accepted prerequisite identities and fixed receipts,
    # not unrelated mutable global status or every old canonical declaration.
    locks = load(AUTHOR / 'accepted-input-locks.json')
    for name, expected in locks.items():
        assert sha(ROOT / name) == expected
        tracked.add(ROOT / name)
    receipt = load(PROMOTION / 'root-acceptance.json')
    assert receipt['status'] == 'ROOT_ACCEPTED_CANONICAL_GENERIC_TWO_SOURCE_PROMOTION'
    assert receipt['canonical_sources'] == 779 and receipt['all_names_owners'] == 18901
    pf = load(PROMOTION / 'FINAL_PROMOTION_FREEZE.json')
    assert sha(PROMOTION / 'FINAL_PROMOTION_FREEZE.json') == receipt['freeze_sha256']
    assert sha(PROMOTION / 'integration-verification.json') == receipt['verification_sha256']
    accepted_metadata = [
        'native-dependency-cache-index.json', 'native-loader.json',
        'native-source-headers.json', 'native-hashes-before.json',
        'native-hashes-after.json', 'default-native-new-object-hashes.json',
    ]
    for name in accepted_metadata:
        p = PROMOTION / name
        assert sha(p) == pf['files'][name]
        tracked.add(p)
    native_index = load(PROMOTION / 'native-dependency-cache-index.json')
    native_loader = load(PROMOTION / 'native-loader.json')
    native_sources = load(PROMOTION / 'native-source-headers.json')
    native_before = load(PROMOTION / 'native-hashes-before.json')
    assert native_before == load(PROMOTION / 'native-hashes-after.json')
    new_native_objects = load(PROMOTION / 'default-native-new-object-hashes.json')
    cr_path = CLOSED.parent / 'closed-extension-root-acceptance.json'
    cr = load(cr_path)
    assert cr['status'] == 'ROOT_ACCEPTED_BOUNDED_SCOPE'
    assert sha(CLOSED / 'verification.json') == cr['verification_sha256']
    assert sha(CLOSED / 'FINAL_REVIEW_FREEZE.json') == cr['freeze_sha256']
    cf = load(CLOSED / 'FINAL_REVIEW_FREEZE.json')
    for name in ['verification.json', 'actual-loader.json', 'objects/ClosedExtensionFamily.olean']:
        assert sha(CLOSED / name) == cf['files'][name]
        tracked.add(CLOSED / name)
    tracked.update([cr_path, CLOSED / 'FINAL_REVIEW_FREEZE.json'])
    closed_loader = load(CLOSED / 'actual-loader.json')

    cfg = load(AUTHOR / 'environment.json')
    paths = list(map(Path, cfg['LEAN_PATH'].split(':')))
    assert paths[0] == AUTHOR / 'evidence/objects'
    paths = paths[1:]
    assert paths[0] == CLOSED / 'objects'
    assert all(not p.is_relative_to(ROOT / 'research') or p == CLOSED / 'objects' for p in paths)
    assert all(not (p / (m + '.olean')).exists() for p in paths for m in mods)
    assert Path(cfg['tool']) == TOOL and Path(cfg['cwd']) == ROOT / 'stable435/formal'
    search = list(map(Path, cfg['source_search_paths']))
    oldcache = load(AUTHOR / 'evidence/cache-reuse.json')
    oldactual = load(AUTHOR / 'evidence/actual-loader.json')
    oldprior = load(AUTHOR / 'evidence/prior-loader.json')
    oldhashes = load(AUTHOR / 'evidence/hashes-before.json')
    assert oldhashes == load(AUTHOR / 'evidence/hashes-after.json')

    audit = HERE / (AUDIT + '.lean')
    owner_names = ', '.join('`' + m for m in mods)
    loader_code = '''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  liftIO do
    for owner in env.header.moduleNames do IO.println s!"LOAD\\t{owner}\\t{← findOLean owner}"
'''
    audit.write_text(''.join('import ' + m + '\n' for m in mods) + loader_code + '''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[''' + owner_names + ''']
  let mut count : Nat := 0
  for (name,info) in env.constants.toList do
    if let some index := env.getModuleIdxFor? name then
      let owner := env.header.moduleNames[index.toNat]!
      if targets.contains owner then
        let impl := (Lean.Compiler.getImplementedBy? env name).isSome
        if info.isAxiom || info.isUnsafe || info.isPartial || impl then
          throwError "Rejected declaration {name}"
        let axioms ← collectAxioms name
        unless axioms.all allowed.contains do throwError "Disallowed axioms {name}: {axioms}"
        count := count + 1
        liftIO <| IO.println s!"OWNED\\t{owner}\\t{name}\\t{isPrivateName name}\\t{name.isInternalDetail}\\t{info.isAxiom}\\t{info.isUnsafe}\\t{info.isPartial}\\t{impl}\\t{axioms}"
  unless count > 0 do throwError "Empty ownership census"
  liftIO <| IO.println s!"TOTAL\\t{count}"
#check EdwardsKirbyUniformHandle.exists_uniform_local_deformation
#check EdwardsKirbyUniformHandle.exists_original_raw_entry
#check EdwardsKirbyUniformHandle.sourceReparametrization_formula
#check EdwardsKirbyUniformHandle.exists_uniform_handle_addition
#check EdwardsKirbyUniformHandle.exists_actual_uniform_handle_step
#check EdwardsKirbyUniformHandle.exists_protected_uniform_handle_step
''')
    prior_imports = list(dict.fromkeys(n for s in sources.values() for n in imports(s) if n not in mods))
    prior = HERE / 'PriorLoader.lean'
    prior.write_text(''.join('import ' + n + '\n' for n in prior_imports) + loader_code)
    helper = HERE / 'AuditHelperOwnership.lean'
    helper.write_text('''import IndependentUniformHandleAudit
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut count : Nat := 0
  for (name,_) in env.constants.toList do
    if let some index := env.getModuleIdxFor? name then
      if env.header.moduleNames[index.toNat]! == `IndependentUniformHandleAudit then
        count := count+1
  unless count==0 do throwError "Unexpected compiled helper declarations"
  liftIO <| IO.println s!"HELPER_TOTAL\\t{count}"
''')
    tracked.update([audit, prior, helper])
    resolved = {}

    def visit(name):
        if name in resolved:
            return
        if name in sources:
            p = sources[name]
        else:
            fragment = Path(*name.split('.')).with_suffix('.lean')
            p = next((d / fragment for d in search if (d / fragment).is_file()), None)
            assert p, ('Missing source', name)
        resolved[name] = p.resolve()
        for dep in imports(p):
            visit(dep)

    for m in mods:
        visit(m)
    assert set(resolved) == set(oldactual)
    assert set(resolved) - set(mods) == set(oldcache) == set(oldprior)
    assert set(oldcache) - set(native_index) == SPECIAL | {'ClosedExtensionFamily'}
    assert 'CompactEmbeddingFamily' not in resolved
    cache = {}
    for name, p in sorted(resolved.items()):
        tracked.add(p)
        if name in mods:
            continue
        fragment = Path(*name.split('.')).with_suffix('.olean')
        selected = next((d / fragment for d in paths if (d / fragment).is_file()), None)
        assert selected, ('Missing object', name)
        physical = selected.resolve()
        expected = oldcache[name]
        source_hash = sha(p)
        object_hash = sha(physical)
        assert rel(p) == expected['source'] and source_hash == expected['source_sha256']
        assert str(selected) == expected['selected_path'] == oldactual[name]['selected_path'] == oldprior[name]['selected_path']
        assert str(physical) == expected['resolved_path'] == oldactual[name]['resolved_path']
        assert object_hash == expected['sha256'] == oldactual[name]['sha256'] == oldprior[name]['sha256']
        family = sorted({physical, *physical.parent.glob(physical.name + '.*'),
                         *physical.parent.glob(physical.stem + '.ir*'),
                         *physical.parent.glob(physical.stem + '.ilean')})
        family = [q for q in family if q.is_file()]
        assert {rel(q) for q in family} == set(expected['artifacts'])
        artifacts = {rel(q): sha(q) for q in family}
        assert all(oldhashes[n] == value for n, value in artifacts.items())
        if name == 'ClosedExtensionFamily':
            assert p == CLOSED.parent / 'ClosedExtensionFamily.lean'
            assert source_hash == cr['source_sha256'] == cf['source_sha256']
            accepted = closed_loader[name]
            assert str(selected) == accepted['selected_path'] and str(physical) == accepted['resolved_path']
            assert object_hash == accepted['sha256'] == cf['files']['objects/ClosedExtensionFamily.olean']
            assert family == [CLOSED / 'objects/ClosedExtensionFamily.olean']
            provenance = 'ROOT_ACCEPTED ClosedExtensionFamily independent object, unchanged; no author object reuse'
        else:
            assert not physical.is_relative_to(ROOT / 'research')
            assert not p.is_relative_to(ROOT / 'research')
            assert str(selected) == native_loader[name]
            assert str(p) == native_sources[name]
            assert native_before[str(p)] == source_hash
            if name in SPECIAL:
                assert object_hash == new_native_objects[str(physical)]
                assert all(new_native_objects[str(ROOT / n)] == value for n, value in artifacts.items())
                provenance = 'ROOT_ACCEPTED canonical779 new-two installed native artifacts; exact accepted default-native hashes'
            else:
                accepted = native_index[name]
                assert accepted['source'] == str(p) and accepted['source_sha256'] == source_hash
                assert accepted['object'] == str(physical) and accepted['object_sha256'] == object_hash
                assert all(native_before[str(ROOT / n)] == value for n, value in artifacts.items())
                provenance = 'Exact selected source/object/artifact identity from ROOT_ACCEPTED canonical779 native manifest; read-only reuse, not rebuilt or individually re-audited'
        tracked.update(family)
        cache[name] = dict(source=rel(p), source_sha256=source_hash,
                           selected_path=str(selected), resolved_path=str(physical),
                           sha256=object_hash,
                           header_sha256=hashlib.sha256(physical.read_bytes()[:4096]).hexdigest(),
                           artifacts=artifacts, provenance=provenance)
    for d in [ROOT / 'stable435/formal', ROOT / 'stable435/differential-geometry',
              *[x for x in (ROOT / 'stable435/formal/.lake/packages').iterdir() if x.is_dir()]]:
        for n in ['lean-toolchain', 'lakefile.toml', 'lakefile.lean', 'lake-manifest.json']:
            p = d / n
            if p.is_file():
                tracked.add(p.resolve())
                assert sha(p) == oldhashes[rel(p.resolve())]
                if str(p.resolve()) in native_before:
                    assert sha(p) == native_before[str(p.resolve())]
    tracked.update([AUTHOR / 'FINAL_FREEZE.json', AUTHOR / 'accepted-input-locks.json',
                    HERE.parent / 'resume-011/verify.py', AUTHOR / 'evidence/verify.py'])
    version = subprocess.check_output([str(TOOL), '--version'], text=True).strip()
    assert version == VERSION
    env = os.environ.copy()
    for name in ['LEAN_SYSROOT', 'LEAN_SRC_PATH']:
        env.pop(name, None)
    env['LEAN_PATH'] = ':'.join(map(str, [OBJECTS, *paths]))
    env['PATH'] = str(TOOL.parent) + os.pathsep + env.get('PATH', '')
    classes = {
        'canonical': sum(n.startswith('Poincare4D.') for n in cache),
        'reference': sum(n.startswith('DifferentialGeometry.') for n in cache),
        'accepted_research': sum(Path(v['resolved_path']).is_relative_to(ROOT / 'research') for v in cache.values()),
    }
    classes['package_toolchain'] = len(cache) - sum(classes.values())
    save('environment.json', dict(tool=str(TOOL), tool_sha256=sha(TOOL), toolchain=version,
        cwd=str(ROOT / 'stable435/formal'), LEAN_PATH=env['LEAN_PATH'],
        source_search_paths=list(map(str, search)), source_order=mods,
        target_fallbacks=[], research_prerequisite_prefixes=[str(CLOSED / 'objects')],
        prior_classification=classes,
        scope='Nonauthor fifteen whole-source fresh target build; ROOT_ACCEPTED canonical779 native/reference/package/toolchain and exact accepted ClosedExtensionFamily reused read-only. No preview, development, author-target or old15 target prefix.'))
    tracked.add(HERE / 'environment.json')
    save('real-headers.json', {n: rel(p) for n, p in resolved.items()})
    save('real-import-edges.json', {n: imports(p) for n, p in resolved.items()})
    save('cache-reuse.json', cache)
    save('accepted-provenance.json', dict(
        canonical_receipt=rel(PROMOTION / 'root-acceptance.json'), canonical_receipt_sha256=sha(PROMOTION / 'root-acceptance.json'),
        canonical_sources=779, canonical_name_owners=18901,
        accepted_native_manifest_sha256=sha(PROMOTION / 'native-dependency-cache-index.json'),
        accepted_new_native_objects_sha256=sha(PROMOTION / 'default-native-new-object-hashes.json'),
        closed_receipt=rel(cr_path), closed_receipt_sha256=sha(cr_path),
        closed_peer_verification_sha256=sha(CLOSED / 'verification.json'),
        closed_peer_freeze_sha256=sha(CLOSED / 'FINAL_REVIEW_FREEZE.json'),
        selected_prerequisite_count=len(cache), selected_classes=classes,
        full_old_canonical_axiom_recensus=False, old_prerequisites_rebuilt=False,
        additional_dependencies=0))
    tracked.add(HERE / 'accepted-provenance.json')
    snapshot = lambda: {rel(p): sha(p) for p in sorted(tracked)}
    before = snapshot()
    save('hashes-before.json', before)
    print('PREFLIGHT PASS', len(cache), 'exact accepted prerequisites;', len(before), 'fixed hashes', flush=True)
    OBJECTS.mkdir()
    assert not list(OBJECTS.iterdir())
    runs = []

    def run(stage, p, root, output=None, empty=False):
        command = [str(TOOL), '-DautoImplicit=false', '--root=' + str(root), str(p)]
        if output:
            assert not output.exists()
            command += ['-o', str(output)]
        start = time.monotonic()
        result = subprocess.run(command, cwd=ROOT / 'stable435/formal', env=env, capture_output=True, text=True)
        log = result.stdout + result.stderr
        (HERE / (stage + '.log')).write_text(log)
        row = dict(stage=stage, command=command, exit_code=result.returncode,
                   seconds=round(time.monotonic() - start, 3),
                   diagnostic_bytes=len(log.encode()), warnings=log.count('warning:'))
        if output and output.is_file():
            row.update(output=rel(output), output_initially_absent=True, output_sha256=sha(output))
        runs.append(row)
        save('runs.json', runs)
        print(stage, result.returncode, len(log.encode()), flush=True)
        assert result.returncode == 0 and 'warning:' not in log and 'error:' not in log, log
        if empty:
            assert log == ''
        return log

    def parse_loaders(log):
        actual = {}
        for line in log.splitlines():
            if line.startswith('LOAD\t'):
                _, name, filename = line.split('\t')
                assert name not in actual
                actual[name] = dict(selected_path=filename, resolved_path=str(Path(filename).resolve()), sha256=sha(filename))
        return actual

    prior_actual = parse_loaders(run('PriorLoader', prior, HERE))
    assert prior_actual == oldprior
    assert set(prior_actual) == set(cache)
    save('prior-loader.json', prior_actual)
    fresh_objects = {}
    for m, p in sources.items():
        output = OBJECTS / (m + '.olean')
        run(m, p, AUTHOR, output, True)
        fresh_objects[m] = dict(source=rel(p), source_sha256=sha(p), object=rel(output),
                                sha256=sha(output), author_certified_sha256=oldactual[m]['sha256'],
                                equals_author_certified=sha(output) == oldactual[m]['sha256'])
    save('fresh-object-identities.json', fresh_objects)
    log = run(AUDIT, audit, HERE, OBJECTS / (AUDIT + '.olean'))
    actual = parse_loaders(log)
    rows = []
    total = None
    for line in log.splitlines():
        if line.startswith('OWNED\t'):
            _, owner, name, private, internal, ax, unsafe, partial, impl, axes = line.split('\t')
            assert ax == unsafe == partial == impl == 'false'
            axioms = [a.strip() for a in axes.removeprefix('#[').removesuffix(']').split(',') if a.strip()]
            assert set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}
            rows.append(dict(module=owner, name=name, private=private == 'true', internal=internal == 'true',
                             own_axiom=False, unsafe=False, partial=False, implemented_by=False, axioms=axioms))
        elif line.startswith('TOTAL\t'):
            total = int(line.split('\t')[1])
    assert total == len(rows) == len({r['name'] for r in rows})
    assert set(actual) == set(resolved)
    for name, record in actual.items():
        if name in mods:
            expected = OBJECTS / (name + '.olean')
            assert record['selected_path'] == record['resolved_path'] == str(expected)
            assert not expected.is_symlink() and record['sha256'] == fresh_objects[name]['sha256']
        else:
            assert record == prior_actual[name]
    save('actual-loader.json', actual)
    save('compiled-declarations.json', sorted(rows, key=lambda r: (r['module'], r['name'])))
    counts = {m: dict(compiled=sum(r['module'] == m for r in rows),
                       internal=sum(r['module'] == m and r['internal'] for r in rows),
                       private=sum(r['module'] == m and r['private'] for r in rows)) for m in mods}
    assert all(v['compiled'] > 0 for v in counts.values())
    save('module-census.json', counts)
    frozen_rows = load(AUTHOR / 'evidence/all-compiled-declarations.json')
    comparable = sorted((r['module'], r['name'], r['internal'], r['private'], sorted(r['axioms'])) for r in rows)
    frozen = sorted((m, n, internal == 'true', private == 'true',
                     sorted(a.strip() for a in axes.removeprefix('[').removesuffix(']').split(',') if a.strip()))
                    for m, n, internal, private, axes in frozen_rows)
    assert comparable == frozen and len(rows) == av['compiled_declarations']
    save('author-census-comparison.json', dict(independent_count=len(rows), author_frozen_count=len(frozen),
        exact_names_internal_private_axioms_match=True, author_query_not_independent_review=True))
    helper_log = run('AuditHelperOwnership', helper, HERE)
    assert helper_log == 'HELPER_TOTAL\t0\n'
    after = snapshot()
    save('hashes-after.json', after)
    assert before == after
    for label in ['author', 'previous']:
        fixed = load(HERE / (label + '-before.json'))
        current = {name: sha(ROOT / name) for name in fixed}
        save(label + '-after.json', current)
        assert current == fixed
    v = dict(status='INDEPENDENT_FRESH15_GATE_PASS_PENDING_SEMANTIC_REPORT',
        independent_verification=True, independent_mathematical_review_complete=False,
        author_verification=False, reviewer_authored_targets=[],
        authoring_roles=inputs['authoring_roles'], model='gpt-6.1-sol', model_reasoning_effort='max',
        fresh_sources=len(mods), source_order=mods, sources=inputs['sources'],
        whole_source_zero_diagnostics=True, compiled_declarations=len(rows),
        internal_count=sum(r['internal'] for r in rows), private_count=sum(r['private'] for r in rows),
        module_census=counts, all_owned_public_private_generated_audited=True,
        reviewer_compiled_helper_declarations=0, native_collectAxioms_pass=True, native_safety_pass=True,
        allowed_axioms=['propext', 'Classical.choice', 'Quot.sound'],
        actual_axioms=sorted({a for r in rows for a in r['axioms']}),
        own_axiom_unsafe_partial_implemented_by_rejected=True, all_stages_exit_zero=True,
        actual_loader_count=len(actual), author_loader_count=av['actual_loader_count'],
        prerequisite_count=len(cache), prerequisite_classification=classes,
        actual_loader_equals_real_headers=True, author_target_or_development_fallback=False,
        canonical_preview_fallback=False, all_fifteen_objects_newly_compiled=True,
        all_fresh_objects_equal_author_certified=all(d['equals_author_certified'] for d in fresh_objects.values()),
        exact_accepted_native_and_closed_provenance=True, additional_dependencies=0,
        old_prerequisites_rebuilt=False, entire_old_canonical_axiom_recensus=False,
        tracked_hash_count=len(before), hashes_unchanged=True,
        author_fixed_files_unchanged=True, previous_fixed_evidence_unchanged=True,
        author_final_manifest_required_and_checked=True, author_final_manifest_sha256=sha(AUTHOR / 'FINAL_FREEZE.json'),
        mechanical_gate_sources=[dict(source=rel(p), sha256=sha(p)) for p in [HERE.parent / 'resume-011/verify.py', AUTHOR / 'evidence/verify.py']],
        toolchain=version, runs=runs,
        scope='Fifteen-source all-indices actual protected one-handle construction; expanded ambient chart, whole attaching collar, protected-boundary trace, annulus separation and strict core placement remain input geometry. Original maps are continuous+injective, not assumed equivalent to IsEmbedding. No global E-K/Lees/S2/Poincare theorem.',
        geometric_inputs_fully_produced=False, full_original_theorem_proved=False, root_acceptance_claimed=False,
        recorded_utc=datetime.now(timezone.utc).isoformat())
    v['pass'] = True
    save('verification.json', v)
    print('INDEPENDENT FRESH15 PASS', len(rows), len(actual), len(before), flush=True)


if __name__ == '__main__':
    main()
