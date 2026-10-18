"""Adapted accepted independent gate: frozen resume-007 fresh4, four accepted peers."""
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
AUTHOR = ROOT / 'research/terminal_codex_wave_20261018/casson_whitehead_geometry/resume-007'
PRIOR003 = AUTHOR.parent / 'resume-003'
PRIOR004 = AUTHOR.parent / 'resume-004'
PRIOR005 = AUTHOR.parent / 'resume-005'
PRIOR006 = AUTHOR.parent / 'resume-006'
PEER003 = HERE.parent / 'resume-005'
PEER004 = ROOT / 'research/parallel_codex/casson_clasp_intersection_independent'
PEER005 = HERE.parent / 'resume-008'
PEER006 = HERE.parent / 'resume-009'
TOOL = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
OBJECTS = HERE / 'objects'
FRESH = ['ReverseClaspLocalization', 'ReverseClaspTubeHomology', 'ReverseClaspZeroFraming', 'Audit007']
AUDIT = 'IndependentZeroFramingAudit'
VERSION = 'Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
sha = lambda path: hashlib.sha256(Path(path).read_bytes()).hexdigest()
load = lambda path: json.loads(Path(path).read_text())
rel = lambda path: str(Path(path).relative_to(ROOT))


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
    assert not OBJECTS.exists(), 'Independent output objects must be initially absent'
    inputs = load(HERE / 'SOURCE_FREEZE.json')
    assert inputs['status'] == 'FROZEN_FINAL_TARGETS_AND_FOUR_ACCEPTED_PRIORS'
    framework = ROOT / inputs['gate_framework']
    assert sha(framework) == inputs['gate_framework_sha256']
    tracked = {Path(__file__).resolve(), HERE / 'SOURCE_FREEZE.json', TOOL, framework}
    for group in ['author_frozen_artifacts', 'accepted_peer_artifacts']:
        for filename, expected in inputs[group].items():
            path = ROOT / filename
            assert sha(path) == expected, ('Changed frozen artifact', group, filename)
            tracked.add(path)
    for snapshot_name in ['author-before.json', 'previous-before.json']:
        tracked.add(HERE / snapshot_name)
        for filename, expected in load(HERE / snapshot_name).items():
            path = ROOT / filename
            assert sha(path) == expected, ('Changed earlier preserved file', filename)
            tracked.add(path)
    assert sha(PEER003 / 'verification.json') == inputs['accepted003_verification_sha256'] == '1b14dfd9d5d6a7a149c17eed6c18b22c2ed0b94a1fb5048fecbf301246907f92'
    assert sha(PEER004 / 'verification.json') == inputs['accepted004_verification_sha256'] == '7b8caf8913c86b84dabf40e3ef80075762763d3111c079813d30969c25498799'
    v003, v004 = load(PEER003 / 'verification.json'), load(PEER004 / 'verification.json')
    r003, r004 = load(PRIOR003 / 'root-acceptance.json'), load(PEER004 / 'root-acceptance.json')
    assert v003['pass'] and v003['independent_mathematical_review'] and v003['all_target_compiled_declarations'] == 196
    assert v004['pass'] and v004['independent_mathematical_review'] and v004['all_compiled_declaration_count'] == 164
    assert r003['status'] == r004['status'] == 'ROOT_ACCEPTED_BOUNDED_SCOPE'
    assert r003['review_sha256'] == sha(PEER003 / 'verification.json')
    assert r004['verification_sha256'] == sha(PEER004 / 'verification.json')
    assert sha(PEER005 / 'verification.json') == inputs['accepted005_verification_sha256'] == 'a7010b0ac6c4f0c1c7eda86199b209ffb35da790a01eedad1cb9f7b295d302af'
    v005 = load(PEER005 / 'verification.json')
    r005 = load(PEER005 / 'root-acceptance.json')
    assert v005['pass'] and v005['independent_mathematical_review'] and v005['all_compiled_declaration_count'] == 95
    assert r005['status'] == 'ROOT_ACCEPTED_BOUNDED_CASSON005_HOMOLOGY_BRIDGES'
    assert r005['verification_sha256'] == sha(PEER005 / 'verification.json')
    assert sha(PEER006 / 'verification.json') == inputs['accepted006_verification_sha256'] == 'a820626c3beee309cd8382ffe71980c5f8167afafb5d20784f086a927dbdc906'
    v006 = load(PEER006 / 'verification.json')
    r006 = load(PEER006 / 'root-acceptance.json')
    assert v006['pass'] and v006['independent_mathematical_review'] and v006['all_compiled_declaration_count'] == 195
    assert r006['status'] == 'ROOT_ACCEPTED_CASSON006_REVERSE_DISK_AND_ACTUAL_LOCAL_HOMOLOGY'
    assert r006['verification_sha256'] == sha(PEER006 / 'verification.json')
    av = load(AUTHOR / 'verification.json')
    assert av['pass'] and av['all_own_compiled_declarations'] == 88
    assert av['intrinsic_zero_framing_theorem_proved'] and not av['claimed_whitehead_recognition'] and not av['claimed_casson_standardness']
    for name in FRESH:
        source = AUTHOR / (name + '.lean')
        assert sha(source) == inputs['sources'][name]['sha256'] == av['source_sha256'][source.name]
        assert not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b', clean(source.read_text())), name
    cfg = load(PEER003 / 'environment.json')
    assert Path(cfg['tool']) == TOOL
    oldpath = list(map(Path, cfg['LEAN_PATH'].split(':')))
    assert oldpath[0] == PEER003 / 'objects'
    assert all(not path.is_relative_to(ROOT / 'research') for path in oldpath[1:])
    loader = list(map(Path, load(PEER006 / 'environment.json')['LEAN_PATH'].split(':')))
    assert loader == [PEER006 / 'objects', PEER005 / 'objects-fresh2', PEER004 / 'objects', PEER003 / 'objects'] + oldpath[1:]
    assert len(set(loader)) == len(loader)
    for name in FRESH:
        assert all(not (path / (name + '.olean')).exists() for path in loader), ('Target fallback', name)
    oldloaders = [load(PEER003 / 'actual-loader.json'), load(PEER004 / 'actual-loader.json'), load(PEER005 / 'actual-loader.json'), load(PEER006 / 'actual-loader.json')]
    oldhashes = [load(PEER003 / 'hashes-before.json'), load(PEER004 / 'hashes-before.json'), load(PEER005 / 'hashes-before.json'), load(PEER006 / 'hashes-before.json')]

    def accepted_hashes(path):
        return [record[key] for record in oldhashes for key in [str(path), rel(path)] if key in record]

    prior003 = {Path(name).stem: PRIOR003 / name for name in v003['source_sha256'] if name != 'Audit003.lean'}
    prior004 = {name: ROOT / item['source'] for name, item in v004['sources'].items() if name != 'Audit004'}
    assert len(prior003) == len(prior004) == 5
    prior005 = {name: ROOT / item['source'] for name, item in v005['sources'].items() if name != 'Audit005'}
    assert len(prior005) == 3
    prior006 = {name: ROOT / item['source'] for name, item in v006['sources'].items() if name != 'Audit006'}
    assert len(prior006) == 6
    prior = {**prior003, **prior004, **prior005, **prior006}
    prior_provenance = {}
    for name, path in prior.items():
        peer, author_old, verification = (PEER003, PRIOR003, v003) if name in prior003 else ((PEER004, PRIOR004, v004) if name in prior004 else ((PEER005, PRIOR005, v005) if name in prior005 else (PEER006, PRIOR006, v006)))
        expected = verification['source_sha256'][path.name] if name in prior003 else verification['sources'][name]['sha256']
        assert sha(path) == expected
        if name in prior003:
            assert expected == r003['source_sha256'][path.name]
        accepted = peer / ('objects-fresh2' if name in prior005 else 'objects') / (name + '.olean')
        frozen = author_old / 'objects-final' / (name + '.olean')
        record = oldloaders[0 if name in prior003 else (1 if name in prior004 else (2 if name in prior005 else 3))][name]
        assert sha(accepted) == record['sha256'] and accepted.resolve() == Path(record['resolved_path'])
        assert sha(frozen) == sha(accepted), ('Frozen author/accepted peer object disagreement', name)
        prior_provenance[name] = dict(source=rel(path), source_sha256=expected, independent_object=str(accepted), sha256=sha(accepted), frozen_author_object=str(frozen), frozen_author_object_same_hash=True, accepted_verification_sha256=sha(peer / 'verification.json'), used_as_loader_prefix=True)
        tracked.update([path, accepted, frozen])
    save('PREREQUISITE_PROVENANCE.json', prior_provenance)
    audit = HERE / (AUDIT + '.lean')
    targets = '#[' + ', '.join('`' + name for name in FRESH) + ']'
    audit.write_text('''import Audit007
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := ''' + targets + '''
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  liftIO do
    for owner in env.header.moduleNames do IO.println s!"LOAD\\t{owner}\\t{← findOLean owner}"
  for (name, info) in env.constants.toList do
    if let some index := env.getModuleIdxFor? name then
      let owner := env.header.moduleNames[index.toNat]!
      if targets.contains owner then
        if info.isAxiom then throwError "Own axiom {name}"
        if info.isUnsafe || info.isPartial then throwError "Unsafe/partial declaration {name}"
        if (Lean.Compiler.getImplementedBy? env name).isSome then throwError "implemented_by {name}"
        let axioms ← collectAxioms name
        unless axioms.all allowed.contains do throwError "Disallowed axioms for {name}: {axioms}"
        count := count + 1
        liftIO <| IO.println s!"OWNED\\t{owner}\\t{name}\\t{isPrivateName name}\\t{name.isInternalDetail}\\t{axioms}"
  if count == 0 then throwError "Empty target census"
  liftIO <| IO.println s!"TOTAL\\t{count}"
#check Poincare4D.ReverseClasp.other_localization_zero
#check Poincare4D.ReverseClasp.localDiskClass_normalization
#check Poincare4D.ReverseClasp.root_margin
#check Poincare4D.ReverseClasp.localTranslationIso_hom
#check Poincare4D.ReverseClasp.small_translation_square
#check Poincare4D.ReverseClasp.localDiskClass_from_small
#check Poincare4D.ReverseClasp.radialTube_fixed_radius
#check Poincare4D.ReverseClasp.tubeCoordinates_boundary
#check Poincare4D.ReverseClasp.small_punctured_factorization
#check Poincare4D.ReverseClasp.actual_local_contribution
#check Poincare4D.ReverseClasp.frozen_zeroFraming
#print Poincare4D.ClaspSpanning.ZeroFraming
#check (Poincare4D.ReverseClasp.frozen_zeroFraming :
  ∀ (b : Bool) (c : DifferentialGeometry.Topology.integralSingularHomology 1 Circle),
    DifferentialGeometry.Topology.integralSingularHomologyMap 1
      (Poincare4D.ClaspSpanning.parallelInComplement b) c = 0)
''')
    # Checks use actual names read from the complete author sources. The gate itself
    # introduces no proof assumptions and its owned compiled declarations are checked below.
    tracked.add(audit)
    search = [ROOT / 'stable435/formal', ROOT / 'stable435/differential-geometry', ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/src/lean', ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/src/lean/lake']
    search.extend(path for path in (ROOT / 'stable435/formal/.lake/packages').iterdir() if path.is_dir() and not path.name.startswith('.'))
    resolved, order = {}, []

    def visit(name):
        if name in resolved:
            return
        if name in FRESH:
            path = AUTHOR / (name + '.lean')
        elif name == AUDIT:
            path = audit
        elif name in prior:
            path = prior[name]
        else:
            fragment = Path(*name.split('.')).with_suffix('.lean')
            path = next((prefix / fragment for prefix in search if (prefix / fragment).is_file()), None)
            assert path, ('Missing native source', name)
        resolved[name] = path.resolve()
        for dependency in imports(path):
            visit(dependency)
        order.append(name)

    visit(AUDIT)
    assert [name for name in order if name in FRESH] == FRESH
    cache = {}
    accepted_native = additional_native = 0
    for name, path in sorted(resolved.items()):
        tracked.add(path)
        if name in FRESH or name == AUDIT:
            continue
        fragment = Path(*name.split('.')).with_suffix('.olean')
        obj = next((prefix / fragment for prefix in loader if (prefix / fragment).is_file()), None)
        assert obj, ('Missing object', name)
        physical = obj.resolve()
        source_hash, object_hash = sha(path), sha(physical)
        accepted_records = [record[name] for record in oldloaders if name in record]
        if accepted_records:
            for record in accepted_records:
                assert physical == Path(record['resolved_path']) and object_hash == record['sha256'], ('Changed accepted cache', name)
            old_source_hashes = accepted_hashes(path)
            assert old_source_hashes and all(value == source_hash for value in old_source_hashes), ('Changed accepted source', name)
            if name not in prior:
                accepted_native += 1
            origin = 'Exact ROOT_ACCEPTED resume003/004/005/006 independent source/object closure, reused read-only'
        else:
            assert not physical.is_relative_to(ROOT / 'research') and not path.is_relative_to(ROOT / 'research'), ('Unaccepted research dependency', name)
            additional_native += 1
            origin = 'Additional configured native source/object, reused read-only; not previously in accepted loader closure'
        assert (name in prior) == path.is_relative_to(ROOT / 'research') == physical.is_relative_to(ROOT / 'research')
        if name in prior:
            assert physical == Path(prior_provenance[name]['independent_object'])
        family = sorted({physical, *physical.parent.glob(physical.name + '.*'), *physical.parent.glob(physical.stem + '.ir*'), *physical.parent.glob(physical.stem + '.ilean')})
        artifacts = {rel(item): sha(item) for item in family if item.is_file()}
        for filename, expected in artifacts.items():
            known = accepted_hashes(ROOT / filename)
            assert all(value == expected for value in known), ('Changed accepted companion', filename)
            tracked.add(ROOT / filename)
        cache[name] = dict(source=rel(path), source_sha256=source_hash, selected_path=str(obj), resolved_path=str(physical), sha256=object_hash, artifacts=artifacts, header_sha256=hashlib.sha256(physical.read_bytes()[:4096]).hexdigest(), provenance=origin, reused_readonly_not_rebuilt=True)
    used_prior = {name for name, record in cache.items() if record['source'].startswith('research/')}
    assert used_prior <= set(prior)
    for name, record in prior_provenance.items():
        record['loaded_in_target_closure'] = name in used_prior
    save('PREREQUISITE_PROVENANCE.json', prior_provenance)
    save('real-headers.json', {name: rel(path) for name, path in resolved.items() if name != AUDIT})
    save('real-import-edges.json', {name: imports(path) for name, path in resolved.items()})
    save('cache-reuse.json', cache)
    for directory in search:
        for filename in ['lean-toolchain', 'lakefile.toml', 'lakefile.lean', 'lake-manifest.json']:
            path = directory / filename
            if path.is_file():
                tracked.add(path)
    for filename in inputs['semantic_and_primary_inputs']:
        tracked.add(ROOT / filename)
    # Preserve the recorded native environment source as well as all selected config files.
    tracked.update([PEER003 / 'environment.json', ROOT / cfg['native_base_config']])
    version = subprocess.check_output([str(TOOL), '--version'], text=True).strip()
    assert version == VERSION
    env = os.environ.copy()
    for key in ['LEAN_SYSROOT', 'LEAN_SRC_PATH']:
        env.pop(key, None)
    env['LEAN_PATH'] = ':'.join(map(str, [OBJECTS] + loader))
    env['PATH'] = str(TOOL.parent) + os.pathsep + env.get('PATH', '')
    save('environment.json', dict(tool=str(TOOL), tool_sha256=sha(TOOL), toolchain=version, cwd=str(ROOT / 'stable435/formal'), LEAN_PATH=env['LEAN_PATH'], official_toolchain_bin_first_in_runtime_PATH=str(TOOL.parent), source_search_paths=list(map(str, search)), fresh_modules=FRESH, author_target_fallbacks=[], accepted_research_prefixes=list(map(str,loader[:4])), scope='Three complete new mathematical sources and the frozen author command-audit source freshly rebuilt; four ROOT_ACCEPTED peer prefixes and configured native source/cache families reused read-only'))
    tracked.add(HERE / 'environment.json')
    snapshot = lambda: {rel(path): sha(path) for path in sorted(tracked)}
    before = snapshot()
    save('hashes-before.json', before)
    print('PREFLIGHT PASS', len(resolved)-1, 'source headers;', len(used_prior), 'accepted research objects;', len(before), 'frozen input hashes', flush=True)
    OBJECTS.mkdir()
    assert not list(OBJECTS.iterdir())
    runs = []

    def run_stage(stage, command, exact_empty=False):
        started = time.monotonic()
        run = subprocess.run(command, cwd=ROOT / 'stable435/formal', env=env, capture_output=True, text=True)
        log = run.stdout + run.stderr
        (HERE / (stage + '.log')).write_text(log)
        record = dict(stage=stage, command=command, exit_code=run.returncode, seconds=round(time.monotonic() - started, 3), stdout_stderr_bytes=len(log.encode()), warnings=log.count('warning:'))
        runs.append(record)
        save('runs.json', runs)
        print(stage, run.returncode, len(log.encode()), flush=True)
        assert run.returncode == 0 and 'warning:' not in log and 'error:' not in log, log
        if exact_empty:
            assert log == '', log
        return record

    def compile_module(name, path, root):
        output = OBJECTS / (name + '.olean')
        assert not output.exists()
        command = [str(TOOL), '-DautoImplicit=false', '-DmaxHeartbeats=8000000', '--root=' + str(root), str(path), '-o', str(output)]
        record = run_stage(name, command, name in FRESH)
        assert output.is_file()
        record.update(output_initially_absent=True, output_sha256=sha(output))
        save('runs.json', runs)

    for name in FRESH:
        compile_module(name, resolved[name], AUTHOR)
    fresh_hashes = {name: sha(OBJECTS / (name + '.olean')) for name in FRESH}
    compile_module(AUDIT, audit, HERE)
    actual, rows, total = {}, [], None
    for line in (HERE / (AUDIT + '.log')).read_text().splitlines():
        if line.startswith('LOAD\t'):
            _, name, filename = line.split('\t')
            assert name not in actual
            actual[name] = filename
        elif line.startswith('OWNED\t'):
            _, module, name, private, internal, axes = line.split('\t')
            axioms = [item.strip() for item in axes.removeprefix('#[').removesuffix(']').split(',') if item.strip()]
            assert set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}
            rows.append(dict(module=module, name=name, private=private == 'true', internal=internal == 'true', axioms=axioms))
        elif line.startswith('TOTAL\t'):
            total = int(line.split('\t')[1])
    save('compiled-declarations.json', sorted(rows, key=lambda row: (row['module'], row['name'])))
    assert total == len(rows) == len({row['name'] for row in rows}) == 88
    counts = {name: sum(row['module'] == name for row in rows) for name in FRESH}
    assert counts == {name: av['module_counts'][name]['all_compiled'] for name in FRESH}
    assert set(actual) == set(resolved) - {AUDIT}, ('Actual loader/header mismatch', set(actual) ^ (set(resolved) - {AUDIT}))
    for name, filename in actual.items():
        if name in FRESH:
            assert Path(filename) == OBJECTS / (name + '.olean') and not Path(filename).is_symlink()
            assert sha(filename) == fresh_hashes[name]
        else:
            assert Path(filename).resolve() == Path(cache[name]['resolved_path']) and sha(filename) == cache[name]['sha256']
    save('actual-loader.json', {name: dict(selected_path=filename, resolved_path=str(Path(filename).resolve()), sha256=sha(filename)) for name, filename in actual.items()})
    # Run the author's own frozen auditor with only the independent targets. It is
    # cross-check evidence, not the basis of the independent safety decision above.
    run_stage('AuthorAudit007Fresh', [str(TOOL), '--root=' + str(AUTHOR), '--run', str(AUTHOR / 'Audit007.lean')])
    author_rows, author_loader = {}, {}
    for line in (HERE / 'AuthorAudit007Fresh.log').read_text().splitlines():
        if line.startswith('LOAD\t'):
            _, name, filename = line.split('\t')
            assert name not in author_loader
            author_loader[name] = filename
        elif line.startswith('DECL\t'):
            _, module, name, internal, private, own_ax, unsafe, partial, implemented, axes = line.split('\t')
            assert own_ax == unsafe == partial == implemented == 'false'
            ax = [item.strip() for item in axes.removeprefix('[').removesuffix(']').split(',') if item.strip()]
            assert name not in author_rows
            author_rows[name] = dict(module=module, name=name, private=private == 'true', internal=internal == 'true', axioms=sorted(ax))
    assert author_loader == actual
    assert sorted(author_rows.values(), key=lambda row: row['name']) == sorted([dict(row, axioms=sorted(row['axioms'])) for row in rows], key=lambda row: row['name'])
    save('author-census-comparison.json', dict(independent_count=len(rows), author_count=len(author_rows), exact_decl_flags_and_axioms_match=True, exact_loader_match=True))
    helper_test = HERE / 'AuditHelperOwnership.lean'
    helper_test.write_text('''import ''' + AUDIT + '''
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let target := `''' + AUDIT + '''
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if let some index := env.getModuleIdxFor? name then
      if env.header.moduleNames[index.toNat]! == target then
        count := count + 1
        if info.isAxiom || info.isUnsafe || info.isPartial then throwError "Bad helper {name}"
        if (Lean.Compiler.getImplementedBy? env name).isSome then throwError "implemented_by {name}"
        let axioms ← collectAxioms name
        unless axioms.all (#[`propext, `Classical.choice, `Quot.sound].contains ·) do
          throwError "Bad helper axioms {name}: {axioms}"
        liftIO <| IO.println s!"HELPER\\t{name}\\t{axioms}"
  unless count == 0 do throwError "Unexpected helper declarations"
  liftIO <| IO.println s!"HELPER_TOTAL\\t{count}"
''')
    run_stage('AuditHelperOwnership', [str(TOOL), '--root=' + str(HERE), str(helper_test)])
    assert (HERE / 'AuditHelperOwnership.log').read_text() == 'HELPER_TOTAL\t0\n'
    after = snapshot()
    save('hashes-after.json', after)
    assert before == after
    for label in ['author', 'previous']:
        fixed = load(HERE / (label + '-before.json'))
        final = {filename: sha(ROOT / filename) for filename in fixed}
        save(label + '-after.json', final)
        assert fixed == final
    frozen_rows = load(AUTHOR / 'evidence/final/compiled-declarations.json')
    frozen_simple = [dict(module=row['module'], name=row['name'], private=row['private'], internal=row['internal'], axioms=sorted(row['axioms'])) for row in frozen_rows]
    assert sorted(frozen_simple, key=lambda row:row['name']) == sorted([dict(row,axioms=sorted(row['axioms'])) for row in rows],key=lambda row:row['name'])
    assert all(not row[key] for row in frozen_rows for key in ['own_axiom','unsafe','partial','implemented_by'])
    save('author-frozen-census-comparison.json', dict(independent_count=len(rows),frozen_author_count=len(frozen_rows),exact_names_flags_axioms_match=True))
    extra = {name:record for name,record in cache.items() if record['provenance'].startswith('Additional')}
    save('additional-native-closure.json', extra)
    print('ADDITIONAL NATIVE', len(extra), *sorted(extra), sep='\n', flush=True)
    result = dict(status='INDEPENDENT_FRESH_GATE_PASS_PENDING_REPORT', independent_mathematical_review=True, independent_verification=True, author_verification=False, reviewer_authored_targets=[], model='gpt-6.1-sol', model_reasoning_effort='max', sources=inputs['sources'], fresh_modules=FRESH, fresh_mathematical_source_count=3, fresh_command_audit_source_count=1, all_compiled_declaration_count=len(rows), mathematical_declaration_count=sum(counts[n] for n in FRESH[:-1]), compiled_counts=counts, internal_or_private_count=sum(row['private'] or row['internal'] for row in rows), public_count=sum(not(row['private'] or row['internal']) for row in rows), axioms=sorted({axiom for row in rows for axiom in row['axioms']}), all_owned_private_generated_public_checked=True, own_axioms_rejected=True, unsafe_partial_implemented_by_rejected=True, reviewer_compiled_helper_declarations=0, whole_sources_zero_diagnostics=True, actual_header_count=len(actual), author_expected_header_count=6974, header_count_matches_author_expectation=len(actual)==6974, reused_old_object_count=len(cache), accepted_research_prerequisite_reuse_count=len(used_prior), accepted_research_available_count=len(prior), accepted_native_object_reuse_count=accepted_native, additional_native_object_reuse_count=additional_native, additional_native_closure='additional-native-closure.json', all_author_target_fallback_excluded=True, actual_loader_matches_recursive_source_headers=True, author_fresh_auditor_matches_independent=True, author_frozen_census_matches_independent=True, tracked_hash_count=len(before), hashes_unchanged=True, previous_files_unchanged=True, author_fixed_artifacts_unchanged=True, mutable_author_event_stream_excluded=True, source_bugs=[], scope='The ORIGINAL unchanged ClaspSpanning.ZeroFraming b for both signs: actual equal-pair localization eliminates other three summands; actual kth summand normalization and translation/excision shrinking; original reflected radial tube and relative exactness remove radius and extending longitude; actual local H2 action and arbitrary-circle phase normalization give actual local contribution; real finite sum cancels in the ORIGINAL sphereCurve complement. No Whitehead/Casson or ambient relative recognition is asserted.', local_excision_summand_comparison_proved=True, punctured_tube_boundary_comparison_proved=True, intrinsic_zero_framing_proved=True, linking_symmetry_proved=False, geometric_linking_invariant_identified=False, whitehead_recognition_proved=False, casson_standardness_proved=False, original_poincare_complete=False, toolchain=version, runs=runs, final_fresh_prefix=str(OBJECTS), fresh_object_sha256=fresh_hashes, fresh_objects_equal_author_final=all(fresh_hashes[name]==av['object_sha256'][name] for name in FRESH), gate_framework_source=inputs['gate_framework'], gate_framework_sha256=inputs['gate_framework_sha256'], mechanical_prior_gate=inputs['mechanical_prior_gate'], mechanical_prior_gate_sha256=inputs['mechanical_prior_gate_sha256'], recorded_utc=datetime.now(timezone.utc).isoformat())
    result['pass'] = True
    save('verification.json', result)
    print('INDEPENDENT CLASP007 PASS', len(rows), 'owned declarations;', len(actual), 'actual modules;', len(before), 'fixed input hashes', flush=True)


if __name__ == '__main__':
    main()
