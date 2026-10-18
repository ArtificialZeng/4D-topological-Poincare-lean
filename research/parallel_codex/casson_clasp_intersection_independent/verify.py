"""Independent frozen resume-004 fresh6, full ownership/safety and loader audit."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import os
import re
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
AUTHOR = ROOT / 'research/terminal_codex_wave_20261018/casson_whitehead_geometry/resume-004'
PRIOR_SOURCE = AUTHOR.parent / 'resume-003'
PEER = ROOT / 'research/terminal_codex_wave_20261018/periodic_lift/resume-005'
TOOL = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
OBJECTS = HERE / 'objects'
FRESH = ['ClaspSpanningDisk', 'ClaspFourIntersections', 'ClaspIntersectionSigns', 'ClaspAmbientOrientation', 'ClaspZeroFraming', 'Audit004']
AUDIT = 'IndependentOwnershipAudit'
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
    assert inputs['status'] == 'FROZEN_FINAL_TARGETS_AND_ACCEPTED_PRIOR'
    tracked = {Path(__file__).resolve(), HERE / 'SOURCE_FREEZE.json', TOOL}
    for filename, expected in inputs['author_frozen_artifacts'].items():
        path = ROOT / filename
        assert sha(path) == expected, ('Changed author frozen artifact', filename)
        tracked.add(path)
    for filename, expected in inputs['accepted_peer_artifacts'].items():
        path = ROOT / filename
        assert sha(path) == expected, ('Changed prior accepted evidence', filename)
        tracked.add(path)
    assert sha(PEER / 'verification.json') == '1b14dfd9d5d6a7a149c17eed6c18b22c2ed0b94a1fb5048fecbf301246907f92'
    oldv = load(PEER / 'verification.json')
    assert oldv['pass'] and oldv['independent_mathematical_review'] and oldv['all_target_compiled_declarations'] == 196
    receipt = load(PRIOR_SOURCE / 'root-acceptance.json')
    assert receipt['status'] == 'ROOT_ACCEPTED_BOUNDED_SCOPE' and receipt['review_sha256'] == sha(PEER / 'verification.json')
    av = load(AUTHOR / 'verification.json')
    assert av['pass'] and av['all_own_compiled_declarations'] == 164
    assert not av['intrinsic_zero_framing_theorem_proved'] and not av['claimed_zero_linking'] and not av['claimed_whitehead_recognition']
    for name in FRESH:
        source = AUTHOR / (name + '.lean')
        assert sha(source) == inputs['sources'][name]['sha256'] == av['source_sha256'][source.name]
        assert not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|implemented_by)\b', clean(source.read_text())), name
    cfg = load(PEER / 'environment.json')
    assert Path(cfg['tool']) == TOOL
    oldpath = list(map(Path, cfg['LEAN_PATH'].split(':')))
    assert oldpath[0] == PEER / 'objects' and all(not path.is_relative_to(ROOT / 'research') for path in oldpath[1:])
    loader = oldpath
    for name in FRESH:
        assert all(not (path / (name + '.olean')).exists() for path in loader), ('Target fallback', name)
    oldloader = load(PEER / 'actual-loader.json')
    oldhashes = load(PEER / 'hashes-before.json')
    prior = {Path(name).stem: PRIOR_SOURCE / name for name in oldv['source_sha256'] if name != 'Audit003.lean'}
    assert len(prior) == 5
    prior_provenance = {}
    for name, path in prior.items():
        expected = oldv['source_sha256'][path.name]
        assert sha(path) == expected == receipt['source_sha256'][path.name]
        accepted = PEER / 'objects' / (name + '.olean')
        author_old = PRIOR_SOURCE / 'objects-final' / (name + '.olean')
        assert sha(accepted) == oldv['fresh_object_sha256'][name] == oldloader[name]['sha256']
        assert sha(author_old) == sha(accepted), ('Frozen author/peer prior object disagreement', name)
        prior_provenance[name] = dict(source=rel(path), source_sha256=expected, independent_object=str(accepted), sha256=sha(accepted), frozen_author_object=str(author_old), frozen_author_object_same_hash=True, accepted_verification_sha256=sha(PEER / 'verification.json'))
        tracked.update([path, accepted, author_old])
    save('PREREQUISITE_PROVENANCE.json', prior_provenance)
    audit = HERE / (AUDIT + '.lean')
    targets = '#[' + ', '.join('`' + name for name in FRESH) + ']'
    audit.write_text('''import Audit004
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := ''' + targets + '''
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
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
#check Poincare4D.ClaspSpanning.intersection_iff
#check Poincare4D.ClaspSpanning.intersectionEquiv
#check Poincare4D.ClaspSpanning.spanningDisk_not_injective
#check Poincare4D.ClaspSpanning.actual_intersection_sign_sum_zero
#check Poincare4D.ClaspSpanning.outwardFrame_det
#check Poincare4D.ClaspSpanning.intersection_frames_agree
#print Poincare4D.ClaspSpanning.ZeroFraming
''')
    tracked.add(audit)
    search = [ROOT / 'stable435/formal', ROOT / 'stable435/differential-geometry', ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/src/lean', ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/src/lean/lake']
    search.extend(path for path in (ROOT / 'stable435/formal/.lake/packages').iterdir() if path.is_dir() and not path.name.startswith('.'))
    resolved = {}
    order = []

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
    accepted_native = 0
    additional_native = 0
    for name, path in sorted(resolved.items()):
        tracked.add(path)
        if name in FRESH or name == AUDIT:
            continue
        fragment = Path(*name.split('.')).with_suffix('.olean')
        obj = next((prefix / fragment for prefix in loader if (prefix / fragment).is_file()), None)
        assert obj, ('Missing object', name)
        physical = obj.resolve()
        source_hash = sha(path)
        if name in oldloader:
            record = oldloader[name]
            assert physical == Path(record['resolved_path']) and sha(physical) == record['sha256'], ('Changed accepted cache', name)
            assert oldhashes[str(path)] == source_hash, ('Changed accepted source', name)
            if name not in prior:
                accepted_native += 1
            origin = 'Exact accepted resume003 independent source/object closure, reused read-only'
        else:
            assert not physical.is_relative_to(ROOT / 'research') and not path.is_relative_to(ROOT / 'research'), ('Unaccepted research dependency', name)
            additional_native += 1
            origin = 'Additional configured native source/object, reused read-only'
        assert (name in prior) == path.is_relative_to(ROOT / 'research') == physical.is_relative_to(ROOT / 'research')
        family = sorted({physical, *physical.parent.glob(physical.name + '.*'), *physical.parent.glob(physical.stem + '.ir*'), *physical.parent.glob(physical.stem + '.ilean')})
        artifacts = {rel(item): sha(item) for item in family if item.is_file()}
        for filename, expected in artifacts.items():
            if str(ROOT / filename) in oldhashes:
                assert oldhashes[str(ROOT / filename)] == expected
            tracked.add(ROOT / filename)
        cache[name] = dict(source=rel(path), source_sha256=source_hash, selected_path=str(obj), resolved_path=str(physical), sha256=sha(physical), artifacts=artifacts, provenance=origin, reused_readonly_not_rebuilt=True)
    assert set(prior) == {name for name, record in cache.items() if record['source'].startswith('research/')}
    save('real-headers.json', {name: rel(path) for name, path in resolved.items() if name != AUDIT})
    save('cache-reuse.json', cache)
    for directory in search:
        for filename in ['lean-toolchain', 'lakefile.toml', 'lakefile.lean', 'lake-manifest.json']:
            path = directory / filename
            if path.is_file():
                tracked.add(path)
    for filename in inputs['semantic_and_primary_inputs']:
        tracked.add(ROOT / filename)
    version = subprocess.check_output([str(TOOL), '--version'], text=True).strip()
    assert version == VERSION
    env = os.environ.copy()
    for key in ['LEAN_SYSROOT', 'LEAN_SRC_PATH']:
        env.pop(key, None)
    env['LEAN_PATH'] = ':'.join(map(str, [OBJECTS] + loader))
    save('environment.json', dict(tool=str(TOOL), tool_sha256=sha(TOOL), toolchain=version, cwd=str(ROOT / 'stable435/formal'), LEAN_PATH=env['LEAN_PATH'], source_search_paths=list(map(str, search)), fresh_modules=FRESH, author_target_fallbacks=[], scope='Five complete new mathematical sources and the frozen author command-audit source freshly rebuilt; accepted resume003 peer objects and native source/cache families reused read-only'))
    tracked.add(HERE / 'environment.json')
    snapshot = lambda: {rel(path): sha(path) for path in sorted(tracked)}
    before = snapshot()
    save('hashes-before.json', before)
    OBJECTS.mkdir()
    runs = []

    def compile_module(name, path, root):
        output = OBJECTS / (name + '.olean')
        assert not output.exists()
        command = [str(TOOL), '-DautoImplicit=false', '-DmaxHeartbeats=8000000', '--root=' + str(root), str(path), '-o', str(output)]
        started = time.monotonic()
        run = subprocess.run(command, cwd=ROOT / 'stable435/formal', env=env, capture_output=True, text=True)
        log = run.stdout + run.stderr
        (HERE / (name + '.log')).write_text(log)
        runs.append(dict(stage=name, command=command, exit_code=run.returncode, seconds=round(time.monotonic() - started, 3), stdout_stderr_bytes=len(log.encode()), warnings=log.count('warning:'), output_initially_absent=True, output_sha256=sha(output) if output.is_file() else None))
        save('runs.json', runs)
        print(name, run.returncode, len(log.encode()), flush=True)
        assert run.returncode == 0 and 'warning:' not in log and 'error:' not in log, log
        if name in FRESH:
            assert log == '', log

    for name in FRESH:
        compile_module(name, resolved[name], AUTHOR)
    fresh_hashes = {name: sha(OBJECTS / (name + '.olean')) for name in FRESH}
    compile_module(AUDIT, audit, HERE)
    actual = {}
    rows = []
    total = None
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
    assert total == len(rows) == len({row['name'] for row in rows}) == 164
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
    save('compiled-declarations.json', sorted(rows, key=lambda row: (row['module'], row['name'])))
    after = snapshot()
    save('hashes-after.json', after)
    assert before == after
    result = dict(independent_mathematical_review=True, independent_verification=True, author_verification=False, reviewer_authored_targets=[], sources=inputs['sources'], fresh_modules=FRESH, fresh_mathematical_source_count=5, fresh_command_audit_source_count=1, all_compiled_declaration_count=len(rows), compiled_counts=counts, internal_or_private_count=sum(row['private'] or row['internal'] for row in rows), public_count=sum(not (row['private'] or row['internal']) for row in rows), axioms=sorted({axiom for row in rows for axiom in row['axioms']}), all_owned_private_generated_public_checked=True, own_axioms_rejected=True, unsafe_partial_implemented_by_rejected=True, whole_sources_zero_diagnostics=True, actual_header_count=len(actual), reused_old_object_count=len(cache), accepted_research_prerequisite_reuse_count=len(prior), accepted_native_object_reuse_count=accepted_native, additional_native_object_reuse_count=additional_native, all_author_target_fallback_excluded=True, actual_loader_matches_recursive_source_headers=True, tracked_hash_count=len(before), hashes_unchanged=True, source_bugs=[], handoff_scope_findings=['The bound Re(w)>=3/8 applies to the core; the entire candidate tube instead has the proved bound >=1/3, still above the proposed separator 1/4'], scope='Actual original-S3 disk MAP (proved noninjective), the same frozen reflected corrected parallel, exhaustive four intersection parameter pairs and interiors, actual lift derivative determinants with cancelling signs, original outward-first real-coordinate frame determinant +1 and frame agreement. Singular-homology ZeroFraming is a definition only; no signed-count-to-H1 theorem or Whitehead/ambient recognition proved.', intrinsic_zero_framing_proved=False, geometric_linking_invariant_identified=False, whitehead_recognition_proved=False, split_pair_claim_formalized=False, casson_standardness_proved=False, original_poincare_complete=False, toolchain=version, runs=runs, recorded_utc=datetime.now(timezone.utc).isoformat())
    result['pass'] = True
    save('verification.json', result)
    print('INDEPENDENT CLASP004 PASS', len(rows), 'owned declarations;', len(actual), 'actual modules;', len(before), 'fixed input hashes', flush=True)


if __name__ == '__main__':
    main()
