"""Independent fresh whole-source audit; refuses to run without final pinned inputs."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import os
import re
import subprocess
import time

HERE = Path(__file__).resolve().parent
WORK = HERE.parent
ROOT = WORK.parents[2]
MODULE = 'OriginalHandleDeformation'
AUDIT = 'IndependentOwnershipAudit'
OBJECTS = HERE / 'objects'
TOOL = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
VERSION = 'Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def load(path):
    return json.loads(Path(path).read_text())


def save(name, value):
    (HERE / name).write_text(json.dumps(value, indent=2, ensure_ascii=False) + '\n')


def rel(path):
    return str(Path(path).relative_to(ROOT))


def without_comments(text):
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
    for line in without_comments(path.read_text()).splitlines():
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
    assert not OBJECTS.exists(), 'Independent objects must initially be absent'
    inputs = load(HERE / 'FINAL_INPUTS.json')
    assert inputs['status'] == 'FROZEN_FINAL_INPUTS_FOR_INDEPENDENT_GATE'
    source = ROOT / inputs['source']['source']
    expected = inputs['source']['sha256']
    assert source == WORK / (MODULE + '.lean') and sha(source) == expected
    assert not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|implemented_by)\b', without_comments(source.read_text()))
    assert inputs['independent_geometry_accepted']
    tracked = {source, TOOL, Path(__file__).resolve(), HERE / 'FINAL_INPUTS.json'}
    for filename, expected_hash in inputs['frozen_author_evidence'].items():
        path = ROOT / filename
        assert sha(path) == expected_hash, ('Changed final author evidence', filename)
        tracked.add(path)
    headers = {}
    accepted_objects = {}
    peer_origin = {}
    peer_metadata = []
    configurations = []
    for record in inputs['accepted_peers']:
        peer = ROOT / record['directory']
        verification = peer / 'verification.json'
        assert sha(verification) == record['verification_sha256']
        result = load(verification)
        assert result['pass'] and result['independent_mathematical_review']
        freeze_path = peer / record['freeze_file']
        assert sha(freeze_path) == record['freeze_sha256']
        freeze = load(freeze_path)
        assert freeze['pass'] and freeze['verification_sha256'] == sha(verification)
        artifacts = freeze.get('artifacts', freeze.get('files'))
        assert artifacts
        for filename, item in artifacts.items():
            path = peer / filename
            expected_hash = item['sha256'] if isinstance(item, dict) else item
            assert sha(path) == expected_hash, ('Changed peer frozen artifact', path)
            tracked.add(path)
        receipt_path = ROOT / record['root_receipt']
        assert sha(receipt_path) == record['root_receipt_sha256']
        receipt = load(receipt_path)
        assert record['root_receipt_status'] in ['ROOT_ACCEPTED', 'ROOT_ACCEPTED_BOUNDED_SCOPE']
        assert receipt.get('status') == record['root_receipt_status']
        assert receipt[record['receipt_peer_hash_field']] == sha(verification)
        tracked.update([verification, freeze_path, receipt_path])
        oldheaders = load(peer / 'real-headers.json')
        oldobjects = load(peer / 'actual-loader.json')
        oldhashes = load(peer / 'hashes-before.json')
        assert set(oldheaders) <= set(oldobjects), ('Incomplete accepted loader', peer)
        for name, filename in oldheaders.items():
            path = (ROOT / filename).resolve()
            assert oldhashes[rel(path)] == sha(path), ('Changed accepted source', name, peer)
            previous = headers.get(name)
            assert previous is None or previous == path, ('Conflicting source selections', name)
            headers[name] = path
            obj = oldobjects[name]
            physical = Path(obj['resolved_path'])
            assert sha(physical) == obj['sha256'], ('Changed accepted object', name, peer)
            previous_obj = accepted_objects.get(name)
            if previous_obj:
                assert previous_obj['resolved_path'] == obj['resolved_path'] and previous_obj['sha256'] == obj['sha256'], ('Conflicting accepted objects', name)
            else:
                accepted_objects[name] = obj
                peer_origin[name] = rel(peer)
        cfg = load(peer / 'environment.json')
        assert Path(cfg['tool']) == TOOL
        configurations.append(cfg)
        peer_metadata.append(record)
    assert len(configurations) == 2
    native_sets = [[Path(p) for p in cfg['LEAN_PATH'].split(':') if not Path(p).is_relative_to(ROOT / 'research')] for cfg in configurations]
    assert native_sets[0] == native_sets[1]
    native = native_sets[0]
    research_prefixes = []
    for cfg in configurations:
        for filename in cfg['LEAN_PATH'].split(':'):
            path = Path(filename)
            if path.is_relative_to(ROOT / 'research') and path not in research_prefixes:
                assert path.name == 'objects' and (path.parent / 'verification.json').is_file(), ('Unaccepted loader directory', path)
                assert load(path.parent / 'verification.json')['pass']
                research_prefixes.append(path)
    loader = research_prefixes + native
    assert all(not (p / (MODULE + '.olean')).exists() for p in loader), 'Target fallback must be excluded'
    assert all('development' not in str(p) and 'evidence/objects' not in str(p) and 'resume-' not in str(p) for p in research_prefixes)
    audit = HERE / (AUDIT + '.lean')
    audit.write_text('''import OriginalHandleDeformation
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let permitted : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  liftIO do
    for owner in env.header.moduleNames do
      IO.println s!"LOAD\\t{owner}\\t{← findOLean owner}"
  for (name, info) in env.constants.toList do
    if let some index := env.getModuleIdxFor? name then
      let owner := env.header.moduleNames[index.toNat]!
      if owner == `OriginalHandleDeformation then
        if info.isAxiom then throwError "Own axiom {name}"
        if info.isUnsafe || info.isPartial then throwError "Unsafe/partial {name}"
        if (Lean.Compiler.getImplementedBy? env name).isSome then throwError "implemented_by {name}"
        let axioms ← collectAxioms name
        unless axioms.all permitted.contains do throwError "Disallowed axioms for {name}: {axioms}"
        count := count + 1
        liftIO <| IO.println s!"OWNED\\t{owner}\\t{name}\\t{isPrivateName name}\\t{name.isInternalDetail}\\t{axioms}"
  if count == 0 then throwError "Empty target census"
  liftIO <| IO.println s!"TOTAL\\t{count}"
#check EdwardsKirbyRelativeHandle.exists_original_handle_deformation
#check EdwardsKirbyRelativeHandle.originalHandleDeformation
#check EdwardsKirbyRelativeHandle.originalHandleDeformation_zero
#check EdwardsKirbyRelativeHandle.originalHandleDeformation_sourceBoundary
#check EdwardsKirbyRelativeHandle.originalHandleDeformation_one_central
#check EdwardsKirbyRelativeHandle.originalHandleDeformation_inclusion
''')
    tracked.add(audit)
    search = []
    for cfg in configurations:
        for filename in cfg.get('source_search_paths', []):
            path = Path(filename)
            if path not in search and not path.is_relative_to(ROOT / 'research'):
                search.append(path)
    resolved = {}

    def visit(name):
        if name in resolved:
            return
        if name == MODULE:
            path = source
        elif name == AUDIT:
            path = audit
        elif name in headers:
            path = headers[name]
        else:
            fragment = Path(*name.split('.')).with_suffix('.lean')
            path = next((p / fragment for p in search if (p / fragment).is_file()), None)
            assert path and not path.is_relative_to(ROOT / 'research'), ('Unaccepted or absent source', name)
        resolved[name] = path.resolve()
        for dependency in imports(path):
            visit(dependency)

    visit(AUDIT)
    cache = {}
    reused_research = {}
    additional_native = 0
    for name, path in sorted(resolved.items()):
        tracked.add(path)
        if name in [MODULE, AUDIT]:
            continue
        fragment = Path(*name.split('.')).with_suffix('.olean')
        obj = next((p / fragment for p in loader if (p / fragment).is_file()), None)
        assert obj, ('Missing object', name)
        physical = obj.resolve()
        accepted = accepted_objects.get(name)
        if accepted:
            assert physical == Path(accepted['resolved_path']) and sha(physical) == accepted['sha256'], ('Accepted cache mismatch', name)
            origin = peer_origin[name]
        else:
            assert not physical.is_relative_to(ROOT / 'research') and not path.is_relative_to(ROOT / 'research'), ('Unaccepted research object/source', name)
            additional_native += 1
            origin = 'Additional configured native audit dependency, reused read-only'
        is_research = physical.is_relative_to(ROOT / 'research')
        assert is_research == path.is_relative_to(ROOT / 'research'), ('Source/object provenance disagreement', name)
        family = sorted({physical, *physical.parent.glob(physical.name + '.*'), *physical.parent.glob(physical.stem + '.ir*'), *physical.parent.glob(physical.stem + '.ilean')})
        family_hashes = {rel(p): sha(p) for p in family if p.is_file()}
        tracked.update(ROOT / filename for filename in family_hashes)
        item = dict(source=rel(path), source_sha256=sha(path), selected_path=str(obj), resolved_path=str(physical), sha256=sha(physical), artifacts=family_hashes, accepted_peer=origin, reused_readonly_not_rebuilt=True)
        cache[name] = item
        if is_research:
            reused_research[name] = item
    save('real-headers.json', {name: rel(path) for name, path in resolved.items() if name != AUDIT})
    save('cache-reuse.json', cache)
    save('accepted-research-provenance.json', reused_research)
    for directory in [ROOT / 'stable435/formal', ROOT / 'stable435/differential-geometry'] + [p for p in (ROOT / 'stable435/formal/.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')]:
        for filename in ['lean-toolchain', 'lakefile.toml', 'lakefile.lean', 'lake-manifest.json']:
            path = directory / filename
            if path.is_file():
                tracked.add(path)
    for filename in inputs['primary_source_inputs']:
        tracked.add(ROOT / filename)
    version = subprocess.check_output([str(TOOL), '--version'], text=True).strip()
    assert version == VERSION
    env = os.environ.copy()
    for key in ['LEAN_SYSROOT', 'LEAN_SRC_PATH']:
        env.pop(key, None)
    env['LEAN_PATH'] = ':'.join(map(str, [OBJECTS] + loader))
    save('environment.json', dict(tool=str(TOOL), tool_sha256=sha(TOOL), toolchain=version, cwd=str(ROOT / 'stable435/formal'), LEAN_PATH=env['LEAN_PATH'], source_search_paths=list(map(str, search)), fresh_modules=[MODULE], author_target_fallbacks=[], scope='Only whole target rebuilt; independently accepted geometry/slab and prior native/research caches reused read-only'))
    tracked.add(HERE / 'environment.json')
    snapshot = lambda: {rel(path): sha(path) for path in sorted(tracked)}
    before = snapshot()
    save('hashes-before.json', before)
    OBJECTS.mkdir()
    runs = []

    def compile_module(name, path, root):
        out = OBJECTS / (name + '.olean')
        assert not out.exists()
        command = [str(TOOL), '-DautoImplicit=false', '-DmaxHeartbeats=8000000', '--root=' + str(root), str(path), '-o', str(out)]
        start = time.monotonic()
        run = subprocess.run(command, cwd=ROOT / 'stable435/formal', env=env, capture_output=True, text=True)
        log = run.stdout + run.stderr
        (HERE / (name + '.log')).write_text(log)
        runs.append(dict(stage=name, command=command, exit_code=run.returncode, seconds=round(time.monotonic() - start, 3), diagnostic_bytes=len(log.encode()), warnings=log.count('warning:'), output_initially_absent=True, output_sha256=sha(out) if out.is_file() else None))
        save('runs.json', runs)
        print(name, run.returncode, len(log.encode()), flush=True)
        assert run.returncode == 0 and 'warning:' not in log and 'error:' not in log, log
        if name == MODULE:
            assert log == '', log

    compile_module(MODULE, source, WORK)
    target_object_sha = sha(OBJECTS / (MODULE + '.olean'))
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
            _, owner, name, private, internal, axes = line.split('\t')
            axioms = [a.strip() for a in axes.removeprefix('#[').removesuffix(']').split(',') if a.strip()]
            assert set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}
            rows.append(dict(module=owner, name=name, private=private == 'true', internal=internal == 'true', axioms=axioms))
        elif line.startswith('TOTAL\t'):
            total = int(line.split('\t')[1])
    assert total == len(rows) == len({row['name'] for row in rows}) > 0
    if inputs.get('author_constant_count') is not None:
        assert len(rows) == inputs['author_constant_count'], ('Author/independent constant count mismatch', len(rows))
    assert set(actual) == set(resolved) - {AUDIT}, ('Actual loader/header mismatch', set(actual) ^ (set(resolved) - {AUDIT}))
    for name, filename in actual.items():
        if name == MODULE:
            assert Path(filename) == OBJECTS / (MODULE + '.olean') and not Path(filename).is_symlink()
            assert sha(filename) == target_object_sha
        else:
            assert Path(filename).resolve() == Path(cache[name]['resolved_path']) and sha(filename) == cache[name]['sha256'], ('Actual loaded cache mismatch', name)
    save('actual-loader.json', {name: dict(selected_path=filename, resolved_path=str(Path(filename).resolve()), sha256=sha(filename)) for name, filename in actual.items()})
    save('compiled-declarations.json', sorted(rows, key=lambda row: row['name']))
    after = snapshot()
    save('hashes-after.json', after)
    assert before == after
    result = dict(independent_mathematical_review=True, author_verification=False, independent_verification=True, source=rel(source), source_sha256=expected, sources={MODULE: inputs['source']}, fresh_source_count=1, fresh_research_prerequisite_count=0, accepted_research_prerequisite_reuse_count=len(reused_research), accepted_peer_metadata=peer_metadata, fresh_modules=[MODULE], all_compiled_declaration_count=len(rows), compiled_counts={MODULE: len(rows)}, private_count=sum(row['private'] for row in rows), internal_count=sum(row['internal'] for row in rows), public_count=sum(not (row['private'] or row['internal']) for row in rows), axioms=sorted({axiom for row in rows for axiom in row['axioms']}), all_compiled_private_generated_public_checked=True, own_axioms_rejected=True, unsafe_partial_implemented_by_rejected=True, whole_source_diagnostics=0, whole_sources_zero_diagnostics=True, all_author_target_fallback_excluded=True, actual_loader_all_fresh_modules_verified=True, actual_header_count=len(actual), reused_old_object_count=len(cache), additional_configured_native_object_count=additional_native, tracked_hash_count=len(before), hashes_unchanged=True, toolchain=version, runs=runs, semantic_defects=[], reviewer_authored_targets=[], scope='Independent complete-source review of actual original Emb1 index-one four-dimensional handle deformation: same compact source, inverse ambient composition, physical proper-boundary iff, full sourceBoundary preserved, time0 original e, time1 identity on the entire side times unit spatial cube, inclusion fixed all times, and arbitrary open-Q full-time control from compact time. Only this target freshly rebuilt; exact independently accepted geometry/slab and old native/research closures reused read-only with source/cache/evidence provenance. No global E-K, other handle indices, immersion theorem, S2, or Poincare completion claim.', spatially_relative_index1_standard_handle_proved=True, global_EK_5_1_proved=False, global_S2_proved=False, original_poincare_formalization_complete=False, recorded_utc=datetime.now(timezone.utc).isoformat())
    result['pass'] = True
    save('verification.json', result)
    print('INDEPENDENT ORIGINAL HANDLE PASS', len(rows), 'constants;', len(actual), 'actual modules;', len(before), 'unchanged hashes', flush=True)


if __name__ == '__main__':
    main()
