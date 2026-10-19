"""Author empty-prefix fresh1/all-owned with recorded canonical cache pairs.
Historical receipt integrity is explicitly NOT_RECONFIRMED.
Only the current target is rebuilt; this file performs no Git operation.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import os
import re
import subprocess
import time

W = Path(__file__).resolve().parent
ROOT = W.parents[2]
read = lambda path: json.loads(Path(path).read_text())
sha = lambda path: hashlib.sha256(Path(path).read_bytes()).hexdigest()
local = read(ROOT / 'coord/LOCAL_ENVIRONMENT.json')
LEGACY = Path(local['legacy_root'])
PEER = LEGACY / 'research/terminal_codex_wave_20261018/proper_flow_review/resume-007'
MOD = 'UniformParameterTimeFactorization'
SOURCE = W / (MOD + '.lean')
EV = W / 'evidence'
OBJ = EV / 'objects'
assert not EV.exists(), 'A fresh evidence prefix is required'
sf = read(W / 'SOURCE_FREEZE.json')
assert sha(SOURCE) == sf['sources'][MOD]['sha256']
receipt = read(PEER / 'root-acceptance.json')
assert receipt['status'] == 'ROOT_ACCEPTED'
assert sha(PEER / 'canonical-verification.json') == receipt['canonical_verification_sha256']
provenance_controls = {}
for name, key in [('canonical-verification.json', 'canonical_verification_sha256'),
                  ('REPORT.md', 'report_sha256'), ('FINAL_INTEGRATION_FREEZE.json', 'final_freeze_sha256')]:
    provenance_controls[name] = dict(expected_sha256=receipt[key], actual_sha256=sha(PEER / name),
                                     matches=sha(PEER / name) == receipt[key])
dependency_provenance = 'NOT_RECONFIRMED'
accepted_headers = read(PEER / 'staged-source-headers.json')
accepted_loader = read(PEER / 'canonical-actual-loader.json')
frozen = read(PEER / 'FINAL_INTEGRATION_FREEZE.json')
inventory = frozen.get('files', frozen.get('artifacts', {}))
controls = {Path(__file__), W / 'SOURCE_FREEZE.json', W / 'TARGET_AND_PRODUCERS.md',
            ROOT / 'coord/LOCAL_ENVIRONMENT.json', PEER / 'root-acceptance.json',
            PEER / 'REPORT.md', PEER / 'FINAL_INTEGRATION_FREEZE.json',
            PEER / 'canonical-verification.json', PEER / 'staged-source-headers.json',
            PEER / 'canonical-actual-loader.json'}
for path in controls:
    if path.is_relative_to(PEER):
        keys = [str(path), str(path.relative_to(PEER)), str(path.relative_to(LEGACY))]
        candidates = [inventory[key] for key in keys if key in inventory]
        if candidates:
            expected = candidates[0]
            expected = expected['sha256'] if isinstance(expected, dict) else expected
            assert sha(path) == expected, ('Accepted control changed', path)


def clean(text):
    out, pos, depth = [], 0, 0
    while pos < len(text):
        if text.startswith('/-', pos):
            depth += 1
            pos += 2
        elif depth and text.startswith('-/', pos):
            depth -= 1
            pos += 2
        elif depth:
            pos += 1
        elif text.startswith('--', pos):
            end = text.find('\n', pos)
            pos = len(text) if end < 0 else end
            out.append('\n')
        else:
            out.append(text[pos])
            pos += 1
    return ''.join(out)


def imports(path):
    result, prelude = [], False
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


assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b', clean(SOURCE.read_text()))
tool = Path(local['lean']).resolve()
paths = [tool.parent.parent / 'lib/lean', LEGACY / 'stable435/formal/.lake/build/lib/lean',
         LEGACY / 'stable435/differential-geometry/.lake/build/lib/lean']
paths += [path / '.lake/build/lib/lean' for path in sorted((LEGACY / 'stable435/formal/.lake/packages').iterdir()) if path.is_dir()]
unused_absent_prefixes = [str(path) for path in paths if not path.is_dir()]
paths = [path for path in paths if path.is_dir()]
assert all(not (path / (MOD + '.olean')).exists() for path in paths)
resolved, edges, matched = {}, {}, {}


def visit(module):
    if module in resolved:
        return
    if module == MOD:
        source = SOURCE
    else:
        data = accepted_headers[module]
        source = ROOT / 'stable435/formal' / Path(*module.split('.')).with_suffix('.lean') if module.startswith('Poincare4D') else Path(data['source'])
        assert sha(source) == data['sha256'], ('Source differs from accepted canonical closure', module, source)
        if not module.startswith('Poincare4D'):
            assert '/research/' not in str(source), ('Unexpected flat research dependency', module)
    resolved[module], edges[module] = source.resolve(), imports(source)
    for dependency in edges[module]:
        visit(dependency)


visit(MOD)
mathematical_modules = set(resolved)
if 'Lean' in accepted_headers:
    visit('Lean')
tracked = set(resolved.values()) | controls | {tool}
for module, source in resolved.items():
    if module == MOD:
        continue
    fragment = Path(*module.split('.')).with_suffix('.olean')
    selected = next((path / fragment for path in paths if (path / fragment).is_file()), None)
    assert selected is not None, ('Missing inherited object', module)
    physical = selected.resolve()
    expected = accepted_loader[module]
    assert physical == Path(expected['physical_object']).resolve(), ('Physical canonical cache differs', module)
    assert sha(physical) == expected['sha256'], ('Main cache hash differs', module)
    tracked.add(physical)
    matched[module] = dict(source=str(source), source_sha256=sha(source), selected_path=str(selected),
                           physical_object=str(physical), sha256=sha(physical),
                           accepted_receipt=str(PEER / 'root-acceptance.json'), freshly_built=False)

EV.mkdir()
OBJ.mkdir()
assert not list(OBJ.iterdir())
save = lambda name, value: (EV / name).write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n')
config = dict(tool=str(tool), cwd=str(W), LEAN_PATH=os.pathsep.join(map(str, [OBJ, *paths])),
              scope='AUTHOR fresh1 canonical-only target; historical canonical cache references reused read only; dependency acceptance NOT_RECONFIRMED',
              unused_absent_package_prefixes=unused_absent_prefixes,
              target_object_fallback=False, old_proof_rebuild=False, old_declaration_recensus=False,
              old_native_companion_families_rehashed=False)
save('environment.json', config)
tracked.add(EV / 'environment.json')
safe = {'PATH', 'HOME', 'USER', 'LOGNAME', 'TMPDIR', 'TMP', 'TEMP', 'LANG', 'LC_ALL', 'LC_CTYPE', 'TZ'}
env = {key: value for key, value in os.environ.items() if key in safe}
env['LEAN_PATH'] = config['LEAN_PATH']
version = subprocess.check_output([str(tool), '--version'], env=env, text=True, timeout=30).strip()
assert version == 'Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
(EV / 'compiler-version.log').write_text(version + '\n')
tracked.add(EV / 'compiler-version.log')
save('actual-source-headers.json', {module: dict(source=str(path), imports=edges[module],
    audit_only=module not in mathematical_modules) for module, path in resolved.items()})
save('recorded-prerequisite-pairs.json', matched)
save('dependency-provenance-controls.json', dict(status=dependency_provenance,
    root_receipt=str(PEER / 'root-acceptance.json'), root_receipt_sha256=sha(PEER / 'root-acceptance.json'),
    controls=provenance_controls, canonical_acceptance_reconfirmed=False,
    original_reports_or_receipts_modified=False))
reader = EV / 'AllOwned.lean'
reader.write_text('import ' + MOD + '\n' + ('import Lean\n' if 'Lean' in resolved else '') + r'''open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if owner == `UniformParameterTimeFactorization then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Rejected axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\t{owner}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
''')
signature = EV / 'Signatures.lean'
signature.write_text('import ' + MOD + '\n#check @LashofUniformParameterTimeFactorization.exists_uniform_slice_source_factorization\n#print axioms LashofUniformParameterTimeFactorization.exists_uniform_slice_source_factorization\n')
tracked.update([reader, signature])
snapshot = lambda: {str(path.resolve()): sha(path) for path in sorted(tracked)}
before = snapshot()
save('hashes-before.json', before)
runs = []


def run(stage, path, output=None):
    command = [str(tool), '-DautoImplicit=false', '-DmaxHeartbeats=8000000']
    command += ['--root=' + str(path.parent), str(path), '-o', str(output)] if output else ['--stdin']
    start = time.monotonic()
    result = subprocess.run(command, cwd=W, env=env, input=None if output else path.read_text(),
                            capture_output=True, text=True, timeout=600)
    log = result.stdout + result.stderr
    (EV / (stage + '.log')).write_text(log)
    runs.append(dict(stage=stage, command=command, exit_code=result.returncode, warning_count=log.count('warning:'),
                     seconds=time.monotonic() - start, bytes=len(log.encode()), source_sha256=sha(path)))
    save('runs.json', runs)
    print(stage, result.returncode, len(log.encode()), flush=True)
    assert result.returncode == 0 and not re.search(r'warning:|error:|sorryAx', log), log[-10000:]
    if output:
        assert not log
    return log


run('fresh-target', SOURCE, OBJ / (MOD + '.olean'))
fresh = {str(path): sha(path) for path in OBJ.rglob('*') if path.is_file() and not path.is_symlink()}
save('fresh-artifacts.json', fresh)
log = run('all-owned', reader)
actual, rows = {}, []
for line in log.splitlines():
    if line.startswith('LOAD\t'):
        _, module, selected = line.split('\t')
        assert module not in actual
        actual[module] = dict(selected_path=selected, physical_object=str(Path(selected).resolve()), sha256=sha(selected))
    elif line.startswith('DECL\t'):
        _, owner, name, internal, private, raw = line.split('\t')
        axioms = [value.strip() for value in raw.strip('[]').split(',') if value.strip()]
        assert owner == MOD and set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}
        rows.append(dict(name=name, internal=internal == 'true', private=private == 'true', axioms=axioms,
                         own_axiom=False, unsafe=False, partial=False, implemented_by=False))
assert set(actual) == set(resolved), (set(actual) - set(resolved), set(resolved) - set(actual))
for module, pair in matched.items():
    assert all(actual[module][key] == pair[key] for key in actual[module]), ('Native loader mismatch', module)
assert actual[MOD]['selected_path'] == actual[MOD]['physical_object'] == str(OBJ / (MOD + '.olean'))
assert rows and len(rows) == len({row['name'] for row in rows})
save('actual-loader.json', actual)
save('all-owned-declarations.json', rows)
run('signatures', signature)
after = snapshot()
save('hashes-after.json', after)
assert before == after
assert all(sha(path) == digest for path, digest in fresh.items())
verification = dict(status='AUTHOR_VERIFIED_FRESH1_ALL_OWNED_DEPENDENCY_PROVENANCE_NOT_RECONFIRMED',
    recorded_utc=datetime.now(timezone.utc).isoformat(), source=str(SOURCE), source_sha256=sha(SOURCE),
    toolchain=version, tool_sha256=sha(tool), fresh_whole_sources=1, zero_diagnostics=True,
    all_owned=len(rows), public=sum(not row['internal'] and not row['private'] for row in rows),
    internal=sum(row['internal'] for row in rows), private=sum(row['private'] for row in rows),
    private_and_generated_checked=True, std3=True, strict_native_safety=True,
    actual_loader_count=len(actual), mathematical_header_modules=len(mathematical_modules),
    audit_only_modules=sorted(set(resolved) - mathematical_modules), inherited_pairs=len(matched),
    historical_canonical_receipt_reference=str(PEER / 'root-acceptance.json'),
    historical_canonical_receipt_sha256=sha(PEER / 'root-acceptance.json'),
    dependency_provenance=dependency_provenance, canonical_acceptance_reconfirmed=False,
    tracked_hash_count=len(before), hashes_unchanged=True, target_fallback=False,
    source_compiled_from_actual_codex_worktree=True, canonical_imports_only=True,
    old_source_and_main_objects_rehashed=True, old_native_companion_families_rehashed=False,
    old_proofs_rebuilt=False, old_declarations_recensused=False,
    whole_compact_parameter_uniform=True, all_parameter_base_identity=True,
    global_original_injectivity_assumed=False, ambient_base_extension_assumed=False,
    desired_output_certificate_assumed=False, finite_time_iteration_proved=False,
    CX101_proved=False, full_Lashof_B_proved=False, original_poincare_complete=False,
    independent_review=False, root_acceptance_claimed=False, runs=runs)
save('verification.json', verification)
print('AUTHOR FINAL GATE PASS', len(rows), len(actual), len(before), flush=True)
