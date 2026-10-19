"""Author fresh1 reproduction; pending prerequisites remain explicitly pending.
All writes are confined to this directory. No Git, old source, or cache write.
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
LOCAL = json.loads((ROOT / 'coord/LOCAL_ENVIRONMENT.json').read_text())
LEGACY = Path(LOCAL['legacy_root'])
TARGET = 'TwoStageHandleExtension'
SOURCE = ROOT / 'research/parallel_codex/lashof_two_stage_handle_extension/TwoStageHandleExtension.lean'
OLD = LEGACY / 'research/parallel_codex/lashof_two_stage_handle_extension'
PATCH = LEGACY / 'research/terminal_codex_wave_20261018/periodic_lift/resume-018'
TIME = ROOT / 'research/git_codex/time_pasting_prerequisite_review'
REGULAR = LEGACY / 'research/terminal_codex_wave_20261018/periodic_lift/resume-016'
SEAM = LEGACY / 'research/parallel_codex/lashof_seam_good_position'
EV = W / 'evidence'
OBJ = EV / 'objects'


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def read(path):
    return json.loads(Path(path).read_text())


def absolute(path, base):
    path = Path(path)
    if path.is_absolute():
        return path.resolve()
    return ((LEGACY if str(path).startswith(('research/', 'stable435/', 'toolchains/')) else base) / path).resolve()


def clean(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith('/-', i):
            depth += 1
            i += 2
        elif depth and text.startswith('-/', i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text.startswith('--', i):
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
            out.append('\n')
        else:
            out.append(text[i])
            i += 1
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


assert not EV.exists(), 'Use a new empty evidence directory; never overwrite a prior attempt'
controls = {Path(__file__), W / 'PRE_REVIEW.md', ROOT / 'coord/LOCAL_ENVIRONMENT.json',
            ROOT / 'coord/tasks/CX-001.md'}
headers, records, bank = {}, {}, {}
inventory_checks = {}
for base in [PATCH, TIME, REGULAR]:
    frozen = read(base / 'FINAL_REVIEW_FREEZE.json')
    inventory = frozen.get('files', frozen.get('artifacts'))
    for name, value in inventory.items():
        path = absolute(name, base)
        expected = value['sha256'] if isinstance(value, dict) else value
        assert sha(path) == expected, ('Frozen artifact drift', path)
        controls.add(path)
    inventory_checks[str(base)] = len(inventory)
    controls.add(base / 'FINAL_REVIEW_FREEZE.json')
    for name in ['verification.json', 'REPORT.md', 'SOURCE_FREEZE.json',
                 'evidence/real-headers.json', 'evidence/actual-loader.json',
                 'evidence/hashes-before.json', 'evidence/hashes-after.json']:
        controls.add(base / name)
    before, after = read(base / 'evidence/hashes-before.json'), read(base / 'evidence/hashes-after.json')
    assert before == after
    bank.update({absolute(name, base): value for name, value in after.items()})
    for module, data in read(base / 'evidence/real-headers.json').items():
        path = absolute(data['source'], base)
        if module in headers:
            assert sha(path) == sha(headers[module])
        headers[module] = path
    for module, data in read(base / 'evidence/actual-loader.json').items():
        records.setdefault(module, []).append(dict(data, evidence=str(base)))
assert read(PATCH / 'verification.json')['status'] == 'INDEPENDENT_REVIEW_PASS_PENDING_ROOT_ACCEPTANCE'
assert not (PATCH / 'root-acceptance.json').exists()
assert not (TIME / 'root-acceptance.json').exists()
assert read(REGULAR / 'root-acceptance.json')['status'] == 'ROOT_ACCEPTED'
controls.add(REGULAR / 'root-acceptance.json')

original_freeze = read(OLD / 'DEVELOPMENT_FINAL_FREEZE.json')
assert original_freeze['formal_author_gate_performed'] is False
assert original_freeze['all_owned_native_gate_performed'] is False
for name, expected in original_freeze['files'].items():
    path = OLD / name
    assert sha(path) == expected
    controls.add(path)
controls.add(OLD / 'DEVELOPMENT_FINAL_FREEZE.json')
assert sha(SOURCE) == original_freeze['sources'][TARGET]['sha256']
assert len(SOURCE.read_text().splitlines()) == 127
assert read(OLD / 'SOURCE_FREEZE.json')['mathematical_author'] == 'proper_joint_review'
assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b', clean(SOURCE.read_text()))
headers[TARGET] = SOURCE
seam_source = SEAM / 'SeamGoodPosition.lean'
seam_object = SEAM / 'development-objects/SeamGoodPosition.olean'
provenance = read(OLD / 'PROVENANCE.json')
assert sha(seam_source) == provenance['files']['research/parallel_codex/lashof_seam_good_position/SeamGoodPosition.lean']
assert sha(seam_object) == provenance['files']['research/parallel_codex/lashof_seam_good_position/development-objects/SeamGoodPosition.olean']
assert not (SEAM / 'independent-review/root-acceptance.json').exists()
headers['SeamGoodPosition'] = seam_source
for module, source in [('SeamGoodPosition', seam_source),
                       ('SampleCollarRegions', headers['SampleCollarRegions']),
                       ('InitialCollarPatch', headers['InitialCollarPatch']),
                       ('ParameterBaseChange', headers['ParameterBaseChange'])]:
    local_source = (ROOT / source.relative_to(LEGACY)) if source.is_relative_to(LEGACY) else source
    assert sha(local_source) == sha(source), ('Reviewed worktree copy differs', module)
    controls.add(local_source)
records['SeamGoodPosition'] = [dict(sha256=sha(seam_object), evidence='FROZEN DEVELOPMENT ONLY',
                                    selected_path=str(seam_object), physical_object=str(seam_object))]
controls.update([SEAM / 'SOURCE_FREEZE.json', SEAM / 'PROOF_SCOPE.md',
                 SEAM / 'independent-review/PRE_REVIEW.md'])

tool = Path(LOCAL['lean']).resolve()
base_paths = list(dict.fromkeys([str(tool.parent.parent / 'lib/lean'),
                                str(TIME / 'evidence/objects'), str(PATCH / 'objects'),
                                str(SEAM / 'development-objects'),
                                *read(PATCH / 'evidence/environment.json')['LEAN_PATH'].split(os.pathsep)]))
base_paths = list(map(Path, base_paths))
assert all(path.is_dir() for path in base_paths)
assert all(not (path / (TARGET + '.olean')).exists() for path in base_paths)
resolved, edges = {}, {}


def visit(module):
    if module in resolved:
        return
    path = headers[module]
    resolved[module], edges[module] = path, imports(path)
    for dependency in edges[module]:
        visit(dependency)


visit(TARGET)
mathematical_modules = set(resolved)
tracked = set(resolved.values()) | controls | {tool}
matched = {}
for module, source in resolved.items():
    if module == TARGET:
        continue
    fragment = Path(*module.split('.')).with_suffix('.olean')
    selected = next((path / fragment for path in base_paths if (path / fragment).is_file()), None)
    assert selected is not None, ('Missing object', module)
    physical = selected.resolve()
    digest = sha(physical)
    eligible = [record for record in records[module] if record['sha256'] == digest]
    assert eligible, ('Object differs from all recorded evidence', module, physical)
    if module == 'SeamGoodPosition':
        assert physical == seam_object.resolve()
        source_digest = sha(source)
    else:
        assert source.resolve() in bank and sha(source) == bank[source.resolve()], ('Source drift', module)
        source_digest = bank[source.resolve()]
    tracked.add(physical)
    status = ('FROZEN_DEVELOPMENT_ONLY' if module == 'SeamGoodPosition' else
              'NONAUTHOR_FRESH2_PENDING_ROOT' if module in {'InitialCollarPatch', 'SampleCollarRegions'} else
              'CODEX_INTERNAL_NONAUTHOR_PENDING_CLAUDE_ROOT' if module == 'ParameterBaseChange' else
              'INHERITED_RECORDED_PREREQUISITE')
    matched[module] = dict(source=str(source), source_sha256=source_digest,
                           selected_path=str(selected), physical_object=str(physical), sha256=digest,
                           recorded_evidence=[record['evidence'] for record in eligible], status=status)

EV.mkdir()
OBJ.mkdir()
assert not list(OBJ.iterdir())


def save(name, data):
    (EV / name).write_text(json.dumps(data, ensure_ascii=False, indent=2) + '\n')


config = dict(tool=str(tool), cwd=str(SOURCE.parent), LEAN_PATH=os.pathsep.join(map(str, [OBJ, *base_paths])),
              role='AUTHOR_MECHANICAL_REPRODUCTION_NOT_INDEPENDENT', target_fallback=False,
              pending_prerequisites=['SeamGoodPosition', 'InitialCollarPatch', 'SampleCollarRegions', 'ParameterBaseChange'],
              previous_frozen_inventories_checked=inventory_checks, inherited_cache_rebuild=False)
save('environment.json', config)
tracked.add(EV / 'environment.json')
allowed_env = {'PATH', 'HOME', 'USER', 'LOGNAME', 'TMPDIR', 'TMP', 'TEMP', 'LANG', 'LC_ALL', 'LC_CTYPE', 'TZ'}
env = {key: value for key, value in os.environ.items() if key in allowed_env}
env['LEAN_PATH'] = config['LEAN_PATH']
version = subprocess.check_output([str(tool), '--version'], env=env, text=True, timeout=30).strip()
assert version == 'Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
(EV / 'compiler-version.log').write_text(version + '\n')
tracked.add(EV / 'compiler-version.log')
save('prerequisite-source-object-pairs.json', matched)
save('real-headers.json', {module: dict(source=str(path), imports=edges[module],
                                      audit_only=module not in mathematical_modules) for module, path in resolved.items()})
reader = EV / 'AllOwned.lean'
reader.write_text('import TwoStageHandleExtension\n' + r'''open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if owner == `TwoStageHandleExtension then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Rejected axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\t{owner}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
''')
signature = EV / 'Signatures.lean'
signature.write_text('import TwoStageHandleExtension\n' + ''.join('#check @' + name + '\n' for name in [
    'LashofTwoStageHandle.remainingTime', 'LashofTwoStageHandle.remainingTime_zero',
    'LashofTwoStageHandle.remainingTime_one', 'LashofTwoStageHandle.remainingTime_coe',
    'LashofTwoStageHandle.exists_two_stage_handle_extension']) +
    '#print axioms LashofTwoStageHandle.exists_two_stage_handle_extension\n')
tracked.update([reader, signature])
snapshot = lambda: {str(path.resolve()): sha(path) for path in sorted(tracked)}
before = snapshot()
save('hashes-before.json', before)
runs = []


def run(stage, path, output=None):
    command = [str(tool), '-DautoImplicit=false', '-DmaxHeartbeats=8000000']
    command += ['--root=' + str(path.parent), str(path), '-o', str(output)] if output else ['--stdin']
    start = time.monotonic()
    result = subprocess.run(command, cwd=SOURCE.parent, env=env, input=None if output else path.read_text(),
                            capture_output=True, text=True, timeout=600)
    log = result.stdout + result.stderr
    (EV / (stage + '.log')).write_text(log)
    runs.append(dict(stage=stage, command=command, exit_code=result.returncode, seconds=time.monotonic() - start,
                     warning_count=log.count('warning:'), bytes=len(log.encode()),
                     source_sha256=sha(path), output_sha256=sha(output) if output and output.exists() else None))
    save('runs.json', runs)
    print(stage, result.returncode, len(log.encode()), flush=True)
    assert result.returncode == 0 and not re.search(r'warning:|error:|sorryAx', log), log[-10000:]
    if output:
        assert not log
    return log


run('fresh-target', SOURCE, OBJ / (TARGET + '.olean'))
fresh = {str(path): sha(path) for path in OBJ.rglob('*') if path.is_file() and not path.is_symlink()}
save('fresh-artifacts.json', fresh)
log = run('all-owned', reader)
actual, rows = {}, []
for line in log.splitlines():
    if line.startswith('LOAD\t'):
        _, module, selected = line.split('\t')
        assert module not in actual
        physical = Path(selected).resolve()
        actual[module] = dict(selected_path=selected, physical_object=str(physical), sha256=sha(physical))
    elif line.startswith('DECL\t'):
        _, module, name, internal, private, raw = line.split('\t')
        axioms = [value.strip() for value in raw.strip('[]').split(',') if value.strip()]
        assert module == TARGET and set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}
        rows.append(dict(module=module, name=name, internal=internal == 'true', private=private == 'true',
                         axioms=axioms, own_axiom=False, unsafe=False, partial=False, implemented_by=False))
assert set(actual) == set(resolved), (set(actual) - set(resolved), set(resolved) - set(actual))
for module, pair in matched.items():
    assert all(actual[module][key] == pair[key] for key in actual[module]), ('Actual loader changed selection', module)
assert actual[TARGET]['selected_path'] == str(OBJ / (TARGET + '.olean'))
assert actual[TARGET]['physical_object'] == str(OBJ / (TARGET + '.olean'))
assert rows and len(rows) == len({row['name'] for row in rows})
save('actual-loader.json', actual)
save('all-owned-declarations.json', rows)
run('signatures', signature)
after = snapshot()
save('hashes-after.json', after)
assert before == after
assert all(sha(path) == digest for path, digest in fresh.items())
verification = dict(status='AUTHOR_MECHANICAL_FRESH1_ALL_OWNED_PASS_WITH_PENDING_PREREQUISITES',
                    recorded_utc=datetime.now(timezone.utc).isoformat(), target=str(SOURCE), source_sha256=sha(SOURCE),
                    mathematical_author='proper_joint_review', reviewer='same author', independent_review=False,
                    claude_reciprocal_review=False, root_acceptance_claimed=False, prerequisites_all_accepted=False,
                    toolchain=version, fresh_whole_sources=1, zero_diagnostics=True, all_owned=len(rows),
                    public=sum(not row['internal'] and not row['private'] for row in rows),
                    internal=sum(row['internal'] for row in rows), private=sum(row['private'] for row in rows),
                    all_private_generated_checked=True, std3=True, strict_native_safety=True,
                    actual_loader_count=len(actual), mathematical_header_modules=len(mathematical_modules),
                    audit_only_modules=sorted(set(resolved) - mathematical_modules), inherited_pairs=len(matched),
                    source_and_main_object_pairs_rehashed=True, native_companion_families_rehashed=False,
                    tracked_hash_count=len(before), hashes_unchanged=True, initially_empty_target_objects=True,
                    author_development_target_fallback=False, old_sources_rebuilt=False, old_declarations_recensused=False,
                    pending_prerequisites=config['pending_prerequisites'], runs=runs,
                    arbitrary_AgreeNear_reduction_proved=False, full_Lashof_B_proved=False, original_poincare_complete=False)
save('verification.json', verification)
print('AUTHOR MECHANICAL PASS', len(rows), len(actual), len(before), flush=True)
