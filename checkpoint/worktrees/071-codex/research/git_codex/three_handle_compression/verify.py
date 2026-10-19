"""Author empty-prefix fresh1; real p3 geometry and exact inherited cache reuse."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

W = Path(__file__).resolve().parent
ROOT = W.parents[2]
G = W.parent / 'three_handle_geometry'
OLD = W.parent / 'two_handle_compression_peer'
TARGET = 'ThreeHandleCollarCompression'
SOURCE = W / (TARGET + '.lean')
EV, OBJ = W / 'evidence', W / 'evidence/objects'
read = lambda p: json.loads(Path(p).read_text())
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert not EV.exists(), 'Preserve earlier gate attempts instead of overwriting'
assert read(W / 'SOURCE_FREEZE.json')['sources'] == {str(SOURCE): sha(SOURCE)}
assert sha(SOURCE) == '927fcfdef774acc7cc13452400cc950ccb7aa206bfab2b30f9d69a461234c6a0'
controls = {}


def pin(path, expected=None):
    p = Path(path).resolve(strict=True)
    actual = sha(p)
    assert expected is None or actual == expected, ('Frozen prerequisite drift', str(p), actual, expected)
    if str(p) in controls:
        assert controls[str(p)] == actual
    controls[str(p)] = actual


geometry_manifest = G / 'FINAL_FREEZE.json'
pin(geometry_manifest)
geometry_freeze = read(geometry_manifest)
for name, row in geometry_freeze['files'].items():
    path = Path(name)
    path = path if path.is_absolute() else G / path
    pin(path, row['sha256'] if isinstance(row, dict) else row)
geometry_gate = read(G / 'evidence/verification.json')
assert geometry_gate['status'] == 'AUTHOR_FRESH2_ALL_OWNED_PASS_PENDING_PEER'
assert geometry_gate['pass'] and geometry_gate['all_owned_count'] == 83
assert geometry_gate['sources'][str(G / 'ThreeHandleGeometry.lean')] == '807ee67f468a6c7e2ad9bd748b681d6b52d3f544c35b13d992011091fab37651'
pin(G / 'ThreeHandleGeometry.lean', geometry_gate['sources'][str(G / 'ThreeHandleGeometry.lean')])
# The old p2 peer is a read-only source/cache binding for the generic radial
# reference only. Its p2 target object is never selected or relabeled as p3.
pin(OLD / 'FINAL_FREEZE.json')
old_freeze = read(OLD / 'FINAL_FREEZE.json')
for name, row in old_freeze['files'].items():
    p = Path(name)
    p = p if p.is_absolute() else OLD / p
    pin(p, row['sha256'] if isinstance(row, dict) else row)
expected = {}
for module, row in read(OLD / 'evidence/old-object-lock.json').items():
    expected[module] = {'physical_object': row['physical_object'],
        'sha256': row.get('sha256', row.get('sha256_before')),
        'manifest': str(OLD / 'evidence/old-object-lock.json')}
for module, row in read(G / 'evidence/old-object-lock.json').items():
    expected[module] = {'physical_object': row['physical_object'], 'sha256': row['sha256_before'],
        'manifest': str(G / 'evidence/old-object-lock.json')}
geometry_object = G / 'evidence/objects/ThreeHandleGeometry.olean'
pin(geometry_object)
expected['ThreeHandleGeometry'] = {'physical_object': str(geometry_object.resolve()),
    'sha256': sha(geometry_object), 'manifest': str(geometry_manifest)}
direct = {m: row for m, row in read(G / 'evidence/direct-source-object-provenance.json').items()
    if 'selected_object' in row}
direct.update({m: row for m, row in read(OLD / 'evidence/direct-source-object-provenance.json').items()
    if m == 'DifferentialGeometry.Topology.ClosedBall.RadialCompression'})
direct['ThreeHandleGeometry'] = {'source': str(G / 'ThreeHandleGeometry.lean'),
    'source_sha256': geometry_gate['sources'][str(G / 'ThreeHandleGeometry.lean')],
    'selected_object': str(geometry_object), 'object_sha256': sha(geometry_object),
    'role': 'AUTHOR_FRESH2_ALL83_PENDING_PEER_GEOMETRY; genuine p3 source/object'}
template = W.parent / 'two_handle_compression/TwoHandleCollarCompression.lean'
pin(template, '2275974fc171613cacf83618b01f7ac13bbb61f226f9211564a28874ba26c837')
cfg = read(G / 'evidence/environment.json')
paths = [Path(p) for p in cfg['LEAN_PATH'].split(':')]
assert all(p.is_dir() and not (p / (TARGET + '.olean')).exists() for p in paths)
tool = Path(cfg['tool']).resolve(strict=True)
EV.mkdir()
OBJ.mkdir()
assert not list(OBJ.iterdir())
cfg.update(cwd=str(W), LEAN_PATH=':'.join(map(str, [OBJ, *paths])),
    scope='AUTHOR_FRESH1 real Side3×Free1 compression; p3 geometry author83 pending peer',
    own_prefix_initially_empty=True, target_fallback=False, formal_prerequisites_all_accepted=False)
save = lambda name, value: (EV / name).write_text(json.dumps(value, indent=2) + '\n')
save('environment.json', cfg)
env = {k: v for k, v in os.environ.items() if k in {
    'PATH', 'HOME', 'USER', 'LOGNAME', 'TMPDIR', 'TMP', 'TEMP', 'LANG', 'LC_ALL', 'LC_CTYPE', 'TZ'}}
env.update(LEAN_PATH=cfg['LEAN_PATH'], PYTHONDONTWRITEBYTECODE='1')
version = subprocess.check_output([str(tool), '--version'], env=env, text=True, timeout=30).strip()
assert version == 'Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
runs = []


def run(label, path, output=None):
    command = [str(tool), '-DautoImplicit=false', '-DmaxHeartbeats=4000000']
    command += ['--root=' + str(W), str(path), '-o', str(output)] if output else ['--stdin']
    started = time.monotonic()
    p = subprocess.run(command, cwd=W, env=env, input=None if output else path.read_text(),
        capture_output=True, text=True, timeout=300)
    text = p.stdout + p.stderr
    (EV / (label + '.log')).write_text(text)
    runs.append({'label': label, 'command': command, 'exit_code': p.returncode,
        'seconds': time.monotonic() - started, 'input_sha256': sha(path),
        'log_sha256': sha(EV / (label + '.log')),
        'object_sha256': sha(output) if output and output.exists() else None})
    save('runs.json', runs)
    print(label, p.returncode, len(text.encode()), flush=True)
    assert p.returncode == 0 and not re.search(r'warning:|error:|sorryAx', text), text[-10000:]
    if output:
        assert not text
    return text


prior_reader = EV / 'PriorLoader.input'
prior_reader.write_text('''import ThreeHandleGeometry
import DifferentialGeometry.Topology.ClosedBall.RadialCompression
import Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
''')
prior_log = run('prior-loader', prior_reader)
loader = dict(line.split('\t')[1:] for line in prior_log.splitlines() if line.startswith('LOAD\t'))
assert TARGET not in loader
assert 'ThreeHandleGeometry' in loader and 'ThreeHandleCollarDisplacement' not in loader
assert not any(m.startswith('TwoHandle') for m in loader)
assert 'LashofHandleContract' in loader and not any(m.endswith('.LashofHandleContract') for m in loader)
pairs = {}
toolroot = tool.parent.parent
for module, selected in loader.items():
    row = expected[module]
    physical = Path(selected).resolve(strict=True)
    assert physical == Path(row['physical_object']).resolve(), ('Old object realpath mismatch', module)
    pin(physical, row['sha256'])
    if module in direct:
        source = Path(direct[module]['source'])
        pin(source, direct[module]['source_sha256'])
        assert sha(physical) == direct[module]['object_sha256']
        source_role = 'EXACT_FROZEN_DIRECT_SOURCE_OBJECT'
    else:
        rel = module.replace('.', '/') + '.lean'
        candidates = []
        tag = '/.lake/build/lib/lean/'
        if tag in str(physical):
            candidates.append(Path(str(physical).split(tag)[0]) / rel)
        if physical.is_relative_to(toolroot / 'lib/lean'):
            candidates += [toolroot / 'src/lean' / rel, toolroot / 'src/lean/lake' / rel]
        source = next((p for p in candidates if p.is_file()), None)
        assert source is not None, ('No actual source mapping', module, str(physical))
        pin(source)
        source_role = 'NATIVE_REFERENCE_SOURCE_SNAPSHOT_NO_NEW_HISTORICAL_ACCEPTANCE'
    pairs[module] = dict(source=str(source), source_sha256=sha(source), source_role=source_role,
        selected_object=selected, physical_object=str(physical), object_sha256=row['sha256'],
        exact_prior_manifest=row['manifest'])
save('inherited-source-object-pairs.json', pairs)
save('direct-source-object-provenance.json', {m: row for m, row in direct.items() if m in loader})
reader = EV / 'AllOwned.input'
reader.write_text('import ' + TARGET + '\nimport Lean\n' + r'''open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   if env.header.moduleNames[i.toNat]! == `ThreeHandleCollarCompression then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected target declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Rejected axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
#check @LashofThreeHandleCompression.exists_collar_compression
#check @LashofThreeHandleCompression.collar_compression_nonvacuity
''')
for p in [SOURCE, W / 'SOURCE_FREEZE.json', W / 'TARGET.md', Path(__file__),
          prior_reader, reader, tool, EV / 'environment.json']:
    pin(p)
save('hashes-before.json', controls)
run('fresh-whole-source', SOURCE, OBJ / (TARGET + '.olean'))
audit = run('native-all-owned', reader)
actual, declarations = {}, []
for line in audit.splitlines():
    if line.startswith('LOAD\t'):
        _, module, selected = line.split('\t')
        assert module not in actual
        actual[module] = selected
    elif line.startswith('DECL\t'):
        _, name, internal, private, axioms = line.split('\t')
        declarations.append({'name': name, 'internal': internal == 'true',
            'private': private == 'true', 'axioms': axioms})
assert set(actual) == set(loader) | {TARGET}
assert actual[TARGET] == str(OBJ / (TARGET + '.olean'))
for module, selected in loader.items():
    assert actual[module] == selected, ('Inherited native selection changed', module)
assert declarations and any(d['name'] == 'LashofThreeHandleCompression.exists_collar_compression' for d in declarations)
assert len({d['name'] for d in declarations}) == len(declarations)
after = {path: sha(path) for path in controls}
save('hashes-after.json', after)
assert after == controls, 'Source/cache/control changed across actual fresh gate'
save('actual-loader.json', actual)
save('all-owned.json', declarations)
v = {'status': 'AUTHOR_FRESH1_ALL_OWNED_PASS_PENDING_PEER',
    'recorded_utc': datetime.now(timezone.utc).isoformat(), 'tool_version': version,
    'source': str(SOURCE), 'source_sha256': sha(SOURCE),
    'object': str(OBJ / (TARGET + '.olean')), 'object_sha256': sha(OBJ / (TARGET + '.olean')),
    'fresh_whole_sources': 1, 'source_diagnostics': 0, 'all_owned': len(declarations),
    'private': sum(d['private'] for d in declarations),
    'internal_including_private': sum(d['internal'] for d in declarations),
    'noninternal_nonprivate': sum(not d['internal'] and not d['private'] for d in declarations),
    'private_generated_included': True, 'only_standard_three_axioms': True, 'strict_safety': True,
    'own_prefix_initially_empty': True, 'target_fallback': False,
    'actual_loader_count': len(actual), 'inherited_exact_main_object_pairs': len(pairs),
    'actual_old_sources_hashed': len(pairs), 'locked_source_object_control_files': len(controls),
    'all_hashes_fixed': True, 'geometry_author_freeze_files_checked': len(geometry_freeze['files']),
    'geometry_author83_pending_peer': True, 'p2_template_only_no_p2_target_imported': True,
    'actual_side3_freeFin1_identity': True, 'old_proofs_rebuilt_or_recensused': False,
    'all_old_companions_rehashed': False, 'root_or_opposite_acceptance_claimed': False,
    'onto_collar_or_expanded_claimed': False, 'compactly_supported_isotopy_claimed': False,
    'full_p3_B_S2_or_Poincare_proved': False, 'Git_commands': False, 'runs': runs}
save('verification.json', v)
(W / 'verification.json').write_text(json.dumps(v, indent=2) + '\n')
print(json.dumps({k: v[k] for k in ['status', 'all_owned', 'private', 'internal_including_private',
    'actual_loader_count', 'locked_source_object_control_files']}, indent=2), flush=True)
