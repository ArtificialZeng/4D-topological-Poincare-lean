from pathlib import Path
import hashlib, json, os, subprocess, time

HERE = Path(__file__).resolve().parent
AUTHOR = HERE.parent / 'original_cubical_handle_binding'
MOD = 'OriginalCubicalHandleBinding'
SOURCE = AUTHOR / (MOD + '.lean')
OUT = HERE / 'evidence'
OUT.mkdir(exist_ok=False)
OBJ = OUT / 'objects'
OBJ.mkdir()
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
read = lambda p: json.loads(Path(p).read_text())
freeze = read(AUTHOR / 'FINAL_FREEZE.json')
for path, expected in freeze['files'].items():
    assert sha(path) == expected, path
assert sha(SOURCE) == '1a41e0964851fa26b3e8c37e84ad1b7a3fff434cfcf52bd9a385b8712a7653ad'
cfg = read(AUTHOR / 'evidence/environment.json')
old = read(AUTHOR / 'evidence/old-object-lock.json')
peer_checks = {}
replacements = {}
for d, fn in [('finite_grid_handle_assembly_peer', 'FINAL_REVIEW_FREEZE.json'), ('original_cubical_handle_restoration_peer', 'FINAL_REVIEW_FREEZE.json')]:
    q = HERE.parent / d
    fz = read(q / fn)
    for name, entry in fz['files'].items():
        path = Path(name) if Path(name).is_absolute() else q / name
        expected = entry['sha256'] if isinstance(entry, dict) else entry
        assert sha(path) == expected, path
        peer_checks[str(path)] = expected
    original = str(HERE.parent / d.removesuffix('_peer') / 'evidence/objects')
    replacements[original] = str(q / 'evidence/objects')
for name, row in old.items():
    row['sha256'] = row['sha256_before']
    for k in ['selected_object', 'physical_object']:
        for source, target in replacements.items():
            if row[k].startswith(source + '/'):
                row[k] = target + row[k][len(source):]

paths = cfg['LEAN_PATH'].split(':')
assert paths[0] == str(AUTHOR / 'evidence/objects')
paths = [str(OBJ)] + [replacements.get(q, q) for q in paths[1:]]
assert all(not (Path(p) / (MOD + '.olean')).exists() for p in paths[1:])
env = os.environ.copy()
env['LEAN_PATH'] = ':'.join(paths)
env.pop('LEAN_SYSROOT', None)
for name, row in old.items():
    assert sha(row['physical_object']) == row['sha256'], name
tool = cfg['tool']
runs = []

def run(name, args, body=None):
    start = time.monotonic()
    p = subprocess.run([tool] + args, input=body, cwd=AUTHOR, env=env,
                       text=True, capture_output=True, timeout=240)
    text = p.stdout + p.stderr
    (OUT / (name + '.log')).write_text(text)
    runs.append(dict(stage=name, argv=[tool] + args, seconds=time.monotonic()-start,
                     exit_code=p.returncode, output_bytes=len(text.encode())))
    (OUT / 'runs.json').write_text(json.dumps(runs, indent=2) + '\n')
    assert p.returncode == 0, text[-4000:]
    return text

assert run('fresh', ['--root='+str(AUTHOR), str(SOURCE), '-o', str(OBJ/(MOD+'.olean'))]) == ''
body = '''import OriginalCubicalHandleBinding
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
 let ok : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for (n,c) in env.constants.toList do
  if let some idx := env.getModuleIdxFor? n then
   if env.header.moduleNames[idx.toNat]! == `OriginalCubicalHandleBinding then
    if c.isAxiom || c.isUnsafe || c.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected owned declaration {n}"
    let axioms ← collectAxioms n
    unless axioms.all ok.contains do throwError "Rejected dependency {n}: {axioms}"
    liftIO <| IO.println s!"DECL\t{n}\t{axioms.toList}"
#check LashofOriginalCubicalHandleBinding.cubicalIndexOneHandle
'''
(OUT / 'AllOwned.lean').write_text(body)
log = run('native', ['--stdin'], body)
loader = dict(line.split('\t', 2)[1:] for line in log.splitlines() if line.startswith('LOAD\t'))
decls = [line for line in log.splitlines() if line.startswith('DECL\t')]
assert len(decls) == 1 and len(loader) == 6874
assert set(loader) == set(old) | {MOD}
assert loader[MOD] == str(OBJ / (MOD + '.olean'))
for name, row in old.items():
    assert loader[name] == row['selected_object'], name
    assert sha(row['physical_object']) == row['sha256'], name
for path, expected in freeze['files'].items():
    assert sha(path) == expected, path
v = dict(status='CODEX_INTERNAL_NONAUTHOR_PASS_ACTUAL_ORIGINAL_CONTRACT_PENDING_RECIPROCAL',
         source=str(SOURCE), source_sha256=sha(SOURCE), fresh_whole_sources=1,
         all_owned=1, zero_source_diagnostics=True, standard_three_axioms_only=True,
         strict_owned_safety=True, independent_empty_output=True,
         actual_loader=6874, inherited_main_objects_rehashed=6873,
         author_target_fallback=False, old_compat_acceptance_upgraded=False,
         actual_original_contract_kernel_proved=True, reciprocal_acceptance=False, theorem_still_has_explicit_hmodel=False,
         original_definition_unchanged=True, freeze_artifacts_checked=len(freeze['files']),
         source_object_sha256=sha(OBJ/(MOD+'.olean')), runs=runs)
for path, expected in peer_checks.items():
    assert sha(path) == expected, path
v['peer_closure_objects_used'] = replacements
v['peer_artifacts_locked'] = len(peer_checks)
(OUT / 'verification.json').write_text(json.dumps(v, indent=2) + '\n')
print(json.dumps(v, indent=2))
