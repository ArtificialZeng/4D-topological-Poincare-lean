"""Fresh one-source author gate over the exact independently reviewed DS006 bank."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, os, re, subprocess, time

W = Path(__file__).resolve().parent
OLD = W.parent / 'deepseek_ds006_peer/gate_01'
BASE = Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
TOOL = BASE / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
TARGET = 'AnchoredTubeRecenter'
SOURCE = W / 'sources' / (TARGET + '.lean')
read = lambda p: json.loads(Path(p).read_text())
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
controls = {}

def pin(p, h=None):
    p = Path(p).resolve(strict=True)
    if str(p) in controls:
        assert h is None or controls[str(p)] == h
        return
    got = sha(p)
    assert h is None or got == h, ('hash mismatch', str(p), h, got)
    controls[str(p)] = got

pin(OLD / 'FINAL_REVIEW_FREEZE.json',
    'e9757533630c300ab912b42207281f6a6009c2893021b317a990dec383dc39e5')
known = {}
for n, r in read(OLD / 'FINAL_REVIEW_FREEZE.json')['files'].items():
    pin(OLD / n, r['sha256'])
    known[str((OLD / n).resolve(strict=True))] = r['sha256']
before = read(OLD / 'evidence/hashes-before.json')
assert before == read(OLD / 'evidence/hashes-after.json')
known.update(before)
for p in [TOOL, Path(__file__), SOURCE]:
    pin(p)
bank = read(OLD / 'evidence/actual-source-object-pairs.json')
assert TARGET not in bank
E = W / 'evidence'
E.mkdir(exist_ok=False)
O = E / 'objects'
O.mkdir()
save = lambda n, x: (E / n).write_text(json.dumps(x, indent=2) + '\n')
pairs, aliases, companions = {}, {}, {}
for m, r in bank.items():
    rel = Path(*m.split('.'))
    source, main = Path(r['source']), Path(r['physical_object'])
    pin(source, r['source_sha256'])
    pin(main, r['object_sha256'])
    assert '/deepseek/' not in str(main) and '/development/' not in str(main)
    a = O / rel.with_suffix('.olean')
    a.parent.mkdir(parents=True, exist_ok=True)
    a.symlink_to(main)
    aliases[str(a)] = str(main.resolve(strict=True))
    pairs[m] = dict(r, selected_object=str(a), physical_object=str(main.resolve(strict=True)),
                    provenance='Frozen DS006 independent peer source/main bank; inherited unchanged')
    for suffix in ['.olean.private', '.olean.server', '.ir', '.ir.sig', '.ilean']:
        cp = main.with_suffix(suffix)
        if cp.is_file():
            h = known.get(str(cp.resolve(strict=True)))
            assert h is not None, ('unbound companion', cp)
            pin(cp, h)
            companions[str(cp.resolve(strict=True))] = h
            a = O / rel.with_suffix(suffix)
            a.symlink_to(cp)
            aliases[str(a)] = str(cp.resolve(strict=True))

assert not (O / (TARGET + '.olean')).exists()
save('source-order.json', [TARGET])
save('inherited-source-object-pairs.json', pairs)
save('native-companion-bindings.json', companions)
save('namespace-aliases.json', aliases)
env = {k: v for k, v in os.environ.items()
       if k in {'PATH', 'HOME', 'USER', 'LOGNAME', 'TMPDIR', 'TMP', 'TEMP', 'LANG', 'LC_ALL', 'LC_CTYPE', 'TZ'}}
env.update(LEAN_PATH=str(O), PYTHONDONTWRITEBYTECODE='1')
version = subprocess.check_output([str(TOOL), '--version'], env=env, text=True).strip()
assert 'version 4.35.0,' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version
save('environment.json', {'tool': str(TOOL), 'tool_version': version, 'cwd': str(W / 'sources'),
                         'LEAN_PATH': str(O), 'fresh_whole_sources': [TARGET],
                         'frozen_old_bank': str(OLD), 'available_old_pairs': len(pairs),
                         'target_main_initially_absent': True, 'author_or_dev_target_fallback': False})
reader = E / 'all-owned-reader.txt'
reader.write_text('''import AnchoredTubeRecenter
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if owner == `AnchoredTubeRecenter then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\t{owner}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
#check AnchoredTubeRecenter.modelNormalize
#check AnchoredTubeRecenter.halfNormalize
#check AnchoredTubeRecenter.recentered
#check AnchoredTubeRecenter.exists_recentered
#print axioms AnchoredTubeRecenter.exists_recentered
''')
pin(reader)
pin(E / 'environment.json')
save('hashes-before.json', controls)
runs = []

def run(label, source, out=None):
    argv = [str(TOOL), '-DautoImplicit=false', '-DmaxHeartbeats=8000000']
    argv += ['--root=' + str(W / 'sources'), str(source), '-o', str(out)] if out else ['--stdin']
    t = time.monotonic()
    r = subprocess.run(argv, cwd=W / 'sources', env=env,
                       input=None if out else source.read_text(), capture_output=True,
                       text=True, timeout=300)
    output = r.stdout + r.stderr
    log = E / (label + '.log')
    log.write_text(output)
    runs.append({'label': label, 'argv': argv, 'exit_code': r.returncode,
                 'seconds': time.monotonic() - t, 'source_sha256': sha(source),
                 'object_sha256': sha(out) if out and out.exists() else None,
                 'log_sha256': sha(log), 'diagnostic_bytes': len(output.encode()),
                 'warning_headers': len(re.findall(r'\bwarning:', output))})
    save('runs.json', runs)
    print(label, r.returncode, len(output.encode()), round(time.monotonic() - t, 2), flush=True)
    assert r.returncode == 0 and not re.search(r'error:|sorryAx|declaration uses .sorry.', output), output[-18000:]
    return output

out = O / (TARGET + '.olean')
run('fresh-' + TARGET, SOURCE, out)
audit = run('native-all-owned', reader)
actual, decls = {}, []
for line in audit.splitlines():
    if line.startswith('LOAD\t'):
        _, m, p = line.split('\t')
        assert m not in actual
        actual[m] = p
    elif line.startswith('DECL\t'):
        _, m, n, internal, private, axs = line.split('\t')
        decls.append({'module': m, 'name': n, 'internal': internal == 'true',
                      'private': private == 'true', 'axioms': axs})
assert set(actual).issubset(set(bank) | {TARGET}) and TARGET in actual
for m, p in actual.items():
    assert p == str(O / Path(*m.split('.')).with_suffix('.olean'))
    if m in bank:
        assert Path(p).is_symlink() and str(Path(p).resolve(strict=True)) == pairs[m]['physical_object']
    else:
        assert not Path(p).is_symlink()
assert len(set(d['name'] for d in decls)) == len(decls) and decls
assert any(d['name'] == 'AnchoredTubeRecenter.exists_recentered' for d in decls)
for a, p in aliases.items():
    assert Path(a).is_symlink() and str(Path(a).resolve(strict=True)) == p
after = {p: sha(p) for p in controls}
save('hashes-after.json', after)
assert after == controls
save('actual-loader.json', actual)
save('all-owned.json', decls)
fresh = {TARGET: {'source': str(SOURCE), 'source_sha256': sha(SOURCE),
                  'selected_object': str(out), 'physical_object': str(out),
                  'object_sha256': sha(out), 'role': 'fresh author target'}}
save('fresh-source-object-pairs.json', fresh)
actual_pairs = {m: (fresh[m] if m in fresh else pairs[m]) for m in actual}
save('actual-source-object-pairs.json', actual_pairs)
for m, r in actual_pairs.items():
    assert sha(r['source']) == r['source_sha256'], ('lexical source changed', m)
    assert sha(r['selected_object']) == r['object_sha256'], ('loaded main changed', m)
v = {'status': 'AUTHOR_FRESH1_ALL_OWNED_STRICT_STANDARD_THREE_PASS',
     'finished_utc': datetime.now(timezone.utc).isoformat(),
     'fresh_modules': 1, 'all_owned': len(decls),
     'ordinary_public': sum(not d['internal'] and not d['private'] for d in decls),
     'internal_including_private': sum(d['internal'] for d in decls),
     'private': sum(d['private'] for d in decls),
     'all_private_generated_included': True, 'strict_safety': True,
     'standard_three_transitive_axioms_only': True,
     'actual_loader_count': len(actual), 'actual_inherited_imports': len(actual) - 1,
     'available_inherited_pairs': len(bank), 'native_companion_bindings': len(companions),
     'alias_count': len(aliases), 'hash_controls': len(controls), 'hashes_fixed': True,
     'fresh_main_initially_absent': True, 'no_author_or_development_target_fallback': True,
     'lexical_source_main_postcheck_pass': True, 'whole_library_rebuild': False,
     'source_warning_headers': runs[0]['warning_headers'],
     'source_diagnostic_bytes': runs[0]['diagnostic_bytes'],
     'source_sha256': sha(SOURCE), 'object_sha256': sha(out), 'runs': runs}
save('verification.json', v)
print(json.dumps({k: v[k] for k in ['status', 'all_owned', 'actual_loader_count', 'hash_controls', 'source_sha256']}, indent=2), flush=True)
