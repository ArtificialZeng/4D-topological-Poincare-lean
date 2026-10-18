"""Fresh whole-source author gate for open-subset identity extension.

Mechanical loader/cache/audit infrastructure is adapted from this worker's
root-accepted resume-013 runner. Only the one new mathematical module is
compiled; all imported native pairs are checked against the read-only accepted
canonical750 receipt. Audit readers use stdin and emit no object.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, importlib.util, json, os, re, subprocess, sys, time
sys.dont_write_bytecode = True
R = Path(__file__).resolve().parent
ROOT = R.parents[3]
NATIVE = ROOT / 'research/parallel_codex/edwards_kirby_periodization/integration-relative-foundations'
PEER = R.parent / 'resume-013'
EV = R / 'evidence'; EV.mkdir(exist_ok=False)
OBJ = R / 'objects'; OBJ.mkdir(exist_ok=False)
assert not list(OBJ.iterdir())
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
rel = lambda p: str(Path(p).relative_to(ROOT))
save = lambda n, v: (EV / n).write_text(json.dumps(v, indent=2, ensure_ascii=False) + '\n')
def progress(m, **kw):
    (R / 'progress.json').write_text(json.dumps(dict(status='in_progress', milestone=m,
        model='gpt-6.1-sol', model_reasoning_effort='max', write_scope='resume-014 only',
        authorship='new proof author; independent root review pending',
        original_poincare_complete=False, updated_utc=datetime.now(timezone.utc).isoformat(), **kw), indent=2) + '\n')

receipt = json.loads((NATIVE / 'root-acceptance.json').read_text())
assert receipt['status'] == 'ROOT_ACCEPTED'
assert receipt['verification_sha256'] == sha(NATIVE / 'verification.json')
prior = json.loads((PEER / 'root-acceptance.json').read_text())
assert prior['status'] == 'ROOT_ACCEPTED' and prior['final_freeze_sha256'] == sha(PEER / 'FINAL_FREEZE.json')
pf = json.loads((PEER / 'FINAL_FREEZE.json').read_text())
for n in ['evidence/environment.json', 'verify.py']:
    assert pf['artifacts'][n]['sha256'] == sha(PEER / n)
cfgpath = NATIVE / 'fresh-environment.json'
cfg = json.loads(cfgpath.read_text())
TOOL = Path(cfg['tool']); CWD = Path(cfg['cwd'])
assert TOOL == ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
assert CWD == ROOT / 'stable435/formal'
base = [Path(p) for p in cfg['LEAN_PATH'].split(':') if '/research/' not in p]
assert base and all('/research/' not in str(p) for p in base)
pcfg = json.loads((PEER / 'evidence/environment.json').read_text())
search = [R] + [Path(p) for p in pcfg['source_search_paths'] if '/research/' not in p]
parserpath = ROOT / 'research/build435stable/verify-current.py'
sp = importlib.util.spec_from_file_location('source_comment_parser', parserpath)
parser = importlib.util.module_from_spec(sp); sp.loader.exec_module(parser)
def imports(p):
    out = []; pre = False
    for line in parser.without_comments(p.read_text()).splitlines():
        line = line.strip()
        if not line or line == 'module': continue
        if line == 'prelude': pre = True; continue
        m = re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)', line)
        if not m: break
        out.extend(m[1].split())
    if not pre and 'Init' not in out: out.insert(0, 'Init')
    return out
resolved = {}; order = []; headers = {}
def resolve(n):
    if n in resolved: return
    frag = Path(*n.split('.')).with_suffix('.lean')
    p = next((d / frag for d in search if (d / frag).is_file()), None)
    assert p, ('missing source', n)
    resolved[n] = p.resolve(); headers[n] = imports(p)
    for d in headers[n]: resolve(d)
    order.append(n)
own = ['OpenSubsetIdentityExtension']
for n in own + ['Lean']: resolve(n)
native = {}
for n in order:
    if n in own: continue
    frag = Path(*n.split('.')).with_suffix('.olean')
    p = next((d / frag for d in base if (d / frag).is_file()), None)
    assert p, ('missing native object, not silently rebuilding', n)
    native[n] = p.resolve()
for n in own:
    assert all(not (d / Path(*n.split('.')).with_suffix('.olean')).exists() for d in base)
    assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b', parser.without_comments(resolved[n].read_text()))
sources = {n: dict(source=str(resolved[n]), sha256=sha(resolved[n]), lines=len(resolved[n].read_text().splitlines())) for n in own}
freeze = dict(status='AUTHOR_SOURCE_FROZEN_PENDING_INDEPENDENT_REVIEW', sources=sources,
    fresh_modules=own, direct_imports=headers[own[0]], source_bodies_stopped=True,
    model='gpt-6.1-sol', model_reasoning_effort='max', write_scope='resume-014 only',
    original_poincare_complete=False, recorded_utc=datetime.now(timezone.utc).isoformat())
(R / 'SOURCE_FREEZE.json').write_text(json.dumps(freeze, indent=2) + '\n')
(R / 'source-sha256.txt').write_text(''.join(d['sha256'] + '  ' + n + '.lean\n' for n, d in sources.items()))
tracked = set(resolved.values())
ac = json.loads((NATIVE / 'fresh-native-cache-reuse.json').read_text())
ah = json.loads((NATIVE / 'fresh-hashes-before.json').read_text())
cache = {}
print('Checking exact accepted native source/physical-object pairs', len(native), flush=True)
for n, p in native.items():
    assert n in ac and str(resolved[n]) in ah, ('unaccepted native pair', n)
    assert ac[n]['source'] == str(resolved[n]) and Path(ac[n]['object']).resolve() == p, ('physical identity differs', n)
    assert ac[n]['sha256'] == sha(p) and ah[str(resolved[n])] == sha(resolved[n]), ('accepted pair drift', n)
    artifacts = sorted(set([p] + list(p.parent.glob(p.name + '.*')) + list(p.parent.glob(p.stem + '.ir*'))
        + list(p.parent.glob(p.stem + '.ilean')) + list(p.parent.glob(p.stem + '.trace'))))
    tracked.update(q.resolve() for q in artifacts)
    cache[n] = dict(source=rel(resolved[n]), source_sha256=sha(resolved[n]), selected_path=str(p),
        sha256=sha(p), artifacts=list(map(rel, artifacts)), accepted_exact_source_physical_object_pair=True,
        provenance='Read-only native accepted canonical750 cache; not freshly rebuilt or recensused.')
save('cache-reuse.json', cache)
E = os.environ.copy(); E.pop('LEAN_SYSROOT', None); E.pop('LEAN_SRC_PATH', None)
E['LEAN_PATH'] = ':'.join([str(OBJ), *map(str, base)])
save('environment.json', dict(tool=str(TOOL), cwd=str(CWD), LEAN_PATH=E['LEAN_PATH'],
    source_search_paths=list(map(str, search)), objects_initially_empty=True,
    development_objects_excluded=True, all_other_research_prefixes_excluded=True,
    no_new_target_native_fallback=True))
save('real-headers.json', {n: dict(source=rel(resolved[n]), imports=headers[n]) for n in order})
save('build-order.json', own)
loader = '''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
'''
external = sorted(set(headers[own[0]] + ['Lean']))
prior_input = EV / 'prior-loader.input'
prior_input.write_text(''.join('import ' + n + '\n' for n in external) + loader)
audit_input = EV / 'all-owned.input'
audit_input.write_text('import OpenSubsetIdentityExtension\nimport Lean\n' + loader + '''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`OpenSubsetIdentityExtension]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Array Nat := targets.map (fun _ => 0)
  for (n, ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if let some j := targets.idxOf? m then
        if ci.isAxiom then throwError "Own axiom {n}"
        if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then throwError "implemented_by {n}"
        let axs ← collectAxioms n
        unless axs.all (allowed.contains ·) do throwError "Disallowed axioms {n}: {axs}"
        counts := counts.modify j (· + 1)
        liftIO <| IO.println s!"DECL\t{m}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
  for j in [:targets.size] do
    liftIO <| IO.println s!"OWNER\t{targets[j]!}\t{counts[j]!}"
''')
signature_input = EV / 'signatures.input'
signature_input.write_text('import OpenSubsetIdentityExtension\n' + '\n'.join('#check @OpenSubsetHomeomorph.' + n for n in [
    'identityExtension', 'continuous_identityExtension', 'continuous_identityExtension_symm',
    'identityExtension_apply_mem', 'identityExtension_symm_apply_mem', 'identityExtension_fix',
    'identityExtension_eq_refl', 'exists_identityExtension']) + '\n')
tracked.update([Path(__file__).resolve(), parserpath, R / 'SOURCE_FREEZE.json', R / 'source-sha256.txt',
    cfgpath, TOOL, EV / 'environment.json', prior_input, audit_input, signature_input,
    NATIVE / 'root-acceptance.json', NATIVE / 'verification.json', NATIVE / 'fresh-native-cache-reuse.json', NATIVE / 'fresh-hashes-before.json',
    PEER / 'root-acceptance.json', PEER / 'FINAL_FREEZE.json', PEER / 'evidence/environment.json', PEER / 'verify.py'])
for d in [ROOT / 'stable435/formal', ROOT / 'stable435/differential-geometry'] + list((ROOT / 'stable435/formal/.lake/packages').iterdir()):
    if d.is_dir():
        for n in ['lakefile.toml', 'lakefile.lean', 'lake-manifest.json', 'lean-toolchain']:
            if (d / n).is_file(): tracked.add((d / n).resolve())
hashes = lambda: {rel(p): sha(p) for p in sorted(tracked)}
print('Hashing before locks', len(tracked), flush=True)
before = hashes(); save('hashes-before.json', before)
progress('source_frozen_exact_native_pairs_locked_fresh_gate_running', native_pair_count=len(native), tracked_hash_count=len(before))
runs = []
def run(stage, p, output=None):
    cmd = [str(TOOL), '-DautoImplicit=false', '-DmaxHeartbeats=8000000']
    if output:
        assert not output.exists() and not output.is_symlink()
        cmd += ['--root=' + str(R), str(p), '-o', str(output)]; data = None
    else: cmd += ['--stdin']; data = p.read_text()
    t = time.monotonic(); proc = subprocess.run(cmd, input=data, cwd=CWD, env=E, capture_output=True, text=True)
    log = proc.stdout + proc.stderr; (EV / (stage + '.log')).write_text(log)
    row = dict(stage=stage, command=cmd, exit_code=proc.returncode, warnings=log.count('warning:'), output_bytes=len(log.encode()), seconds=time.monotonic() - t)
    if output: row.update(source_sha256=sha(p), output=str(output), output_initially_absent=True, object_sha256=sha(output) if proc.returncode == 0 else None)
    else: row.update(input_sha256=sha(p), reader_emits_no_object=True)
    runs.append(row); save('runs.json', runs); print(stage, proc.returncode, len(log.encode()), flush=True)
    assert proc.returncode == 0 and row['warnings'] == 0 and 'error:' not in log, (stage, log[-20000:])
    if output: assert not log, (stage, log)
    return log
def loads(log):
    result = {}
    for line in log.splitlines():
        if line.startswith('LOAD\t'):
            _, n, p = line.split('\t'); assert n not in result
            result[n] = dict(selected_path=p, resolved_path=str(Path(p).resolve()), sha256=sha(p))
    return result
old = loads(run('prior-loader', prior_input)); assert set(old) == set(native)
for n, d in old.items(): assert Path(d['resolved_path']) == native[n] and d['sha256'] == cache[n]['sha256']
save('prior-loader.json', old)
for n in own:
    run('compile-' + n, resolved[n], OBJ / (n + '.olean'))
progress('fresh_whole_source_compiled_strict_native_census_running')
log = run('all-owned', audit_input); loaded = loads(log)
assert set(loaded) == set(resolved)
for n, d in loaded.items():
    if n in own:
        assert Path(d['selected_path']) == OBJ / (n + '.olean') and not Path(d['selected_path']).is_symlink(), ('target fallback', n)
    else: assert d == old[n], ('old loader changed', n)
decl = []; owners = {}
for line in log.splitlines():
    if line.startswith('DECL\t'):
        _, m, n, i, pr, a = line.split('\t'); axes = [x.strip() for x in a.strip('[]').split(',') if x.strip()]
        assert set(axes) <= {'propext', 'Classical.choice', 'Quot.sound'}
        decl.append(dict(module=m, name=n, internal=i == 'true', private=pr == 'true', axioms=axes))
    elif line.startswith('OWNER\t'):
        _, m, c = line.split('\t'); owners[m] = int(c)
assert set(owners) == set(own) and decl and len(decl) == len({d['name'] for d in decl})
assert all(sum(d['module'] == n for d in decl) == owners[n] for n in own)
save('actual-loader.json', loaded); save('compiled-declarations.json', decl); save('compiled-owner-counts.json', owners)
public = [d for d in decl if not (d['internal'] or d['private'])]; save('public-declarations.json', public)
(R / 'ALL_OWNED_DECLARATIONS.tsv').write_text('module\tname\tinternal\tprivate\taxioms\n' + ''.join(
    '\t'.join([d['module'], d['name'], str(d['internal']), str(d['private']), ','.join(d['axioms'])]) + '\n' for d in decl))
run('signatures', signature_input)
after = hashes(); save('hashes-after.json', after); assert before == after
version = subprocess.check_output([str(TOOL), '--version'], text=True).strip()
assert version == 'Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
save('native-verification.json', dict(status='AUTHOR_NATIVE_PASS_PENDING_FINAL_HANDOFF_AND_INDEPENDENT_REVIEW',
    model='gpt-6.1-sol', model_reasoning_effort='max', toolchain=version,
    fresh_source_count=len(own), fresh_modules=own, sources=sources,
    all_compiled_declaration_count=len(decl), public_count=len(public), internal_count=sum(d['internal'] for d in decl), private_count=sum(d['private'] for d in decl), compiled_counts=owners,
    axioms=sorted({a for d in decl for a in d['axioms']}), all_public_private_generated_owned_checked=True,
    native_setExporting_false=True, own_axiom_unsafe_partial_implemented_by_rejected=True,
    whole_fresh_source_zero_diagnostics=True, actual_header_count=len(loaded), reused_native_count=len(old),
    reused_native_exact_accepted_source_physical_object_count=len(cache), research_cache_reuse_count=0,
    new_target_fallback_excluded=True, actual_fresh_loader_verified=True, hashes_unchanged=True, tracked_hash_count=len(before),
    all_old_native_rebuilt=False, old_native_full_recensus_performed=False,
    audit_infrastructure_provenance='Mechanical adaptation of frozen root-accepted resume-013 verify.py and source-comment parser; mathematical proof is new author work.',
    stdin_audit_readers_emit_no_object=True, default_Lake_build_performed=False, canonical_integration_performed=False,
    original_poincare_complete=False, independent_review_performed=False, write_scope='resume-014 only',
    recorded_utc=datetime.now(timezone.utc).isoformat(), runs=runs))
progress('fresh_whole_source_all_owned_std3_pass_final_handoff_pending', all_owned=len(decl), actual_loader_count=len(loaded), tracked_hash_count=len(before))
print('AUTHOR NATIVE PASS', len(own), len(decl), len(loaded), len(before), flush=True)
