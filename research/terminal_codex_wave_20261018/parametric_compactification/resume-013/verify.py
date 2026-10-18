"""Independent fresh44 gate. Mechanical infrastructure adapted from this
worker's frozen resume-011 gate and the frozen author's verify_fresh.py.
No imported author/development research object prefix; no prior source edits.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, importlib.util, json, os, re, subprocess, sys, time
sys.dont_write_bytecode = True
R = Path(__file__).resolve().parent
ROOT = R.parents[3]
A = ROOT / 'research/parallel_codex/edwards_kirby_expanded_derived_chart'
PRIOR = A.parent / 'edwards_kirby_derived_handle_pair'
GEO = A.parent / 'edwards_kirby_uniform_handle_step'
PEER = R.parent / 'resume-011'
NATIVE = A.parent / 'edwards_kirby_periodization/integration-relative-foundations'
EV = R / 'evidence'; EV.mkdir(exist_ok=False)
OBJ = R / 'objects'; OBJ.mkdir(exist_ok=False)
assert not list(OBJ.iterdir())
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
rel = lambda p: str(Path(p).relative_to(ROOT))
save = lambda n, v: (EV / n).write_text(json.dumps(v, indent=2, ensure_ascii=False) + '\n')
def progress(m, **kw):
    (R / 'progress.json').write_text(json.dumps(dict(status='in_progress', milestone=m,
        model='gpt-6.1-sol', model_reasoning_effort='max', write_scope='resume-013 only',
        independent_nonauthor_review=True, reviewer_authored_targets=[],
        original_poincare_complete=False, updated_utc=datetime.now(timezone.utc).isoformat(), **kw), indent=2) + '\n')

assert sha(A / 'FINAL_FREEZE.json') == '543efd7c5b6f4aae66f22682a56a7733ff013a569b2572a25083ab3b93db2f50'
assert sha(A / 'evidence/verification.json') == 'd84baa70c9ab1398b1a45991c61176c393a8b3bad63181f5672a03d93a791e1c'
af = json.loads((A / 'SOURCE_FREEZE.json').read_text())
ff = json.loads((A / 'FINAL_FREEZE.json').read_text())
assert ff['proof_bodies_stopped'] and ff['gate_outputs_stopped']
tracked = set()
def checkfreeze(d, f, key):
    for n, v in f[key].items():
        p = d / n
        assert sha(p) == (v['sha256'] if isinstance(v, dict) else v), ('frozen artifact drift', str(d), n)
        tracked.add(p.resolve())
checkfreeze(A, ff, 'files')
peer_receipt = json.loads((PEER / 'root-acceptance.json').read_text())
assert peer_receipt['status'] == 'ROOT_ACCEPTED_ACTUAL_CLOSED_INDEX_TWO_DERIVED_PAIR'
for k, n in [('verification_sha256', 'verification.json'), ('report_sha256', 'REPORT.md'), ('final_freeze_sha256', 'FINAL_FREEZE.json')]:
    assert peer_receipt[k] == sha(PEER / n)
peerfreeze = json.loads((PEER / 'FINAL_FREEZE.json').read_text())
checkfreeze(PEER, peerfreeze, 'artifacts')
oldfreeze = json.loads((PRIOR / 'FINAL_FREEZE.json').read_text())
checkfreeze(PRIOR, oldfreeze, 'files')
initial = json.loads((R / 'initial-source-lock.json').read_text())
assert initial['author_source_freeze_sha256'] == sha(A / 'SOURCE_FREEZE.json')
assert initial['sources'] == af['sources']
cfgpath = A / 'evidence/environment.json'
cfg = json.loads(cfgpath.read_text()); TOOL = Path(cfg['tool']); CWD = Path(cfg['cwd'])
assert TOOL == ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
base = [Path(p) for p in cfg['LEAN_PATH'].split(':') if '/research/' not in p]
assert cfg['LEAN_PATH'].split(':') == [str(A / 'evidence/objects'), *map(str, base)]
assert base and all('/research/' not in str(p) for p in base)
search = list(map(Path, cfg['source_search_paths']))
assert search[:3] == [A, PRIOR, GEO]
sp = importlib.util.spec_from_file_location('parser', ROOT / 'research/build435stable/verify-current.py')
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
resolved = {}; order = []
def resolve(n):
    if n in resolved: return
    frag = Path(*n.split('.')).with_suffix('.lean')
    p = next((d / frag for d in search if (d / frag).is_file()), None)
    assert p, ('source missing', n)
    resolved[n] = p.resolve()
    for d in imports(p): resolve(d)
    order.append(n)
for p in sorted(A.glob('*.lean')): resolve(p.stem)
own = [n for n in order if resolved[n].parent == A]
prior = [n for n in order if resolved[n].parent == PRIOR]
geometry = [n for n in order if resolved[n].parent == GEO]
assert own == af['task_modules'] and prior == af['accepted_prior_modules']
assert geometry == af['uniform_model_modules'] == ['RectangularHandleGeometry']
native_objects = {}
for n in order:
    if n in own + prior + geometry: continue
    frag = Path(*n.split('.')).with_suffix('.olean')
    p = next((d / frag for d in base if (d / frag).is_file()), None)
    if p: native_objects[n] = p.resolve()
fresh = [n for n in order if n not in native_objects]
refs = [n for n in fresh if n not in own + prior + geometry]
assert fresh == af['fresh_modules'] and refs == af['reference_modules']
assert all(not (d / Path(*n.split('.')).with_suffix('.olean')).exists() for n in fresh for d in base)
assert not any('DerivedNeighborhoodRetraction' in n for n in resolved)
peer_sources = json.loads((PEER / 'SOURCE_FREEZE.json').read_text())['sources']
assert set(peer_sources) == set(prior + refs)
for n, d in peer_sources.items():
    assert Path(d['source']) == resolved[n] and d['sha256'] == sha(resolved[n]), ('prior accepted source drift', n)
gf = json.loads((GEO / 'SOURCE_FREEZE.json').read_text())
assert gf['sources']['RectangularHandleGeometry']['sha256'] == sha(resolved['RectangularHandleGeometry']) == 'bb3a08867419d8dd54a044d0874e3e82e6da38eabbcb9d1a9d25ae6583d5b439'
sources = {}
for n in fresh:
    p = resolved[n]
    assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b', parser.without_comments(p.read_text())), n
    assert af['sources'][n]['source'] == rel(p) and af['sources'][n]['sha256'] == sha(p)
    sources[n] = dict(source=str(p), sha256=sha(p), lines=len(p.read_text().splitlines()),
        category='new task source' if n in own else 'previously root-accepted task source, freshly recompiled' if n in prior else 'uniform frozen model, freshly recompiled' if n in geometry else 'previously root-accepted unchanged reference, freshly recompiled')
freeze = dict(task='Independent nonauthor actual all-index expanded derived chart review',
    sources=sources, fresh_modules=fresh, new_task_modules=own, accepted_prior_task_modules=prior,
    accepted_reference_modules=refs, uniform_model_modules=geometry,
    author_final_freeze_sha256=sha(A / 'FINAL_FREEZE.json'), author_verification_sha256=sha(A / 'evidence/verification.json'),
    author_source_freeze_sha256=sha(A / 'SOURCE_FREEZE.json'), author_frozen_artifact_count=len(ff['files']),
    prior011_root_receipt_sha256=sha(PEER / 'root-acceptance.json'),
    uniform15_source_freeze_sha256=sha(GEO / 'SOURCE_FREEZE.json'),
    uniform15_full_consumer_review_claimed=False, reviewer_authored_targets=[],
    model='gpt-6.1-sol', model_reasoning_effort='max', recorded_utc=datetime.now(timezone.utc).isoformat())
(R / 'SOURCE_FREEZE.json').write_text(json.dumps(freeze, indent=2, ensure_ascii=False) + '\n')

receipt = json.loads((NATIVE / 'root-acceptance.json').read_text())
assert receipt['status'] == 'ROOT_ACCEPTED' and receipt['verification_sha256'] == sha(NATIVE / 'verification.json')
ac = json.loads((NATIVE / 'fresh-native-cache-reuse.json').read_text())
ah = json.loads((NATIVE / 'fresh-hashes-before.json').read_text())
author_cache = json.loads((A / 'evidence/cache-reuse.json').read_text())
author_locks = json.loads((A / 'evidence/hashes-after.json').read_text())
cache = {}; links = {}
tracked.update(resolved.values())
print('Checking exact accepted native source/physical-object pairs', len(native_objects), flush=True)
for n, p in native_objects.items():
    assert n in ac and str(resolved[n]) in ah, ('unaccepted native prerequisite', n)
    assert ac[n]['source'] == str(resolved[n]) and Path(ac[n]['object']).resolve() == p, ('accepted physical identity mismatch', n)
    assert sha(p) == ac[n]['sha256'] and sha(resolved[n]) == ah[str(resolved[n])], ('changed accepted source/object', n)
    au = author_cache[n]
    assert au['resolved_path'] == str(p) and au['source'] == rel(resolved[n]) and au['source_sha256'] == sha(resolved[n]) and au['sha256'] == sha(p), ('author final native pair differs', n)
    artifacts = sorted(set([p] + list(p.parent.glob(p.name + '.*')) + list(p.parent.glob(p.stem + '.ir*'))
                           + list(p.parent.glob(p.stem + '.ilean')) + list(p.parent.glob(p.stem + '.trace'))))
    for q in [resolved[n], *artifacts]: assert author_locks[rel(q)] == sha(q), ('author native artifact lock drift', n, str(q))
    tracked.update(q.resolve() for q in artifacts)
    cache[n] = dict(source=rel(resolved[n]), source_sha256=sha(resolved[n]), resolved_path=str(p), sha256=sha(p),
        artifacts=list(map(rel, artifacts)), accepted_exact_source_physical_object_pair=True,
        provenance='Read-only exact root-accepted canonical750 source/object identity; not a fresh rebuild.')
    # Native Lean chooses one DifferentialGeometry package prefix. Bind only
    # the actually imported accepted cache families beside the six fresh refs.
    if n.startswith('DifferentialGeometry.'):
        q = OBJ / Path(*n.split('.')).with_suffix('.olean'); q.parent.mkdir(parents=True, exist_ok=True)
        for a in artifacts:
            target = q.parent / a.name
            if a.name.startswith(p.stem) and not target.exists():
                target.symlink_to(a); links[str(target.relative_to(R))] = dict(target=str(a), sha256=sha(a))
save('cache-reuse.json', cache); save('namespace-overlay.json', links)
save('prerequisite-provenance.json', dict(root_native_receipt=rel(NATIVE / 'root-acceptance.json'),
    root_native_receipt_sha256=sha(NATIVE / 'root-acceptance.json'), accepted_native_pair_count=len(cache),
    old_native_rebuilt=False, research_cache_reuse_count=0,
    prior011_root_receipt=peer_receipt, prior_twenty_source_hashes_exact=True,
    prior011_frozen_artifacts_checked=len(peerfreeze['artifacts']),
    old_author_frozen_artifacts_checked=len(oldfreeze['files']),
    uniform_model_author_frozen_source_hash_exact=True, uniform_other_fourteen_modules_imported=False))
E = os.environ.copy(); E.pop('LEAN_SYSROOT', None); E.pop('LEAN_SRC_PATH', None)
E['LEAN_PATH'] = ':'.join([str(OBJ), *map(str, base)])
save('environment.json', dict(tool=str(TOOL), cwd=str(CWD), LEAN_PATH=E['LEAN_PATH'],
    source_search_paths=list(map(str, search)), objects_initially_empty=True,
    development_objects_excluded=True, all_research_target_fallbacks_excluded=True,
    source_categories=dict(new=len(own), accepted_prior_task=len(prior), accepted_references=len(refs), frozen_model=len(geometry))))
save('real-headers.json', {n: rel(p) for n, p in resolved.items()}); save('build-order.json', fresh)
loader = '''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
'''
external = sorted({d for n in fresh for d in imports(resolved[n]) if d not in fresh})
prior_input = EV / 'prior-loader.input'
prior_input.write_text(''.join('import ' + n + '\n' for n in external) + loader)
names = '#[' + ', '.join('`' + n for n in fresh) + ']'
audit_input = EV / 'all-owned.input'
audit_input.write_text(''.join('import ' + n + '\n' for n in own) + loader + '''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := ''' + names + '''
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
tracked.update([Path(__file__).resolve(), R / 'SOURCE_FREEZE.json', R / 'initial-source-lock.json',
    A / 'FINAL_FREEZE.json', A / 'SOURCE_FREEZE.json', cfgpath, TOOL, EV / 'environment.json', prior_input, audit_input,
    ROOT / 'research/build435stable/verify-current.py', PEER / 'root-acceptance.json', PEER / 'verification.json',
    PEER / 'SOURCE_FREEZE.json', PEER / 'FINAL_FREEZE.json', PRIOR / 'FINAL_FREEZE.json',
    NATIVE / 'root-acceptance.json', NATIVE / 'verification.json', NATIVE / 'fresh-native-cache-reuse.json', NATIVE / 'fresh-hashes-before.json',
    GEO / 'SOURCE_FREEZE.json', GEO / 'FINAL_FREEZE.json', GEO / 'evidence/verification.json',
    ROOT / 'stable435/differential-geometry/DifferentialGeometry/Topology/Homeomorph/RadialCompactification.lean',
    ROOT / 'research/parallel_codex/open_smoothing_source/sources/edwards_kirby_1971_powell.pdf',
    ROOT / 'research/parallel_codex/edwards_kirby_periodization/next-global-consumer-review/ek-p71.png',
    ROOT / 'research/parallel_codex/edwards_kirby_periodization/next-global-consumer-review/ek-p72.png'])
for d in [ROOT / 'stable435/formal', ROOT / 'stable435/differential-geometry'] + list((ROOT / 'stable435/formal/.lake/packages').iterdir()):
    if d.is_dir():
        for n in ['lakefile.toml', 'lakefile.lean', 'lake-manifest.json', 'lean-toolchain']:
            if (d / n).is_file(): tracked.add((d / n).resolve())
hashes = lambda: {rel(p): sha(p) for p in sorted(tracked)}
print('Hashing before locks', len(tracked), flush=True)
before = hashes(); save('hashes-before.json', before)
progress('frozen44_exact_native_pairs_locked_fresh_gate_running', new_sources=len(own),
    accepted_old_sources=len(prior) + len(refs), frozen_model_sources=len(geometry), tracked_hash_count=len(before))
runs = []
def run(stage, p, output=None):
    cmd = [str(TOOL), '-DautoImplicit=false', '-DmaxHeartbeats=8000000']
    if output:
        assert not output.exists() and not output.is_symlink()
        cmd += ['--root=' + str(next(d for d in search if p.is_relative_to(d))), str(p), '-o', str(output)]
        data = None
    else: cmd += ['--stdin']; data = p.read_text()
    t = time.monotonic(); proc = subprocess.run(cmd, input=data, cwd=CWD, env=E, capture_output=True, text=True)
    log = proc.stdout + proc.stderr; (EV / (stage + '.log')).write_text(log)
    row = dict(stage=stage, command=cmd, exit_code=proc.returncode, warnings=log.count('warning:'),
               output_bytes=len(log.encode()), seconds=time.monotonic() - t)
    if output: row.update(source_sha256=sha(p), output=str(output), output_initially_absent=True,
        object_sha256=sha(output) if proc.returncode == 0 else None)
    else: row.update(input_sha256=sha(p), reader_emits_no_object=True)
    runs.append(row); save('runs.json', runs); print(stage, proc.returncode, len(log.encode()), flush=True)
    assert proc.returncode == 0 and row['warnings'] == 0 and 'error:' not in log, (stage, log[-20000:])
    if output: assert not log, (stage, log)
    return log
def loadrecords(log):
    result = {}
    for line in log.splitlines():
        if line.startswith('LOAD\t'):
            _, n, p = line.split('\t'); assert n not in result
            result[n] = dict(selected_path=p, resolved_path=str(Path(p).resolve()), sha256=sha(p))
    return result
old = loadrecords(run('prior-loader', prior_input)); assert set(old) == set(native_objects)
for n, d in old.items(): assert Path(d['resolved_path']) == native_objects[n] and d['sha256'] == cache[n]['sha256']
save('prior-loader.json', old)
for n in fresh:
    out = OBJ / Path(*n.split('.')).with_suffix('.olean'); out.parent.mkdir(parents=True, exist_ok=True)
    run('compile-' + n, resolved[n], out)
    progress('fresh_whole_source_compiled', last_compiled_module=n,
        compiled_source_count=sum('output' in x for x in runs))
log = run('all-owned', audit_input); loaded = loadrecords(log)
assert set(loaded) == set(resolved)
for n, d in loaded.items():
    if n in fresh:
        target = OBJ / Path(*n.split('.')).with_suffix('.olean')
        assert Path(d['selected_path']) == target and not target.is_symlink(), ('target fallback', n)
    else: assert d == old[n], ('changed old loader', n)
decl = []; owners = {}
for line in log.splitlines():
    if line.startswith('DECL\t'):
        _, m, n, i, pr, a = line.split('\t')
        axes = [x.strip() for x in a.strip('[]').split(',') if x.strip()]
        assert set(axes) <= {'propext', 'Classical.choice', 'Quot.sound'}
        decl.append(dict(module=m, name=n, internal=i == 'true', private=pr == 'true', axioms=axes))
    elif line.startswith('OWNER\t'):
        _, m, c = line.split('\t'); owners[m] = int(c)
assert set(owners) == set(fresh) and decl and len(decl) == len({d['name'] for d in decl})
assert all(sum(d['module'] == n for d in decl) == owners[n] for n in fresh)
save('actual-loader.json', loaded); save('compiled-declarations.json', decl); save('compiled-owner-counts.json', owners)
pub = [d for d in decl if not (d['internal'] or d['private'])]; save('public-declarations.json', pub)
(R / 'ALL_OWNED_DECLARATIONS.tsv').write_text('module\tname\tinternal\tprivate\taxioms\n' + ''.join(
    '\t'.join([d['module'], d['name'], str(d['internal']), str(d['private']), ','.join(d['axioms'])]) + '\n' for d in decl))
after = hashes(); save('hashes-after.json', after); assert before == after
version = subprocess.check_output([str(TOOL), '--version'], text=True).strip()
assert version == 'Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
v = dict(status='NATIVE_PASS_SEMANTIC_REVIEW_IN_PROGRESS', independent_nonauthor_review=True,
    reviewer_authored_targets=[], model='gpt-6.1-sol', model_reasoning_effort='max', toolchain=version,
    fresh_source_count=len(fresh), fresh_new_task_source_count=len(own),
    fresh_prior_accepted_task_source_count=len(prior), fresh_prior_reference_source_count=len(refs),
    fresh_uniform_model_source_count=len(geometry), fresh_modules=fresh,
    all_compiled_declaration_count=len(decl), public_count=len(pub), internal_count=sum(d['internal'] for d in decl),
    private_count=sum(d['private'] for d in decl), new_task_all_compiled_count=sum(d['module'] in own for d in decl),
    prior_task_all_compiled_count=sum(d['module'] in prior for d in decl),
    prior_reference_all_compiled_count=sum(d['module'] in refs for d in decl),
    uniform_model_all_compiled_count=sum(d['module'] in geometry for d in decl), compiled_counts=owners,
    axioms=sorted({a for d in decl for a in d['axioms']}), all_public_private_generated_owned_checked=True,
    native_setExporting_false=True, own_axiom_unsafe_partial_implemented_by_rejected=True,
    whole_fresh_sources_zero_diagnostics=True, actual_header_count=len(loaded), reused_native_count=len(old),
    reused_native_exact_accepted_source_physical_object_count=len(cache), research_cache_reuse_count=0,
    all_research_target_fallbacks_excluded=True, actual_fresh_loader_all_modules_verified=True,
    hashes_unchanged=True, tracked_hash_count=len(before), namespace_overlay_link_count=len(links),
    author_final_freeze_sha256=sha(A / 'FINAL_FREEZE.json'), author_verification_sha256=sha(A / 'evidence/verification.json'),
    all_old_native_rebuilt=False, default_Lake_build_performed=False, canonical_integration_performed=False,
    original_poincare_complete=False, write_scope='resume-013 only', runs=runs,
    recorded_utc=datetime.now(timezone.utc).isoformat())
save('native-verification.json', v)
progress('fresh44_all_owned_native_pass_semantic_review_continues', all_owned=len(decl),
    new_owned=v['new_task_all_compiled_count'], actual_loader_count=len(loaded), tracked_hash_count=len(before))
print('INDEPENDENT NATIVE PASS', len(fresh), len(decl), len(loaded), len(before), flush=True)
