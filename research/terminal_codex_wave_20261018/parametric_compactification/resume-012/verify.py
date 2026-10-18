"""Independent whole-source gate for the frozen bounded native rounding node.

Mechanical parsing/build/audit infrastructure follows this worker's frozen
resume-011 runner and the author's verify007.py. All writes stay in resume-012.
The mathematical review is independent; no author target objects may load.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, os, re, subprocess, time

R = Path(__file__).resolve().parent
ROOT = R.parents[3]
A = ROOT / 'research/terminal_codex_wave_20261018/proper_joint_handles/resume-007'
PEER = ROOT / 'research/terminal_codex_wave_20261018/proper_flow_review/resume-002'
PRIOR = PEER.parent
EV = R / 'evidence'
OBJ = R / 'objects'
EV.mkdir(exist_ok=False)
OBJ.mkdir(exist_ok=False)
assert not list(OBJ.iterdir())
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
save = lambda n, x: (EV / n).write_text(json.dumps(x, indent=2, ensure_ascii=False) + '\n')
def progress(m, **kw):
    (R / 'progress.json').write_text(json.dumps(dict(
        status='in_progress', milestone=m, model='gpt-6.1-sol',
        model_reasoning_effort='max', independent_nonauthor_review=True,
        reviewer_authored_targets=[], write_scope='resume-012 only',
        original_upper_sublevel_crossing_proved=False,
        original_poincare_theorem_complete=False,
        updated_utc=datetime.now(timezone.utc).isoformat(), **kw), indent=2) + '\n')

freeze = json.loads((R / 'SOURCE_FREEZE.json').read_text())
assert sha(A / 'final-freeze.json') == freeze['author_final_freeze_sha256']
assert sha(A / 'verification.json') == freeze['author_verification_sha256']
for n, h in freeze['author_frozen_artifacts'].items():
    assert sha(A / n) == h, ('frozen author artifact drift', n)
cfg = json.loads((A / 'environment.json').read_text())
pcfg = json.loads((PEER / 'evidence/environment.json').read_text())
TOOL, CWD = Path(cfg['tool']), Path(cfg['cwd'])
assert str(TOOL) == str(ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean')
version = subprocess.check_output([str(TOOL), '--version'], text=True).strip()
assert version == 'Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
math = json.loads((A / 'source-order.json').read_text())
aux = ['NativeAttachmentAxiomAudit', 'NativeAttachmentAuditCheck']
own = math + aux
assert {p.name for p in A.glob('*.lean')} == {n + '.lean' for n in own}
assert json.loads((A / 'reference-order.json').read_text()) == []

receipts = {}
accepted_files = set()
for d, expected_status in [
    (PEER, 'ROOT_ACCEPTED_BOUNDED_NATIVE_ENTIRE_REGULAR_SLAB_PRODUCT'),
    (PRIOR, 'ROOT_ACCEPTED_BOUNDED_NATIVE_FULL_W_FLOW_AND_COMPLETENESS'),
]:
    receipt = json.loads((d / 'root-acceptance.json').read_text())
    assert receipt['status'] == expected_status
    for key, file in [('verification_sha256', 'verification.json'),
                      ('report_sha256', 'REPORT.md'),
                      ('final_freeze_sha256', 'FINAL_FREEZE.json')]:
        assert receipt[key] == sha(d / file), ('accepted receipt drift', str(d), file)
    ff = json.loads((d / 'FINAL_FREEZE.json').read_text())
    for p, v in ff['frozen_files'].items():
        assert sha(d / p) == v['sha256'], ('accepted frozen artifact drift', str(d), p)
        accepted_files.add((d / p).resolve())
    accepted_files.update((d / p).resolve() for p in ['root-acceptance.json', 'FINAL_FREEZE.json'])
    receipts[str(d)] = dict(receipt=receipt, receipt_sha256=sha(d / 'root-acceptance.json'),
                            frozen_regular_artifacts_verified=len(ff['frozen_files']))

base = list(map(Path, pcfg['LEAN_PATH'].split(':')))
assert base[0] == PEER / 'objects' and base[1] == PRIOR / 'objects'
for b in base:
    assert not b.is_relative_to(A)
    assert not any(b.is_relative_to(A.parent / ('resume-' + i)) for i in ['003', '004', '005', '006', '008'])
    assert all(not (b / (n + '.olean')).exists() for n in own), ('target fallback', str(b))
search = list(map(Path, cfg['source_search_paths']))
assert search[0] == A
assert not any('proper_joint_handles/resume-008' in str(p) for p in search + base)

def clean(s):
    out = []; i = 0; depth = 0
    while i < len(s):
        if s.startswith('/-', i): depth += 1; i += 2
        elif depth and s.startswith('-/', i): depth -= 1; i += 2
        elif depth: i += 1
        elif s.startswith('--', i):
            j = s.find('\n', i); i = len(s) if j < 0 else j; out.append('\n')
        else: out.append(s[i]); i += 1
    return ''.join(out)
def imports(p):
    out = []; prelude = False
    for line in clean(p.read_text()).splitlines():
        line = line.strip()
        if not line or line == 'module': continue
        if line == 'prelude': prelude = True; continue
        m = re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)', line)
        if not m: break
        out.extend(m[1].split())
    if not prelude and 'Init' not in out: out.insert(0, 'Init')
    return out
resolved = {}
def visit(n):
    if n in resolved: return
    frag = Path(*n.split('.')).with_suffix('.lean')
    p = next((b / frag for b in search if (b / frag).is_file()), None)
    assert p, ('missing source', n)
    resolved[n] = p.resolve()
    for d in imports(p): visit(d)
for n in own: visit(n)
assert {n for n, p in resolved.items() if p.parent == A} == set(own)
assert not any('proper_joint_handles/resume-008' in str(p) for p in resolved.values())
for n in own:
    p = resolved[n]
    assert sha(p) == freeze['sources'][p.name]
    assert not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b', clean(p.read_text())), n

peer_loader_path = PEER / 'evidence/actual-loader-provenance.json'
peer_loader = json.loads(peer_loader_path.read_text())
peer_locks = json.loads((PEER / 'evidence/hashes-after.json').read_text())
author_prov = json.loads((A / 'evidence/import-provenance.json').read_text())
author_locks = json.loads((A / 'evidence/hashes-after.json').read_text())
cache = {}; tracked = set(resolved.values()) | accepted_files
physical_differences = []
additional_build_metadata = []
for n, p in sorted(resolved.items()):
    if n in own: continue
    frag = Path(*n.split('.')).with_suffix('.olean')
    q = next((b / frag for b in base if (b / frag).is_file()), None)
    assert q, ('missing native prerequisite; no new reference rebuild authorized', n)
    physical = q.resolve(); sh = sha(p); oh = sha(physical)
    old = peer_loader[n]
    assert old['source'] == str(p) and old['source_sha256'] == sh, ('accepted source drift', n)
    assert Path(old['physical_object']) == physical and old['sha256'] == oh, ('accepted object drift', n)
    author = author_prov[n]
    assert author['source'] == str(p) and author['source_sha256'] == sh and author['object_sha256'] == oh, ('author source/object byte mismatch', n)
    if author['physical_object'] != str(physical):
        physical_differences.append(dict(module=n, author_physical=author['physical_object'],
                                         accepted_independent_physical=str(physical), bytes_identical=True))
    artifacts = sorted(set([physical] + list(physical.parent.glob(physical.name + '.*'))
                           + list(physical.parent.glob(physical.stem + '.ir*'))
                           + list(physical.parent.glob(physical.stem + '.ilean'))
                           + list(physical.parent.glob(physical.stem + '.trace'))))
    for artifact in artifacts:
        if str(artifact) not in peer_locks and artifact not in accepted_files:
            assert artifact.suffix == '.trace', ('native proof artifact lacks accepted receipt', n, str(artifact))
            additional_build_metadata.append(str(artifact))
        if str(artifact) in peer_locks:
            assert sha(artifact) == peer_locks[str(artifact)], ('accepted sidecar drift', str(artifact))
        tracked.add(artifact)
    assert str(p) in peer_locks and peer_locks[str(p)] == sh, ('accepted source lock missing', n)
    cache[n] = dict(source=str(p), source_sha256=sh, selected_path=str(q),
                    physical_object=str(physical), sha256=oh,
                    artifacts=list(map(str, artifacts)),
                    accepted_exact_source_physical_object_pair=True,
                    author_source_and_object_bytes_identical=True)
assert set(cache) == set(author_prov)
save('cache-reuse.json', cache)
save('accepted-prerequisites.json', dict(receipts=receipts,
     reused_pair_count=len(cache), author_and_accepted_object_path_differences=physical_differences,
     additionally_locked_trace_metadata_without_prior_proof_receipt=additional_build_metadata,
     trace_metadata_used_as_proof_evidence=False,
     new_reference_rebuilds=[], no_author003_004_005_006_007_008_objects=True))
save('real-headers.json', {n: str(p) for n, p in resolved.items()})
save('build-order.json', own)
E = os.environ.copy(); E.pop('LEAN_SYSROOT', None); E.pop('LEAN_SRC_PATH', None)
E['LEAN_PATH'] = ':'.join(map(str, [OBJ] + base))
save('environment.json', dict(tool=str(TOOL), cwd=str(CWD), LEAN_PATH=E['LEAN_PATH'],
     source_search_paths=list(map(str, search)), objects_initially_empty=True,
     target_fallbacks=[], fresh_reference_sources=[],
     preferred_accepted006_prefix=str(PEER / 'objects'), preferred_accepted005_prefix=str(PRIOR / 'objects')))

loader = '''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
'''
external = sorted({d for n in own for d in imports(resolved[n]) if d not in own})
prior_input = EV / 'prior-loader.input'
prior_input.write_text(''.join('import ' + n + '\n' for n in external) + loader)
names = '#[' + ', '.join('`' + n for n in own) + ']'
audit_input = EV / 'all-owned.input'
audit_input.write_text('import NativeAttachmentAuditCheck\n' + loader + '''open Lean Elab Command in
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
tracked.update([Path(__file__).resolve(), R / 'SOURCE_FREEZE.json', TOOL, prior_input, audit_input,
                EV / 'environment.json', peer_loader_path, PEER / 'evidence/hashes-after.json',
                A / 'final-freeze.json', A / 'verification.json'])
tracked.update(A / p for p in freeze['author_frozen_artifacts'])
tracked.update(ROOT / p for p in ['stable435/formal/lean-toolchain', 'stable435/formal/lake-manifest.json'])
for d in [ROOT / 'stable435/formal', ROOT / 'stable435/differential-geometry'] + list((ROOT / 'stable435/formal/.lake/packages').iterdir()):
    if d.is_dir():
        for fn in ['lakefile.lean', 'lakefile.toml', 'lake-manifest.json', 'lean-toolchain']:
            if (d / fn).is_file(): tracked.add((d / fn).resolve())
for p in list(tracked):
    if str(p) in author_locks: assert sha(p) == author_locks[str(p)], ('frozen author lock drift', str(p))
hashes = lambda: {str(p): sha(p) for p in sorted(tracked)}
print('Hashing before locks', len(tracked), flush=True)
before = hashes(); save('hashes-before.json', before)
progress('sources_read_exact_accepted_prerequisites_locked_fresh_gate_running',
         source_count=len(own), reused_native_pairs=len(cache), tracked_hash_count=len(before))
runs = []
def run(stage, p, output=None):
    cmd = [str(TOOL), '-DautoImplicit=false', '-DmaxHeartbeats=8000000']
    if output:
        assert not output.exists() and not output.is_symlink()
        cmd += ['--root=' + str(A), str(p), '-o', str(output)]
        data = None
    else:
        cmd += ['--stdin']; data = p.read_text()
    t = time.monotonic(); res = subprocess.run(cmd, input=data, cwd=CWD, env=E, capture_output=True, text=True)
    log = res.stdout + res.stderr; (EV / (stage + '.log')).write_text(log)
    row = dict(stage=stage, command=cmd, exit_code=res.returncode,
               warnings=log.count('warning:'), output_bytes=len(log.encode()), seconds=time.monotonic()-t)
    if output:
        row.update(source_sha256=sha(p), output=str(output), output_initially_absent=True,
                   object_sha256=sha(output) if res.returncode == 0 else None)
    else: row.update(input_sha256=sha(p), reader_emits_no_object=True)
    runs.append(row); save('runs.json', runs); print(stage, res.returncode, row['warnings'], row['output_bytes'], flush=True)
    assert res.returncode == 0 and row['warnings'] == 0 and 'error:' not in log, (stage, log[-20000:])
    if output and stage in math: assert not log
    return log
def loadrecords(log):
    result = {}
    for line in log.splitlines():
        if line.startswith('LOAD\t'):
            _, n, p = line.split('\t'); assert n not in result
            result[n] = dict(selected_path=p, physical_object=str(Path(p).resolve()), sha256=sha(p),
                             source=str(resolved[n]), source_sha256=sha(resolved[n]))
    return result
old = loadrecords(run('prior-loader', prior_input))
assert set(old) == set(cache)
for n, d in old.items():
    assert d['physical_object'] == cache[n]['physical_object'] and d['sha256'] == cache[n]['sha256'], ('actual prior loader mismatch', n)
save('prior-loader.json', old)
for n in own:
    run(n, resolved[n], OBJ / (n + '.olean'))
    progress('fresh_whole_source_compiled', last_compiled_module=n,
             compiled_source_count=sum('output' in x for x in runs))
assert (EV / (aux[1] + '.log')).read_text().strip() == 'AUDIT_MODULE_DECLARATIONS\t0'
log = run('all-owned', audit_input)
loaded = loadrecords(log); assert set(loaded) == set(resolved)
for n, d in loaded.items():
    if n in own:
        target = OBJ / (n + '.olean')
        assert d['selected_path'] == str(target) and not target.is_symlink(), ('author target fallback', n)
    else: assert d == old[n], ('changed native loader', n)
decl = []; owners = {}
for line in log.splitlines():
    if line.startswith('DECL\t'):
        _, m, n, i, pr, ax = line.split('\t')
        axes = [x.strip() for x in ax.strip('[]').split(',') if x.strip()]
        assert set(axes) <= {'propext', 'Classical.choice', 'Quot.sound'}
        decl.append(dict(module=m, name=n, internal=i == 'true', private=pr == 'true', axioms=axes))
    elif line.startswith('OWNER\t'):
        _, m, c = line.split('\t'); owners[m] = int(c)
assert set(owners) == set(own) and all(sum(d['module'] == n for d in decl) == owners[n] for n in own)
assert len(decl) == len({d['name'] for d in decl}) and decl
save('actual-loader-provenance.json', loaded)
save('all-owned-declarations.json', decl); save('compiled-owner-counts.json', owners)
(R / 'ALL_OWNED_DECLARATIONS.tsv').write_text('module\tname\tinternal\tprivate\taxioms\n' + ''.join(
    '\t'.join([d['module'], d['name'], str(d['internal']), str(d['private']), ','.join(d['axioms'])]) + '\n' for d in decl))
print('Hashing after locks', flush=True)
after = hashes(); save('hashes-after.json', after); assert before == after
v = dict(status='NATIVE_PASS_SEMANTIC_REVIEW_IN_PROGRESS', independent_nonauthor_review=True,
         reviewer_authored_targets=[], model='gpt-6.1-sol', model_reasoning_effort='max',
         toolchain=version, fresh_full_source_compilations=len(own), fresh_math_modules=math,
         fresh_command_modules=aux, fresh_reference_sources=[],
         all_owned_declaration_count=len(decl), compiled_counts=owners,
         math_declaration_count=sum(d['module'] in math for d in decl),
         auditor_declaration_count=sum(d['module'] in aux for d in decl),
         private_count=sum(d['private'] for d in decl), internal_count=sum(d['internal'] for d in decl),
         public_count=sum(not d['private'] and not d['internal'] for d in decl),
         allowed_axioms=['propext', 'Classical.choice', 'Quot.sound'],
         observed_axioms=sorted({a for d in decl for a in d['axioms']}),
         all_private_generated_public_and_both_auditors_checked=True,
         native_setExporting_false=True, own_axioms_unsafe_partial_implemented_by_rejected=True,
         source_warnings=sum(r['warnings'] for r in runs), nine_math_logs_empty=True,
         source_errors=0, recursive_header_count=len(resolved), actual_native_loader_count=len(loaded),
         author_math_stage_loader_count=json.loads((A / 'verification.json').read_text())['actual_loader_module_count'],
         reused_accepted_native_source_object_pairs=len(cache),
         every_old_pair_matches_root_accepted006_exact_physical_cache=True,
         every_old_pair_matches_author007_source_and_object_bytes=True,
         author_to_accepted_path_difference_count=len(physical_differences),
         target_fallbacks=[], no_author003_004_005_006_007_008_objects_loaded=True,
         hashes_unchanged=True, tracked_hash_count=len(before), write_scope='resume-012 only',
         author_frozen_artifacts_unchanged=True, prior_accepted_files_unchanged=True,
         original_upper_sublevel_crossing_proved=False, original_poincare_theorem_complete=False,
         runs=runs, recorded_utc=datetime.now(timezone.utc).isoformat())
save('native-verification.json', v)
progress('fresh_eleven_sources_all_owned_native_pass_semantic_reference_review_continues',
         all_owned_declaration_count=len(decl), actual_loader_count=len(loaded), tracked_hash_count=len(before))
print('INDEPENDENT NATIVE PASS', len(own), len(decl), len(loaded), len(before), flush=True)
