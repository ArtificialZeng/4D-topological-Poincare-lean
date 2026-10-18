"""Independent whole-source fresh3 and actual all-owned/native provenance gate.
Mechanical pattern adapted from accepted local-ambient/restriction verifiers.
Only this review directory is writable. Old mathematics is reused read-only.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, importlib.util, json, os, re, subprocess, sys, time

sys.dont_write_bytecode = True
W = Path(__file__).resolve().parent
ROOT = W.parents[2]
PEER = ROOT/'research/parallel_codex/edwards_kirby_local_ambient_extension/independent-review'
EV = W/'evidence'
EV.mkdir(exist_ok=False)
OBJ = EV/'objects'
OBJ.mkdir(exist_ok=False)
assert not list(OBJ.iterdir())
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
rel = lambda p: str(Path(p).relative_to(ROOT))
read = lambda p: json.loads(Path(p).read_text())
save = lambda n,d: (EV/n).write_text(json.dumps(d, indent=2, ensure_ascii=False)+'\n')
absolute = lambda p: Path(p) if Path(p).is_absolute() else ROOT/p
freeze = read(W/'SOURCE_FREEZE.json')
sources = {m: ROOT/d['source'] for m,d in freeze['sources'].items()}
MODS = list(sources)
assert MODS == ['AmbientHomeomorphRestriction', 'LocalAmbientExtensionInOpen',
                'RecenteredLocalAmbientExtension']
for m,p in sources.items():
    assert sha(p) == freeze['sources'][m]['sha256']

receipt = read(PEER/'root-acceptance.json')
assert receipt['status'] == 'ROOT_ACCEPTED'
for name,key in [('verification.json','verification_sha256'),
                 ('evidence/verification.json','gate_verification_sha256'),
                 ('REPORT.md','report_sha256'),('FINAL_FREEZE.json','final_freeze_sha256')]:
    assert sha(PEER/name) == receipt[key], name
peerfreeze = read(PEER/'FINAL_FREEZE.json')
assert len(peerfreeze['files']) == 47
peerfiles = {}
for n,h in peerfreeze['files'].items():
    p = PEER/n
    assert sha(p) == h, ('accepted peer frozen artifact', n)
    peerfiles[rel(p)] = h
links = peerfreeze['accepted_symlinks']
assert len(links) == 1276
for n,d in links.items():
    p = PEER/n
    assert p.is_symlink() and p.resolve() == Path(d['target']).resolve()
    assert sha(p) == d['sha256'], ('accepted peer symlink', n)
for m,d in peerfreeze['sources'].items():
    assert sha(ROOT/d['source']) == d['sha256'], ('accepted peer source', m)
authorlock = read(W/'AUTHOR_INPUT_LOCK.json')
for n,h in authorlock['files'].items():
    assert sha(ROOT/n) == h, ('author freeze drift', n)
save('prerequisite-receipt.json', dict(root_receipt=rel(PEER/'root-acceptance.json'),
     root_receipt_sha256=sha(PEER/'root-acceptance.json'),
     peer_verification_sha256=sha(PEER/'verification.json'),
     peer_gate_verification_sha256=sha(PEER/'evidence/verification.json'),
     peer_final_freeze_sha256=sha(PEER/'FINAL_FREEZE.json'),
     checked_peer_regular_artifacts=len(peerfiles), checked_peer_symlinks=len(links),
     author_packs=authorlock['author_packs'], prior_prerequisite_authorship_disclosed=True))

cfg = read(W/'environment.json')
paths = [OBJ, *[Path(p) for p in cfg['LEAN_PATH'].split(':')]]
assert len(paths) == len(set(paths))
assert all(p.is_dir() for p in paths)
assert all(not (p/(m+'.olean')).exists() for p in paths[1:] for m in MODS)
cfg['LEAN_PATH'] = ':'.join(map(str, paths))
cfg['source_map'] = 'SOURCE_FREEZE plus accepted peer real-headers; no ambiguous source fallback'
save('environment.json', cfg)
env = os.environ.copy()
env.pop('LEAN_SYSROOT', None)
env.pop('LEAN_SRC_PATH', None)
env['LEAN_PATH'] = cfg['LEAN_PATH']
version = subprocess.run([cfg['tool'],'--version'], env=env, capture_output=True, text=True)
versionlog = version.stdout+version.stderr
(EV/'compiler-version.log').write_text(versionlog)
assert version.returncode == 0 and versionlog.strip() == 'Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'

spec = importlib.util.spec_from_file_location('parser', ROOT/'research/build435stable/verify-current.py')
parser = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parser)
def imports(p):
    out=[]; prelude=False
    for line in parser.without_comments(p.read_text()).splitlines():
        line=line.strip()
        if not line or line == 'module': continue
        if line == 'prelude': prelude=True; continue
        match=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
        if not match: break
        out.extend(match[1].split())
    if not prelude and 'Init' not in out: out.insert(0,'Init')
    return out
peerheaders = read(PEER/'evidence/real-headers.json')
peerloader = read(PEER/'evidence/actual-loader.json')
peermatch = read(PEER/'evidence/accepted-prerequisite-match.json')
peerhashes = read(PEER/'evidence/hashes-after.json')
approved = {str(absolute(p).resolve()): h for p,h in peerhashes.items()}
approved.update({str((PEER/p).resolve()):h for p,h in peerfreeze['files'].items()})
resolved={}
def resolve(m):
    if m in resolved: return
    p = sources[m] if m in sources else absolute(peerheaders[m]['source'])
    assert p.is_file(), ('missing authoritative source', m)
    resolved[m]=p.resolve()
    for d in imports(p): resolve(d)
for m in MODS: resolve(m)
for m,p in sources.items():
    assert resolved[m] == p.resolve()
    assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b',
                         parser.without_comments(p.read_text()))
save('real-headers.json', {m: dict(source=rel(p), imports=imports(p)) for m,p in resolved.items()})

loader = '''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''
deps=list(dict.fromkeys(d for p in sources.values() for d in imports(p) if d not in MODS))
prior=EV/'PriorLoader.lean'
prior.write_text(''.join('import '+m+'\n' for m in deps)+loader)
audit=EV/'AllDeclarations.lean'
audit.write_text(''.join('import '+m+'\n' for m in MODS)+loader+'''
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[`AmbientHomeomorphRestriction, `LocalAmbientExtensionInOpen,
    `RecenteredLocalAmbientExtension]
  for (n, info) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if targets.contains env.header.moduleNames[i.toNat]! then
        if info.isAxiom then throwError "Own axiom {n}"
        if info.isUnsafe || info.isPartial then throwError "Unsafe/partial {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then throwError "implemented_by {n}"
        let axs ← collectAxioms n
        unless axs.all (allowed.contains ·) do throwError "Disallowed axioms {n}: {axs}"
        liftIO <| IO.println s!"DECL\\t{env.header.moduleNames[i.toNat]!}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
''')
sig=EV/'Signatures.lean'
sig.write_text(''.join('import '+m+'\n' for m in MODS)+'''
#check @AmbientHomeomorphRestriction.restrictFamily
#check @EdwardsKirbyLocalAmbientExtension.exists_local_ambient_extension_in_open
#check @EdwardsKirbyLocalAmbientExtension.exists_recentered_local_ambient_extension
''')
runs=[]
def run(stage,p,out=None):
    cmd=[cfg['tool'],'-DautoImplicit=false','-DmaxHeartbeats=8000000']
    if out: cmd+=['--root='+str(p.parent),str(p),'-o',str(out)]
    else: cmd+=['--stdin']
    start=time.monotonic()
    q=subprocess.run(cmd, input=None if out else p.read_text(), cwd=cfg['cwd'],
                     env=env, capture_output=True, text=True)
    log=q.stdout+q.stderr
    (EV/(stage+'.log')).write_text(log)
    row=dict(stage=stage, command=cmd, exit_code=q.returncode, output_bytes=len(log.encode()),
             warning_count=len(re.findall(r'\bwarning:',log)), seconds=time.monotonic()-start)
    if out and q.returncode == 0: row.update(output=rel(out), object_sha256=sha(out))
    if not out: row.update(input_sha256=sha(p), reader_emits_no_object=True)
    runs.append(row); save('runs.json',runs)
    print(stage,q.returncode,len(log.encode()),flush=True)
    assert q.returncode == 0 and 'warning:' not in log and 'error:' not in log, log[-6000:]
    if out: assert not log
    return log
def loads(log):
    out={}
    for line in log.splitlines():
        cells=line.split('\t')
        if cells[0] != 'LOAD': continue
        assert len(cells) == 3 and cells[1] not in out
        p=Path(cells[2])
        out[cells[1]]=dict(selected_path=str(p), resolved_path=str(p.resolve()), sha256=sha(p))
    return out
old=loads(run('prior-loader',prior))
assert set(old) == set(resolved)-set(MODS) == set(peerloader)
tracked={Path(__file__), W/'SOURCE_FREEZE.json', W/'AUTHOR_INPUT_LOCK.json',
         W/'environment.json', W/'semantic-review.json', EV/'environment.json',
         EV/'compiler-version.log', prior, audit, sig, Path(cfg['tool']),
         ROOT/'research/build435stable/verify-current.py', PEER/'root-acceptance.json',
         PEER/'FINAL_FREEZE.json'} | set(resolved.values())
tracked.update(ROOT/p for p in peerfiles)
tracked.update(ROOT/p for p in authorlock['files'])
match={}
for m,d in old.items():
    assert d == peerloader[m], ('actual accepted loader mismatch',m)
    s=resolved[m]; q=Path(d['resolved_path'])
    assert approved[str(s)] == sha(s), ('accepted source hash mismatch',m)
    assert approved[str(q)] == d['sha256'], ('accepted object hash mismatch',m)
    family={q,*q.parent.glob(q.name+'.*'),*q.parent.glob(q.stem+'.ir*'),*q.parent.glob(q.stem+'.ilean')}
    family={p.resolve() for p in family if p.is_file()}
    for p in family:
        assert str(p) in approved and sha(p) == approved[str(p)], ('unaccepted family',m,str(p))
    tracked.update(family)
    match[m]=dict(source=rel(s),source_sha256=sha(s),**d,
                  artifacts={rel(p):sha(p) for p in sorted(family)},
                  exact_ROOT_ACCEPTED_peer_source_object_family_match=True,
                  reused_readonly_not_freshly_built=True)
save('accepted-prerequisite-match.json',match)
save('prior-loader.json',old)
for d in [ROOT/'stable435/formal',ROOT/'stable435/differential-geometry',
          *[p for p in (ROOT/'stable435/formal/.lake/packages').iterdir() if p.is_dir()]]:
    for name in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
        if (d/name).is_file(): tracked.add((d/name).resolve())
hashes=lambda: {rel(p):sha(p) for p in sorted(tracked)}
before=hashes(); save('hashes-before.json',before)
for m,p in sources.items(): run('compile-'+m,p,OBJ/(m+'.olean'))
fresh={rel(p):sha(p) for p in sorted(OBJ.rglob('*')) if p.is_file() and not p.is_symlink()}
save('fresh-object-artifacts.json',fresh)
log=run('all-declarations',audit)
loaded=loads(log)
assert set(loaded) == set(resolved)
assert all(loaded[m] == d for m,d in old.items())
for m in MODS:
    assert loaded[m]['selected_path'] == str(OBJ/(m+'.olean'))
    assert loaded[m]['resolved_path'] == str(OBJ/(m+'.olean'))
rows=[line.split('\t')[1:] for line in log.splitlines() if line.startswith('DECL\t')]
assert rows and len({r[1] for r in rows}) == len(rows)
assert all(r[0] in MODS for r in rows)
save('actual-loader.json',loaded)
save('all-compiled-declarations.json',rows)
run('signatures',sig)
for p,h in fresh.items(): assert sha(ROOT/p) == h, ('fresh object drift',p)
after=hashes(); save('hashes-after.json',after)
assert before == after
result=dict(status='INDEPENDENT_FRESH3_GATE_PASS',pass_=True,independent_verification=True,
     author_verification=False,reviewer_authored_targets=[],
     recorded_utc=datetime.now(timezone.utc).isoformat(),
     fresh_whole_sources=len(MODS),whole_source_zero_diagnostics=True,
     all_compiled_declarations=len(rows),
     module_counts={m:sum(r[0] == m for r in rows) for m in MODS},
     public_count=sum(r[2] == 'false' and r[3] == 'false' for r in rows),
     private_count=sum(r[3] == 'true' for r in rows),
     generated_nonprivate_count=sum(r[2] == 'true' and r[3] == 'false' for r in rows),
     all_owned_private_generated_audited=True,own_axiom_unsafe_partial_implemented_by_rejected=True,
     allowed_axioms=['propext','Classical.choice','Quot.sound'],
     actual_loader_count=len(loaded),accepted_prerequisite_matches=len(old),
     accepted_research_object_count=sum('/research/' in d['resolved_path'] for d in old.values()),
     recursive_headers_exact_actual_loader_match=True,initial_target_objects_empty=True,
     current_target_author_development_fallback_excluded=True,
     tracked_hash_count=len(before),hashes_unchanged=True,fresh_artifacts_unchanged=True,
     fresh_compiler_artifact_count=len(fresh),accepted_peer_regular_artifacts_checked=len(peerfiles),
     accepted_peer_symlinks_checked=len(links),author_frozen_artifacts_checked=99,
     source_freeze_sha256=sha(W/'SOURCE_FREEZE.json'),toolchain=versionlog.strip(),runs=runs,
     old_prerequisite_mathematics_reaudited=False,prior_prerequisite_authorship_disclosed=True,
     old_closure_rebuilt=False,default_Lake_build_performed=False,
     canonical_integration_performed=False,root_acceptance_performed=False,
     full_parameter_isotopy_proved=False,LashofC_proved=False,LashofB_proved=False,
     S2_proved=False,original_poincare_complete=False)
result['pass']=result.pop('pass_')
save('verification.json',result)
print('PASS',len(rows),len(loaded),len(before),flush=True)
