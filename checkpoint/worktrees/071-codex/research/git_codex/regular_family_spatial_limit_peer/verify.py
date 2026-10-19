"""Independent nonauthor empty fresh3/all-owned review of actual spatial gluing."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, os, re, subprocess, time

W = Path(__file__).resolve().parent
A = W.parent / 'regular_family_spatial_limit'
mods = ['RegularFamilySpatialGluing', 'RegularFamilyUnion', 'LocallyStationaryRegularLimit']
sources = {m: A / (m + '.lean') for m in mods}
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
read = lambda p: json.loads(Path(p).read_text())
controls = {}
def pin(p, expected=None):
    p = Path(p).resolve(strict=True)
    v = sha(p)
    assert expected is None or v == expected, ('Drift', str(p))
    assert str(p) not in controls or controls[str(p)] == v
    controls[str(p)] = v

assert read(A / 'SOURCE_FREEZE.json')['sources'] == {str(p): sha(p) for p in sources.values()}
author_final=A/'FINAL_FREEZE.json'
pin(author_final,'531a837300b418fd25500759f11c3e8a2919cfa0a866955ada9dc902079ea21f')
assert len(read(author_final)['files'])==26
for rel,row in read(author_final)['files'].items():
    pin(A/rel,row['sha256'])
pin(A/'evidence/verification.json','f20be92eaa0c063b1370bd7ff12af1e57fd5839cfd6b31b503a717323eda376a')
for p in sources.values():
    pin(p)
    assert not any(s in p.read_text() for s in ['sorry', 'admit', 'axiom '])
peer = W.parent / 'handle_neighborhood_lifting_peer'
manifest = peer / 'FINAL_REVIEW_FREEZE.json'
pin(manifest, '37c4b3183b7809639749cc1a9c8f18e9103317aedea5454912c70cbe8907f2c9')
for rel, v in read(manifest)['files'].items():
    pin(peer / rel, v['sha256'] if isinstance(v, dict) else v)
bankfile = peer / 'evidence/inherited-source-object-pairs.json'
bank = read(bankfile)
pin(bankfile)
EV, OBJ = W / 'evidence', W / 'evidence/objects'
EV.mkdir(exist_ok=False)
OBJ.mkdir()
save = lambda n, d: (EV / n).write_text(json.dumps(d, indent=2) + '\n')
cfg = read(A / 'evidence/environment.json')
paths = [p for p in cfg['LEAN_PATH'].split(':') if not Path(p).is_relative_to(A) and not Path(p).is_relative_to(W)]
assert all(not (Path(p)/(m+'.olean')).exists() for p in paths for m in mods)
cfg.update(cwd=str(W), LEAN_PATH=':'.join([str(OBJ), *paths]),
           scope='INDEPENDENT NONAUTHOR fresh3 actual spatial pasting and locally stationary limits; targets authored by root and supported; no author target fallback; not chart geometry, omission, B, S2 or Poincare',
           own_prefix_initially_empty=True, target_fallback=False)
save('environment.json', cfg)
env = {k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}}
env['LEAN_PATH'] = cfg['LEAN_PATH']
env['PYTHONDONTWRITEBYTECODE'] = '1'
tool = Path(cfg['tool']).resolve(strict=True)
version = subprocess.check_output([str(tool),'--version'],env=env,text=True,timeout=30).strip()
assert version == 'Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
runs = []
def run(label, p, out=None):
    argv = [str(tool), '-DautoImplicit=false', '-DmaxHeartbeats=8000000']
    argv += ['--root='+str(A), str(p), '-o', str(out)] if out else ['--stdin']
    start = time.monotonic()
    r = subprocess.run(argv, cwd=W, env=env, input=None if out else p.read_text(),text=True,capture_output=True,timeout=300)
    s = r.stdout+r.stderr
    log = EV/(label+'.log');log.write_text(s)
    runs.append({'label':label,'argv':argv,'exit_code':r.returncode,'seconds':time.monotonic()-start,'input_sha256':sha(p),'log_sha256':sha(log),'object_sha256':sha(out) if out and out.exists() else None})
    save('runs.json', runs)
    print(label, r.returncode, len(s.encode()), flush=True)
    assert r.returncode == 0 and not re.search(r'warning:|error:|sorryAx',s),s[-12000:]
    if out: assert not s
    return s
priorfile = EV/'prior-reader.txt'
priorfile.write_text('''import LashofHandleContract
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.LocallyFinite
import Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
''')
priorlog = run('prior-loader', priorfile)
prior = dict(l.split('\t')[1:] for l in priorlog.splitlines() if l.startswith('LOAD\t'))
assert not set(prior).intersection(mods)
pairs = {}
for m, selected in prior.items():
    assert m in bank, ('Missing inherited pair',m)
    row = bank[m]
    physical = str(Path(selected).resolve(strict=True))
    assert physical == row['physical_object'],m
    pin(physical, row['sha256_before'])
    pin(row['source'], row['source_sha256'])
    pairs[m] = {**row, 'selected_object':selected,'provenance':str(bankfile),'role':'INHERITED_EXACT_SOURCE_MAIN_SNAPSHOT_NOT_REBUILT_OR_NEWLY_ACCEPTED'}
save('inherited-source-object-pairs.json', pairs)
reader = EV/'audit-reader.txt'
reader.write_text(''.join('import '+m+'\n' for m in mods)+'''import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`RegularFamilySpatialGluing, `RegularFamilyUnion, `LocallyStationaryRegularLimit]
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if targets.contains owner then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected target {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\t{owner}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
#print LashofSpatialPasting.exists_glue_union
#print LashofSpatialPasting.exists_of_locally_stationary
#print axioms LashofSpatialPasting.exists_limit_of_locally_finite_supports
#check LashofSpatialPasting.identity_limit_example
''')
for p in [A/'SOURCE_FREEZE.json',A/'TARGET.md',W/'SEMANTIC_REVIEW.md',Path(__file__),tool,priorfile,reader,EV/'environment.json']: pin(p)
save('hashes-before.json', controls)
for m,p in sources.items():run(m,p,OBJ/(m+'.olean'))
audit = run('native-all-owned',reader)
actual, decls = {}, []
for l in audit.splitlines():
    if l.startswith('LOAD\t'):
        _,m,p=l.split('\t');assert m not in actual;actual[m]=p
    elif l.startswith('DECL\t'):
        _,m,n,internal,private,axs=l.split('\t');decls.append({'module':m,'name':n,'internal':internal=='true','private':private=='true','axioms':axs})
assert set(actual)==set(prior)|set(mods)
for m in mods: assert actual[m]==str(OBJ/(m+'.olean'))
for m,p in prior.items(): assert actual[m]==p
assert len({d['name'] for d in decls})==len(decls)
counts={m:sum(d['module']==m for d in decls) for m in mods}
assert all(counts.values())
after={p:sha(p) for p in controls};save('hashes-after.json',after);assert after==controls
save('actual-loader.json',actual);save('all-owned.json',decls)
v={'status':'INDEPENDENT_NONAUTHOR_FRESH3_ALL_OWNED_PASS','finished_utc':datetime.now(timezone.utc).isoformat(),'sources':{str(p):sha(p) for p in sources.values()},'source_order':mods,'source_lines':sum(len(p.read_text().splitlines()) for p in sources.values()),'fresh_whole_sources':3,'whole_source_zero_diagnostics':True,'tool_version':version,'all_owned_count':len(decls),'per_module':counts,'ordinary_public':sum(not d['internal'] and not d['private'] for d in decls),'private':sum(d['private'] for d in decls),'internal_including_private':sum(d['internal'] for d in decls),'standard_three_axioms_only':True,'strict_safety':True,'all_private_generated_included':True,'actual_loader_count':len(actual),'old_source_main_pairs':len(pairs),'all_old_exact_match_prior_frozen_bank':True,'hash_controls':len(controls),'all_hashes_fixed':True,'own_prefix_initially_empty':True,'target_fallback':False,'old_dependency_closure_rebuilt':False,'full_B_S2_Poincare_claimed':False,'opposite_engineer_acceptance_claimed':False,'root_acceptance_claimed':False,'reviewer_is_target_author':False,'author_frozen_artifacts_checked':26,'author_final_sha256':sha(author_final),'author_verification_sha256':sha(A/'evidence/verification.json'),'runs':runs}
save('verification.json',v)
print(json.dumps({k:v[k] for k in ['status','all_owned_count','per_module','actual_loader_count','hash_controls']},indent=2),flush=True)
