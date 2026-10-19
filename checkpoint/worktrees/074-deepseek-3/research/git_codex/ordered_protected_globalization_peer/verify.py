"""NONAUTHOR fresh complete ordered protected stage construction review."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, os, re, subprocess, time

W = Path(__file__).resolve().parent
AUTHOR = W.parent / 'ordered_protected_globalization'
mods = ['OrderedProtectedGlobalization']
sources = {m: AUTHOR / (m + '.lean') for m in mods}
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
read = lambda p: json.loads(Path(p).read_text())
controls = {}
def pin(p, expected=None):
    p = Path(p).resolve(strict=True)
    v = sha(p)
    assert expected is None or v == expected, ('Drift', str(p))
    assert str(p) not in controls or controls[str(p)] == v
    controls[str(p)] = v

assert read(W / 'SOURCE_FREEZE.json')['sources'] == {str(p): sha(p) for p in sources.values()}
for p in sources.values():
    pin(p)
    assert not any(s in p.read_text() for s in ['sorry', 'admit', 'axiom '])
pin(AUTHOR/'FINAL_FREEZE.json','0a11f931f86aeff9d569c2ac0d9333985c5def6090da716ed63f090901f15ce5')
pin(AUTHOR/'evidence/verification.json','c28c83a53c2f648ab4bc804e753cb9e36300bee074565d2d5e574d079b9cb5b1')
for rel,row in read(AUTHOR/'FINAL_FREEZE.json')['files'].items():
    pin(AUTHOR/rel,row['sha256'] if isinstance(row,dict) else row)
bank = {}
for name, digest in [
    ('lashof_chart_handle_assembly_peer', 'efcc4dbf48f5a7bba1161ccb979a5bf3b752b50d1fa2e29012576a5b5b3f4d9e'),
    ('partial_stage_globalization_peer', '9f0317fece9315300f4b3ec4c94ba5c77f658d4a73398c05818adb19b2fa6914')]:
    peer = W.parent / name
    manifest = peer / 'FINAL_REVIEW_FREEZE.json'
    pin(manifest, digest)
    for rel,v in read(manifest)['files'].items():
        pin(peer/rel, v['sha256'] if isinstance(v,dict) else v)
    bankfile = peer / 'evidence/inherited-source-object-pairs.json'
    pin(bankfile)
    for m,row in read(bankfile).items():
        bank.setdefault(m,[]).append({**row, 'reference_bank':str(bankfile)})
    sources_map = read(peer/'evidence/verification.json')['sources']
    for src,digest_src in sources_map.items():
        source = Path(src); m = source.stem
        obj = peer/'evidence/objects'/(m+'.olean')
        pin(source,digest_src); pin(obj)
        bank.setdefault(m,[]).append({'physical_object':str(obj.resolve()),
            'sha256_before':sha(obj),'source':str(source),'source_sha256':digest_src,
            'reference_bank':str(manifest),'role':'PRIOR_INDEPENDENT_FRESH_TARGET_NOW_INHERITED'})
EV, OBJ = W / 'evidence', W / 'evidence/objects'
EV.mkdir(exist_ok=False)
OBJ.mkdir()
save = lambda n, d: (EV / n).write_text(json.dumps(d, indent=2) + '\n')
cfg = read(AUTHOR / 'evidence/environment.json')
paths = [p for p in cfg['LEAN_PATH'].split(':') if not Path(p).is_relative_to(W) and not Path(p).is_relative_to(AUTHOR)]
assert all(not (Path(p)/(m+'.olean')).exists() for p in paths for m in mods)
cfg.update(cwd=str(W), LEAN_PATH=':'.join([str(OBJ), *paths]),
           scope='NONAUTHOR independent fresh1 all-owned ordered stage producer; earlier protected3 author but distinct prior peer objects; not geometric cell/formal-front supply or B/S2/Poincare',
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
    argv += ['--root='+str(p.parent), str(p), '-o', str(out)] if out else ['--stdin']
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
priorfile.write_text('''import ProtectedHandleAdjoining
import PartialStageGlobalization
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
    physical = str(Path(selected).resolve(strict=True))
    candidates = [row for row in bank[m] if row['physical_object'] == physical]
    assert candidates, ('Different selected object',m,physical)
    row = candidates[0]
    pin(physical, row['sha256_before'])
    pin(row['source'], row['source_sha256'])
    pairs[m] = {**row, 'selected_object':selected,'provenance':row['reference_bank'],'role':'INHERITED_EXACT_SOURCE_MAIN_SNAPSHOT_NOT_REBUILT_OR_NEWLY_ACCEPTED'}
save('inherited-source-object-pairs.json', pairs)
authorpairsfile=AUTHOR/'evidence/inherited-source-object-pairs.json'
pin(authorpairsfile)
authorpairs=read(authorpairsfile)
assert set(authorpairs)==set(pairs)
for m,row in pairs.items():
    assert all(row[key]==authorpairs[m][key] for key in ['source','source_sha256','selected_object','physical_object','sha256_before']),('author/peer old selection differs',m)

reader = EV/'audit-reader.txt'
reader.write_text(''.join('import '+m+'\n' for m in mods)+'''import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`OrderedProtectedGlobalization]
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
#print LashofOrderedGlobalization.exists_global_of_ordered_protected_adjoining
#print LashofOrderedGlobalization.exists_global_of_ordered_compact_cores
#print axioms LashofOrderedGlobalization.one_nonempty_core_example
example (k : ℕ) :
    ∃ F : LashofHandleContract.RegularFamily
      (LashofHandleContract.Cube k × unitInterval) Unit Unit,
      ∀ p x, F.eval (p,x) = x :=
  LashofOrderedGlobalization.one_nonempty_core_example k
''')
for p in [W/'SOURCE_FREEZE.json',W/'REVIEW_TARGET.md',W/'SEMANTIC_REVIEW.md',Path(__file__),tool,priorfile,reader,EV/'environment.json']: pin(p)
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
v={'status':'NONAUTHOR_INDEPENDENT_FRESH1_ALL_OWNED_PASS','finished_utc':datetime.now(timezone.utc).isoformat(),'sources':{str(p):sha(p) for p in sources.values()},'source_order':mods,'source_lines':sum(len(p.read_text().splitlines()) for p in sources.values()),'fresh_whole_sources':1,'whole_source_zero_diagnostics':True,'tool_version':version,'all_owned_count':len(decls),'per_module':counts,'ordinary_public':sum(not d['internal'] and not d['private'] for d in decls),'private':sum(d['private'] for d in decls),'internal_including_private':sum(d['internal'] for d in decls),'standard_three_axioms_only':True,'strict_safety':True,'all_private_generated_included':True,'actual_loader_count':len(actual),'old_source_main_pairs':len(pairs),'all_old_exact_match_prior_frozen_bank':True,'hash_controls':len(controls),'all_hashes_fixed':True,'own_prefix_initially_empty':True,'target_fallback':False,'old_dependency_closure_rebuilt':False,'full_B_S2_Poincare_claimed':False,'opposite_engineer_acceptance_claimed':False,'target_author_freeze_fully_checked':True,'prior_exact_author_selection_reproduced':True,'unit_empty_initial_domain_nonempty_first_core_example_checked':True,'global_actual_front_still_explicit':True,'initial_D0_only_pointwise_not_uniform_germ':True,'reviewer_role':'not ordered target author; earlier protected3 author, distinct protected3 peer objects reused','new_fresh_object_hashes':{m:sha(OBJ/(m+'.olean')) for m in mods},'literal_new_object_matches_author':{m:sha(OBJ/(m+'.olean'))==sha(AUTHOR/'evidence/objects'/(m+'.olean')) for m in mods},'runs':runs}
save('verification.json',v)
print(json.dumps({k:v[k] for k in ['status','all_owned_count','per_module','actual_loader_count','hash_controls']},indent=2),flush=True)
