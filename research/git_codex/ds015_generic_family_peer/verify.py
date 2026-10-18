"""DS015 independent whole-source gate; all writes stay in this peer scope."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, os, re, subprocess, time, traceback
W = Path(__file__).resolve().parent
C = W.parent
A = Path('/Users/zeng/Lean4D-worktrees/deepseek-6/research/git_deepseek/DS-015-generic-punctured-family')
P = C / 'pure_end_corridor_peer'; PE = P / 'formal_02'
PN = PE / 'objects'; PO = P / 'formal_01/old_objects'
CP = C / 'centered_fresh_reference_gate'; CE = CP / 'fresh_gate_02'
E = W / 'evidence'; O = E / 'objects'
N = 'GenericPuncturedRayFamily'; S = W / 'sources' / (N + '.lean')
B = Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
T = B / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
SUFFIXES = ['.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig', '.ilean']
def sha(p):
    h = hashlib.sha256()
    with Path(p).open('rb') as f:
        for chunk in iter(lambda: f.read(1048576), b''): h.update(chunk)
    return h.hexdigest()
read = lambda p: json.loads(Path(p).read_text())
assert not E.exists(), 'Preserve every formal attempt'
E.mkdir(); O.mkdir(); (E / 'logs').mkdir()
save = lambda n, v: (E / n).write_text(json.dumps(v, indent=2) + '\n')
controls = {}; runs = []
def pin(p, expected=None):
    p = Path(p).resolve(strict=True)
    if str(p) in controls:
        assert expected is None or controls[str(p)] == expected, ('conflicting pin', p)
        return
    h = sha(p)
    assert expected is None or h == expected, ('input drift', str(p), expected, h)
    controls[str(p)] = h

def frozen(root, name, expected, rels):
    pin(root / name, expected)
    rows = read(root / name)['files']
    rows = {x['path']: x for x in rows} if isinstance(rows, list) else rows
    for rel in rels: pin(root / rel, rows[rel]['sha256'])
    return rows

base = {k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}}
base['PYTHONDONTWRITEBYTECODE'] = '1'
def run(label, src, env, out=None):
    cmd = [str(T), '-DautoImplicit=false', '-DmaxHeartbeats=8000000']
    cmd += ['--root=' + str(W / 'sources'), str(src), '-o', str(out), '-i', str(out.with_suffix('.ilean'))] if out else ['--stdin']
    st = time.monotonic()
    p = subprocess.run(cmd, cwd=W / 'sources' if out else W, env=env, input=None if out else src.read_text(), text=True, capture_output=True, timeout=300)
    txt = p.stdout + p.stderr; log = E / 'logs' / (label + '.log'); log.write_text(txt)
    r = {'label':label,'argv':cmd,'exit_code':p.returncode,'seconds':time.monotonic()-st,'source_sha256':sha(src),'object_sha256':sha(out) if out and out.exists() else None,'log':str(log),'log_sha256':sha(log),'output_bytes':len(txt.encode()),'warning_headers':len(re.findall(r'\bwarning:',txt)),'error_headers':len(re.findall(r'\berror:',txt))}
    runs.append(r); save('runs.json',runs)
    print(label,p.returncode,len(txt.encode()),round(r['seconds'],2),flush=True)
    assert p.returncode == 0 and not re.search(r'\berror:|sorryAx|declaration uses .sorry.', txt), txt[-16000:]
    return txt

try:
    af = read(W / 'AUTHOR_INTAKE_FREEZE.json')['files']
    for rel,r in af.items(): pin(A / rel,r['sha256'])
    pin(A / 'formal_04/verification.json','043d71b05b92c357e32ecf9373388066a15766caa06e03c132a65f0f88174147')
    av = read(A / 'formal_04/verification.json')
    for r in av['full_manifests_local'].values(): pin(A / r['path'],r['sha256'])
    assert read(A / 'formal_04/hashes-before.json') == read(A / 'formal_04/hashes-after.json')
    pf = frozen(P,'FINAL_REVIEW_FREEZE.json','edd751a8c2ab8f3e7aeda73e1208c72419148360258c4b4028c8740012a5a38e',[
       'formal_02/verification.json','formal_02/environment.json','formal_02/inherited-source-object-pairs.json','formal_02/fresh-source-object-pairs.json','formal_02/hashes-before.json','formal_02/hashes-after.json','formal_02/native-family-bindings.json'])
    cf = frozen(CP,'FINAL_FREEZE.json','f897ab2101b1f2c43da136985982d81af26d8596ae6184c2f66a2462097aa51b',[
       'verification.json','fresh_gate_02/inherited-source-object-pairs.json','fresh_gate_02/hashes-before.json','fresh_gate_02/hashes-after.json'])
    assert read(PE/'hashes-before.json') == read(PE/'hashes-after.json')
    assert read(CE/'hashes-before.json') == read(CE/'hashes-after.json')
    I = Path('/Users/zeng/Lean4D-worktrees/integration')
    for d in ['CX-PURE-END-CORRIDOR-INTEGRATION','DS-003-DISJOINT-CORRIDORS']:
        r = I / 'coord/milestones' / d / 'L1_ACCEPTED.json'; pin(r)
        v = read(r); assert v['level'] == 'L1'
        if 'peer_final_sha256' in v: assert v['peer_final_sha256'] == sha(P/'FINAL_REVIEW_FREEZE.json')
        else: assert v['source_sha256'] == '2ae3af06aaee1cd1a03894a290d511e018292db6223f1fde785b93d5dca0aeda'
    bank = read(PE/'inherited-source-object-pairs.json') | read(PE/'fresh-source-object-pairs.json')
    extra = 'Mathlib.Topology.EMetricSpace.Paracompact'
    assert extra not in bank and N not in bank and len(bank)==5595
    bank[extra] = read(CE/'inherited-source-object-pairs.json')[extra]
    a_loader = read(A/'formal_04/actual-loader.json')
    if isinstance(a_loader,list): a_loader={r['module']:r['path'] for r in a_loader}
    assert set(a_loader)==set(bank)|{N}
    pairs={}; families={}; aliases={}; roles={}
    for m,r in bank.items():
        src=Path(r['source']).resolve(strict=True); obj=Path(r['physical_object']).resolve(strict=True)
        prefix=PN if m=='PureEndCorridor' else PO
        selected=prefix / Path(*m.split('.')).with_suffix('.olean')
        assert a_loader[m]==str(selected) and selected.resolve(strict=True)==obj
        pin(src,r['source_sha256']); pin(obj,r['object_sha256'])
        rf=r.get('family',{}); fh={x['physical']:x['sha256'] for x in rf} if isinstance(rf,list) else rf
        fam=[]
        for suf in SUFFIXES:
            p=obj.with_suffix(suf)
            if not p.is_file():
                assert not selected.with_suffix(suf).exists(), ('unbound selected companion',m,suf)
                continue
            h=r['object_sha256'] if suf=='.olean' else fh.get(str(p))
            assert h is not None, ('unbound physical companion',m,p)
            q=selected.with_suffix(suf); assert q.resolve(strict=True)==p
            pin(p,h); families[str(p)]=h; aliases[str(q)]=str(p)
            fam.append({'selected':str(q),'physical':str(p),'sha256':h})
        role=r.get('role',r.get('inherited_role','ACCEPTED_PRIOR_PAIR'))
        roles[role]=roles.get(role,0)+1
        pairs[m]={'source':str(src),'source_sha256':r['source_sha256'],'selected_object':str(selected),'physical_object':str(obj),'object_sha256':r['object_sha256'],'family':fam,'inherited_role':role,'provider':str(CE if m==extra else PE),'old_not_rebuilt_or_newly_reviewed':True}
    assert len(families)==33535 and len(pairs)==5596
    overlap_file=C/'ds006_inherited_rebuild/evidence/fresh-source-object-pairs.json'; pin(overlap_file)
    overlap=sorted(set(pairs)&set(read(overlap_file))); assert overlap==[]
    for m in ['PuncturedRadialStemFamily','PuncturedRegularRayFamily']:
        assert m not in pairs
    pin(T,'d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf')
    pin(S,'3180feed35c5ea59f544bf982fc74293fcdd502fc004890ad8d8466432c90ec6')
    assert S.read_bytes()==(A/'sources'/S.name).read_bytes()
    for p in [O,PN,PO]:
        for suf in SUFFIXES: assert not (p/(N+suf)).exists()
    version=subprocess.check_output([str(T),'--version'],env=base,text=True).strip()
    assert 'version 4.35.0,' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version
    env=dict(base,LEAN_PATH=os.pathsep.join(map(str,[O,PN,PO])))
    priorenv=dict(base,LEAN_PATH=os.pathsep.join(map(str,[PN,PO])))
    prior=E/'PriorLoader.input'
    prior.write_text(''.join(l+'\n' for l in S.read_text().splitlines() if l.startswith('import '))+'''import Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
''')
    reader=E/'AllOwned.input'
    reader.write_text('''import GenericPuncturedRayFamily
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 let mut stored : Array Name := #[]
 let mut indexed : Array Name := #[]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
 for idx in [:env.header.moduleNames.size] do
  if env.header.moduleNames[idx]! == `GenericPuncturedRayFamily then
   for ci in env.header.moduleData[idx]!.constants do
    let n := ci.name
    stored := stored.push n
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected safety {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Rejected axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
 for (n, _) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   if env.header.moduleNames[i.toNat]! == `GenericPuncturedRayFamily then
    indexed := indexed.push n
 unless stored.size == indexed.size && stored.all indexed.contains do
  throwError "Native stored/indexed coverage mismatch"
 liftIO <| IO.println s!"COVERAGE\t{stored.size}\t{indexed.size}"
#check GenericPuncturedRayFamily.exists_controlled_corridors
#check GenericPuncturedRayFamily.exists_regular_ray_family
#check GenericPuncturedRayFamily.exists_anchored_family
#check GenericPuncturedRayFamily.empty_index_nonvacuous
#check GenericPuncturedRayFamily.fin_two_nonvacuous
#check GenericPuncturedRayFamily.fin_two_anchored_nonvacuous
#print axioms GenericPuncturedRayFamily.exists_regular_ray_family
#print axioms GenericPuncturedRayFamily.exists_anchored_family
open Set Topology GenericPuncturedRayFamily
example (q : Fin 0 → P) :
 ∃ A : LashofTubeAssembly.AnchoredFlatChartFamily P 3 (Fin 0),
   (∀ i, A.p i = q i) ∧
   (∀ i, A.U i ⊆ {x : P | ‖(x : E4)‖ < 3 * ‖(q i : E4)‖}) ∧
   (∀ i j, i ≠ j → Disjoint (A.U i) (A.U j)) ∧ LocallyFinite A.U :=
 exists_anchored_family q (fun _ _ => Set.toFinite _) (fun i => Fin.elim0 i)
example {ι : Type*} (q : ι → P)
 (hf : ∀ ε : ℝ, 0 < ε → {i : ι | ε ≤ ‖(q i : E4)‖}.Finite)
 (hs : ∀ i j : ι, i ≠ j → ∀ a : ℝ, 0 < a → (q i : E4) ≠ a • (q j : E4)) :
 ∃ R : ι → LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart P 3,
   (∀ i, (R i).center = q i) ∧
   (∀ i, range (R i).F ⊆ {x : P | ‖(x : E4)‖ < 3 * ‖(q i : E4)‖}) ∧
   (∀ i j, i ≠ j → Disjoint (range (R i).F) (range (R j).F)) ∧
   LocallyFinite (fun i => range (R i).F) := exists_regular_ray_family q hf hs
''')
    save('environment.json',{'tool':str(T),'tool_sha256':sha(T),'tool_version':version,'LEAN_PATH':env['LEAN_PATH'],'fresh_whole_sources':[N],'initially_empty_output':True,'old_prefixes':[str(PN),str(PO)],'old_selected_modules':len(pairs),'new_reference_builds':0,'no_live_author_or_development_target_fallback':True,'author_object_hash_comparison_only':True,'actual_rebuilt277_overlap':overlap})
    save('inherited-source-object-pairs.json',pairs); save('native-family-bindings.json',families)
    save('namespace-aliases.json',aliases); save('source-order.json',[N])
    for p in [Path(__file__),W/'AUTHOR_INTAKE_FREEZE.json',W/'SOURCE_FREEZE.json',prior,reader,E/'environment.json',E/'inherited-source-object-pairs.json',E/'native-family-bindings.json',E/'namespace-aliases.json',E/'source-order.json']: pin(p)
    save('hashes-before.json',controls)
    print('PINNED',len(controls),'old native',len(families),flush=True)
    oldlog=run('accepted-old-loader',prior,priorenv)
    loaded={}
    for l in oldlog.splitlines():
        assert l.startswith('LOAD\t'),l
        _,m,p=l.split('\t'); assert m not in loaded; loaded[m]=p
    assert loaded=={m:r['selected_object'] for m,r in pairs.items()}
    source_log=run('fresh-complete-source',S,env,O/(N+'.olean'))
    audit=run('native-all-owned-and-literal-consumers',reader,env)
    actual={}; decl=[]; coverage=None
    for l in audit.splitlines():
        if l.startswith('LOAD\t'):
            _,m,p=l.split('\t'); assert m not in actual; actual[m]=p
        elif l.startswith('DECL\t'):
            _,n,internal,private,axs=l.split('\t'); decl.append({'name':n,'internal':internal=='true','private':private=='true','axioms':axs})
        elif l.startswith('COVERAGE\t'):
            _,stored,indexed=l.split('\t'); coverage={'stored':int(stored),'indexed':int(indexed)}
    obj=O/(N+'.olean')
    assert set(actual)==set(pairs)|{N} and actual[N]==str(obj) and not obj.is_symlink()
    assert len(decl)==len({d['name'] for d in decl})==coverage['stored']==coverage['indexed']==31
    assert {d['name'] for d in decl}=={d['name'] for d in av['audit']['declarations']}
    assert sum(not d['internal'] and not d['private'] for d in decl)==22
    assert sum(d['internal'] for d in decl)==9 and sum(d['private'] for d in decl)==1
    assert any(d['name']=='PureEndCorridor.radialStem.eq_1' for d in decl)
    for m,r in pairs.items(): assert actual[m]==r['selected_object'] and str(Path(actual[m]).resolve(strict=True))==r['physical_object']
    for selected,physical in aliases.items(): assert str(Path(selected).resolve(strict=True))==physical
    after={p:sha(p) for p in controls}; save('hashes-after.json',after); assert after==controls
    assert sha(obj)==runs[1]['object_sha256']
    fp={N:{'source':str(S),'source_sha256':sha(S),'physical_object':str(obj),'selected_object':str(obj),'object_sha256':sha(obj),'role':'INDEPENDENT_PEER_FRESH_COMPLETE_SOURCE','family':{str(p):sha(p) for p in O.glob(N+'.*') if p.is_file() and not p.is_symlink()}}}
    save('actual-loader.json',actual); save('all-owned.json',decl); save('coverage.json',coverage)
    save('fresh-source-object-pairs.json',fp); save('actual-source-object-pairs.json',pairs|fp)
    v={'status':'DS015_INDEPENDENT_FRESH_ALL_OWNED_STRICT_STD3_PASS','at':datetime.now(timezone.utc).isoformat(),'source_sha256':sha(S),'source_lines':len(S.read_text().splitlines()),'target_object_sha256':sha(obj),'object_matches_author':sha(obj)=='cf6f21cb91486179578941095c6413d8ae315297b36fbdd84235681727bf5fef','fresh_whole_sources':1,'new_reference_builds':0,'all_owned':31,'public':22,'internal_including_private':9,'private':1,'stored_indexed_sets_equal':True,'all_private_generated_included':True,'standard_three_only':True,'strict_safety':True,'actual_loader':len(actual),'old_selected_modules':len(pairs),'old_roles':roles,'actual_rebuilt277_overlap':overlap,'native_family_files':len(families),'controlled_hashes':len(controls),'before_after_fixed':True,'author_regular_artifacts_verified':len(af),'source_zero_diagnostics':source_log=='','literal_Fin0_consumer':True,'actual_Fin2_calibrations':True,'whole_ranges_bound_disjoint_locally_finite':True,'no_padding_centers':True,'pending_Nat_modules_imported':False,'no_live_author_or_development_target_fallback':True,'root_integration_claimed':False,'whole_hole_or_S2_claimed':False,'reviewer_prior_authorship_disclosed':True,'runs':runs}
    save('verification.json',v); print(json.dumps({k:v[k] for k in ['status','all_owned','actual_loader','source_zero_diagnostics','object_matches_author','controlled_hashes']}),flush=True)
except Exception:
    (E/'failure.txt').write_text(traceback.format_exc()); save('failed-runs.json',runs)
    raise
