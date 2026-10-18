"""Integrator's mechanical whole-source gate; peer semantics remain separate.

No canonical writes. All exact root receipts are hard preconditions. Old
canonical axiom evidence is reused by source/object identity, not re-audited.
"""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,importlib.util,json,os,re,subprocess,sys,time
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[3]
FORMAL=ROOT/'stable435/formal';STAGE=HERE/'candidate'
BASE=ROOT/'research/parallel_codex/edwards_kirby_finite_gluing/integration-image-reparam'
TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
def save(p,d):p.write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
sp=importlib.util.spec_from_file_location('accepted_header_helpers',HERE.parent/'verify.py')
helper=importlib.util.module_from_spec(sp);sp.loader.exec_module(helper)

AUDIT=r'''import Poincare4D
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[TARGET_MODULES]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for m in env.header.moduleNames do
    liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
  let endpoint := `LashofCubeExtension.theoremCOpenEuclidean
  let some ci := env.find? endpoint | throwError "Endpoint absent"
  unless ci.levelParams.isEmpty do throwError "Unexpected endpoint universes"
  unless ci.type == mkConst `LashofHandleContract.TheoremCOpenEuclideanInput do
    throwError "Endpoint does not have the exact closed contract type: {ci.type}"
  unless ci.type.hasFVar == false do throwError "Open endpoint type"
  match ci with
  | .thmInfo _ => pure ()
  | _ => throwError "Endpoint is not a proved theorem"
  liftIO <| IO.println "ENDPOINT\tCLOSED_EXACT_THEOREM_C_CONTRACT_NO_BINDERS"
  liftIO <| IO.println ("ENDPOINT_META\t" ++ (Json.mkObj [
    ("name",toJson endpoint.toString),("level_params",toJson (ci.levelParams.map Name.toString)),
    ("type_expr",toJson (reprStr ci.type)),("value_expr",toJson (reprStr (ci.value? true)))]).compress)
  for (n,ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if m == `Poincare4D then throwError "Unexpected umbrella declaration {n}"
      if targets.contains m then
        let ib := Lean.Compiler.getImplementedBy? env n
        let ownAxiom := match ci with | .axiomInfo _ => true | _ => false
        if ownAxiom || ci.isUnsafe || ci.isPartial || ib.isSome then
          throwError "Unsafe new declaration {n}"
        let axioms ← collectAxioms n
        unless axioms.all (allowed.contains ·) do
          throwError "Nonstandard axiom in {n}: {axioms}"
        liftIO <| IO.println ("DECL\t" ++ (Json.mkObj [
          ("module",toJson m.toString),("name",toJson n.toString),
          ("internal",toJson n.isInternalDetail),("private",toJson (isPrivateName n)),
          ("unsafe",toJson ci.isUnsafe),("partial",toJson ci.isPartial),
          ("own_axiom",toJson ownAxiom),("implemented_by",toJson (ib.map Name.toString)),
          ("axioms",toJson (axioms.toList.map Name.toString))]).compress)

set_option pp.universes true in
#print LashofCubeExtension.theoremCOpenEuclidean
set_option pp.universes true in
#print LashofHandleContract.TheoremCOpenEuclideanInput
'''

def main():
    receipts=load(HERE/'receipt-inventory.json')
    assert receipts['root_receipts_complete'] and receipts['all_candidate_sources_matched'], \
        ('No compile/promotion before exact root acceptance',receipts['pending_candidate_modules'])
    for row in receipts['packs']:
        assert row['accepted'] and sha(row['receipt'])==row['receipt_sha256']
        assert load(row['receipt'])['status'].startswith('ROOT_ACCEPTED')
        assert sha(row['verification'])==row['verification_sha256'] and sha(row['freeze'])==row['freeze_sha256']
    plan=load(HERE/'candidate-manifest.json');mods={r['module']:r for r in plan['sources']}
    assert len(mods)==81
    old=load(HERE/'baseline/canonical779-source-hashes.json')
    inventory={str(p.relative_to(ROOT)):sha(p) for p in (FORMAL/'Poincare4D').rglob('*.lean')}
    assert old==inventory
    original_umbrella=load(HERE/'baseline/umbrella-before.lean.json')
    assert sha(ROOT/original_umbrella['path'])==original_umbrella['sha256']
    for p,h in load(HERE/'baseline/canonical-native-object-hashes.json').items():assert sha(p)==h
    for p,h in load(HERE/'baseline/tool-config-and-umbrella-hashes.json').items():assert sha(p)==h
    accepted=load(HERE/'accepted-source-object-provenance.json')
    assert set(accepted)=={r['original_module'] for r in mods.values()}
    mapping=load(HERE/'module-map.json')
    ip=re.compile(r'(?m)^(?P<prefix>[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+)(?P<name>[\w.]+)(?P<suffix>[ \t]*)$')
    for r in mods.values():
        assert sha(ROOT/r['source'])==r['source_sha256']==accepted[r['original_module']]['source_sha256']
        assert sha(ROOT/r['candidate'])==r['candidate_sha256']
        raw=(ROOT/r['source']).read_text()
        assert ip.sub(lambda m:m['prefix']+mapping.get(m['name'],m['name'])+m['suffix'],raw)==(ROOT/r['candidate']).read_text()
        assert sha(accepted[r['original_module']]['object'])==accepted[r['original_module']]['object_sha256']
    number=1
    while (HERE/f'staged-gate-{number:03d}').exists():number+=1
    ev=HERE/f'staged-gate-{number:03d}';ev.mkdir()
    out=ev/'objects';out.mkdir();cache_root=out
    assert not any(out.iterdir())
    query=ev/'IntegrationAudit.lean'
    query.write_text(AUDIT.replace('TARGET_MODULES',','.join('`'+n for n in mods)))
    headers=load(HERE/'staged-source-headers.json');order=load(HERE/'staged-dependency-order.json')
    cache=load(HERE/'staged-cache-selections.json')
    expected_hashes=load(BASE/'native-hashes-after.json')
    expected_hashes.update(load(BASE/'default-native-new-object-hashes.json'))
    for row in receipts['packs']:
        p=Path(row['directory'])/'evidence/hashes-before.json'
        if p.is_file():
            for name,h in load(p).items():
                q=Path(name) if Path(name).is_absolute() else ROOT/name
                if str(q) in expected_hashes:assert expected_hashes[str(q)]==h,('accepted locks disagree',q)
                expected_hashes[str(q)]=h
    tracked={};links={};families={}
    def track(p,expected=None):
        p=Path(p).resolve();h=sha(p)
        if expected is not None:assert h==expected,('input hash differs',p)
        tracked[str(p)]=h
    for n,d in headers.items():track(d['source'],d['sha256'])
    for r in mods.values():track(ROOT/r['source'],r['source_sha256'])
    for n,d in cache.items():
        obj=Path(d['object']).resolve();track(obj,d['object_sha256'])
        family={}
        for p in helper.family(obj):
            if not p.is_file():continue
            assert str(p) in expected_hashes,('cache family file lacks accepted hash',n,p)
            track(p,expected_hashes[str(p)]);family[str(p)]=tracked[str(p)]
            dest=cache_root/Path(*n.split('.')).parent/p.name
            dest.parent.mkdir(parents=True,exist_ok=True);assert not dest.exists()
            dest.symlink_to(p);links[str(dest)]=str(p)
        families[n]=family
    # No target path can resolve through the old cache overlay.
    for n in set(mods)|{'Poincare4D'}:
        assert not (cache_root/Path(*n.split('.')).with_suffix('.olean')).exists()
    lock=load(HERE/'accepted-receipt-artifact-locks.json')
    for p,h in lock.items():track(p,h)
    for r in accepted.values():track(r['object'],r['object_sha256'])
    for p in load(HERE/'baseline/canonical-native-object-hashes.json'):track(p)
    for p in HERE.glob('*.py'):track(p)
    for p in [HERE/'candidate-manifest.json',HERE/'module-map.json',HERE/'receipt-inventory.json',
              HERE/'staged-source-headers.json',HERE/'staged-dependency-order.json',
              HERE/'staged-cache-selections.json',HERE/'PLAN.md',query,TOOL,TOOL.with_name('lake')]:track(p)
    config_roots=[FORMAL,ROOT/'stable435/differential-geometry',
                  *[p for p in (FORMAL/'.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')]]
    for directory in config_roots:
        for filename in ['lean-toolchain','lakefile.lean','lakefile.toml','lake-manifest.json']:
            if (directory/filename).is_file():track(directory/filename)
    for p in TOOL.parent.iterdir():
        if p.is_file():track(p)
    for p in (TOOL.parent.parent/'lib/lean').iterdir():
        if p.is_file() and p.suffix in ['.a','.so','.dylib']:track(p)
    env=os.environ.copy()
    for k in ['LEAN_SYSROOT','LEAN_SRC_PATH','LEAN_PATH']:env.pop(k,None)
    # Lean4.35 SearchPath.findWithExt selects a package-root directory before
    # testing the full module filename. Use ONE complete per-file union.
    env['LEAN_PATH']=str(out)
    env['PATH']=str(TOOL.parent)+':'+env.get('PATH','');env['PYTHONDONTWRITEBYTECODE']='1'
    version=subprocess.check_output([str(TOOL),'--version'],text=True).strip()
    assert version.startswith('Lean (version 4.35.0,')
    save(ev/'environment.json',dict(tool=str(TOOL),toolchain=version,cwd=str(STAGE),LEAN_PATH=env['LEAN_PATH'],
        target_outputs_initially_empty=True,readonly_cache_explicit_enumerated=True,
        single_complete_namespace_overlay=True,
        no_short_research_target_fallback=True,promoted_research_object_imports=False,
        accepted_reference_objects_may_reside_under_research=True,
        independent_mathematical_review=False,mechanical_integration_gate=True))
    track(ev/'environment.json');save(ev/'hashes-before.json',tracked)
    save(ev/'cache-families.json',families);save(ev/'readonly-overlay.json',links)
    runs=[]
    def run(n,source,output=None):
        cmd=[str(TOOL),'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(STAGE if output else ev),str(source)]
        if output:
            assert not output.exists();output.parent.mkdir(parents=True,exist_ok=True);cmd+=['-o',str(output)]
        start=time.monotonic();q=subprocess.run(cmd,cwd=STAGE,env=env,capture_output=True,text=True)
        log=q.stdout+q.stderr;(ev/(n+'.log')).write_text(log)
        runs.append(dict(stage=n,command=cmd,exit_code=q.returncode,seconds=round(time.monotonic()-start,3),diagnostic_bytes=len(log.encode())))
        save(ev/'runs.json',runs)
        assert q.returncode==0 and 'error:' not in log and 'warning:' not in log,log[-5000:]
        if output:assert not log,('source diagnostics',n,log)
        print(n,'PASS',flush=True);return log
    for n in order:
        if n in mods or n=='Poincare4D':
            run(n,Path(headers[n]['source']),out/Path(*n.split('.')).with_suffix('.olean'))
    text=run('native-all-owned',query)
    loaded={};decls=[];endpoint_meta=None
    for line in text.splitlines():
        if line.startswith('LOAD\t'):
            _,n,p=line.split('\t');assert n not in loaded;loaded[n]=p
        elif line.startswith('DECL\t'):decls.append(json.loads(line.split('\t',1)[1]))
        elif line.startswith('ENDPOINT_META\t'):endpoint_meta=json.loads(line.split('\t',1)[1])
    assert set(loaded)==set(headers),('actual header/loader differs',set(loaded)^set(headers))
    for n,p in loaded.items():
        expected=(out/Path(*n.split('.')).with_suffix('.olean') if n in mods or n=='Poincare4D' else Path(cache[n]['object']))
        assert Path(p).resolve()==expected.resolve(),('physical loader mismatch',n,p,expected)
        if n in mods or n=='Poincare4D':assert not Path(p).is_symlink()
    assert {d['module'] for d in decls}==set(mods),'Promoted module with no owned declarations must be inspected explicitly'
    assert len({d['name'] for d in decls})==len(decls)
    assert endpoint_meta and not endpoint_meta['level_params']
    prior=load(HERE/'baseline/canonical18901-name-owners.json')
    assert not(set(prior)&{d['name'] for d in decls}),'New declaration collides with accepted canonical declaration'
    after={p:sha(p) for p in tracked};assert after==tracked,'Readonly input changed during stage gate'
    assert links=={str(p):str(p.resolve()) for p in cache_root.rglob('*') if p.is_symlink()}
    counts={n:sum(d['module']==n for d in decls) for n in mods}
    save(ev/'hashes-after.json',after);save(ev/'actual-loader.json',loaded)
    save(ev/'all-owned-declarations.json',decls);save(ev/'module-counts.json',counts)
    save(ev/'endpoint-type-and-value.json',endpoint_meta)
    artifacts={str(p):sha(p) for p in out.rglob('*') if p.is_file() and not p.is_symlink()}
    save(ev/'fresh-object-artifacts.json',artifacts)
    result=dict(pass_gate=True,recorded_utc=datetime.now(timezone.utc).isoformat(),
        mechanical_integration_gate=True,independent_mathematical_review=False,
        accepted_semantic_receipts=load(HERE/'receipt-inventory.json')['packs'],
        fresh_mathematical_sources=81,fresh_umbrella_sources=1,all_new_owned_declarations=len(decls),
        public=sum(not d['internal'] for d in decls),private=sum(d['private'] for d in decls),
        internal=sum(d['internal'] for d in decls),
        generated_nonprivate=sum(d['internal'] and not d['private'] for d in decls),
        all_source_logs_zero_diagnostics=True,
        all_new_std3_safety=True,all_actual_headers_and_physical_loaders_match=True,
        loader_modules=len(loaded),input_hashes=len(tracked),all_inputs_unchanged=True,
        source_import_only_correspondence=True,no_promoted_research_object_fallback=True,
        old_axiom_universe_requeried=False,old_canonical_count=779,old_canonical_names=18901,
        candidate_canonical_count=860,candidate_canonical_names=18901+len(decls),
        endpoint_exact_closed_type='LashofHandleContract.TheoremCOpenEuclideanInput',
        endpoint_no_theorem_input_assumptions=True,canonical_writes=False,
        integrator_authored_old_sources=['LashofHandleContract'],
        integrator_previously_reviewed_old_sources=['SourceReparametrization'],
        original_poincare_formalization_complete=False)
    save(ev/'verification.json',result)
    (HERE/'LATEST_STAGED_GATE').write_text(ev.name+'\n')
    print('PASS staged81+umbrella, all'+str(len(decls)),flush=True)

if __name__=='__main__':main()
