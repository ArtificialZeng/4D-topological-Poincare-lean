"""Bounded NONAUTHOR SourceReparametrization gate; no imported file is written.
Reuses accepted proper-flow header/cache helpers, not author target objects.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, importlib.util, json, os, re, subprocess, sys, time

sys.dont_write_bytecode = True
R = Path(__file__).resolve().parent
ROOT = R.parents[3]
A = ROOT / 'research/parallel_codex/source_reparametrization_from_image'
P = ROOT / 'research/parallel_codex/lashof_handle_contract_independent'
EV = R / 'evidence'
OBJ = R / 'objects'
NAME = 'SourceReparametrization'
EXPECTED_SOURCE = 'a907516a0917bce7db6c8ba3c68a3ccb4378d7e512f0f9d36e004c8057c56939'
EXPECTED_CONTRACT = 'abc8751dd332d9ec9586713d84cd4364f3c7a476952672e42a8ed0e13aa38258'
PUBLIC = ['familyTotalHomeomorph', 'exists_source_homeomorph_family', 'isOpenEmbedding_total',
          'exists_euclidean_source_homeomorph_family', 'exists_inverse_agreement_neighborhood']
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
def read(p): return json.loads(p.read_text())
def save(p, value): p.write_text(json.dumps(value, indent=2, ensure_ascii=False) + '\n')

def family(p):
    # Exactly the broader family frozen by the accepted Lashof peer, including
    # present .c/.hash/.trace build companions as recorded (not claimed loaded).
    return sorted(q for q in p.parent.glob(p.stem + '.*') if q.is_file())
spec = importlib.util.spec_from_file_location('accepted_header_helpers', R.parent / 'verify.py')
helper = importlib.util.module_from_spec(spec)
spec.loader.exec_module(helper)


def main():
    EV.mkdir(exist_ok=False)
    OBJ.mkdir(exist_ok=False)
    source = A / (NAME + '.lean')
    af = read(A / 'SOURCE_FREEZE.json')
    assert sha(source) == af['source_sha256'] == EXPECTED_SOURCE
    assert len(source.read_text().splitlines()) == af['source_lines'] == 156
    assert sha(A / 'SourceReparametrization.development.log') == af['development_compile_log_sha256']
    clean = re.sub(r'"(?:\\.|[^"\\])*"', '""', helper.clean(source.read_text()))
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|partial|implemented_by)\b', clean)
    cfg = read(P / 'evidence/environment.json')
    tool, cwd = Path(cfg['tool']), Path(cfg['cwd'])
    version = subprocess.check_output([str(tool), '--version'], text=True).strip()
    assert version.startswith('Lean (version 4.35.0,')
    base = list(map(Path, cfg['LEAN_PATH'].split(':')))
    assert base[0] == P / 'evidence/objects'
    assert all('/research/' not in str(p) for p in base[1:])
    assert all(not (p / (NAME + '.olean')).exists() for p in base)
    tracked = {Path(__file__).resolve(), R.parent / 'verify.py', tool, P / 'verify.py', P / 'evidence/environment.json'}
    protected = {}
    def lock(base, manifest, key):
        f = base / manifest
        d = read(f)
        entries = d[key]
        for n, h in entries.items():
            p = Path(n) if Path(n).is_absolute() else base / n
            expected = h['sha256'] if isinstance(h, dict) else h
            assert sha(p) == expected, ('frozen artifact differs', p)
            if isinstance(h, dict) and 'bytes' in h: assert p.stat().st_size == h['bytes']
            tracked.add(p.resolve())
        tracked.add(f)
        protected[str(f)] = dict(sha256=sha(f), artifact_count=len(entries))
    rc = read(P / 'root-acceptance.json')
    assert rc['status'] == 'ROOT_ACCEPTED_BOUNDED_CONTRACT_AND_PROVED_OPERATIONS'
    assert sha(P / 'verification.json') == rc['verification_sha256']
    assert sha(P / 'REPORT.md') == rc['report_sha256']
    assert sha(P / 'FINAL_REVIEW_FREEZE.json') == rc['freeze_sha256']
    tracked.add(P / 'root-acceptance.json')
    lock(P, 'FINAL_REVIEW_FREEZE.json', 'files')
    # Previous review preserved, without re-auditing its unrelated mathematics.
    prev = R.parent / 'resume-004'
    pc = read(prev / 'root-acceptance.json')
    assert pc['status'] == 'ROOT_ACCEPTED'
    assert sha(prev / 'verification.json') == pc['verification_sha256']
    assert sha(prev / 'REPORT.md') == pc['report_sha256']
    assert sha(prev / 'FINAL_REVIEW_FREEZE.json') == pc['final_freeze_sha256']
    lock(prev, 'FINAL_REVIEW_FREEZE.json', 'artifacts')
    tracked.add(prev / 'root-acceptance.json')
    # Contract003 is a fixed accepted source, reused only via the independent peer object.
    cs = read(P / 'SOURCE_FREEZE.json')['sources']['LashofHandleContract']
    contract = Path(cs['source'])
    assert sha(contract) == cs['sha256'] == EXPECTED_CONTRACT
    co = P / 'evidence/objects/LashofHandleContract.olean'
    cof = read(P / 'evidence/fresh-object-artifacts.json')['LashofHandleContract']
    assert str(co) in cof and sha(co) == cof[str(co)]
    roots = list(map(Path, cfg['source_search_paths']))
    prior = read(P / 'evidence/cache-provenance.json')
    prior_sources = read(P / 'evidence/source-resolution.json')
    resolved, headers = {}, {}
    def visit(n):
        if n in resolved: return
        relative = Path(*n.split('.')).with_suffix('.lean')
        if n == NAME: path = source
        elif n == 'LashofHandleContract': path = contract
        else: path = next((p / relative for p in roots if (p / relative).is_file()), None)
        assert path, ('missing real source', n)
        resolved[n] = path.resolve(); headers[n] = helper.imports(path)
        for m in headers[n]: visit(m)
    # Reader imports are recorded explicitly, so the audit closure is honest.
    reader_imports = [NAME, 'Lean', 'Lean.Compiler.ImplementedByAttr']
    for n in reader_imports: visit(n)
    math_closure = set()
    def collect(n):
        if n in math_closure: return
        math_closure.add(n)
        for m in headers[n]: collect(m)
    collect(NAME)
    cache = {}
    for n, path in sorted(resolved.items()):
        tracked.add(path)
        if n == NAME: continue
        rel = Path(*n.split('.')).with_suffix('.olean')
        old = next((p / rel for p in base if (p / rel).is_file()), None)
        assert old, ('missing old object', n)
        physical = old.resolve()
        sh, oh = sha(path), sha(physical)
        artifacts = {str(p): sha(p) for p in family(physical) if p.is_file()}
        if n == 'LashofHandleContract':
            assert path == contract.resolve() and physical == co.resolve() and oh == cof[str(co)]
            assert artifacts == cof
            origin = 'Exact ROOT_ACCEPTED independent LashofHandleContract peer; not rebuilt'
        else:
            assert n in prior and n in prior_sources, ('outside accepted native closure', n)
            d = prior[n]
            assert str(path) == d['source'] and sh == d['source_sha256']
            assert str(physical) == d['physical_object'] and oh == d['object_sha256']
            assert prior_sources[n]['sha256'] == sh and prior_sources[n]['imports'] == headers[n]
            assert artifacts == d['artifacts'], ('accepted cache family differs', n)
            origin = 'Exact native source/physical cache pair from ROOT_ACCEPTED Lashof review; not rebuilt'
        tracked.update(Path(p).resolve() for p in artifacts)
        cache[n] = dict(source=str(path), source_sha256=sh, selected_path=str(old),
            physical_object=str(physical), object_sha256=oh, artifacts=artifacts, origin=origin)
    tracked.update(p.resolve() for p in A.rglob('*') if p.is_file())
    for directory in roots:
        for n in ['lean-toolchain', 'lakefile.lean', 'lakefile.toml', 'lake-manifest.json']:
            if (directory / n).is_file(): tracked.add((directory / n).resolve())
    tracked.update(p.resolve() for p in tool.parent.iterdir() if p.is_file())
    tracked.update(p.resolve() for p in tool.parent.parent.glob('lib/lean/*')
                   if p.is_file() and p.suffix in {'.a', '.so', '.dylib'})
    env = os.environ.copy()
    for n in ['LEAN_SYSROOT', 'LEAN_SRC_PATH']: env.pop(n, None)
    env['LEAN_PATH'] = ':'.join(map(str, [OBJ] + base))
    env['PATH'] = str(tool.parent) + os.pathsep + env.get('PATH', '')
    env['PYTHONDONTWRITEBYTECODE'] = '1'
    save(EV / 'environment.json', dict(tool=str(tool), cwd=str(cwd), toolchain=version,
        LEAN_PATH=env['LEAN_PATH'], source_search_paths=list(map(str, roots)),
        fresh_object_prefix=str(OBJ), target_fallbacks=[],
        accepted_research_prefix=str(P / 'evidence/objects'), reader_imports=reader_imports))
    save(EV / 'source-resolution.json', {n: dict(source=str(p), sha256=sha(p), imports=headers[n]) for n,p in sorted(resolved.items())})
    save(EV / 'cache-provenance.json', cache)
    save(EV / 'accepted-receipts.json', dict(lashof=dict(path=str(P / 'root-acceptance.json'),
        sha256=sha(P / 'root-acceptance.json'), receipt=rc),
        previous_review=dict(path=str(prev / 'root-acceptance.json'),sha256=sha(prev / 'root-acceptance.json'),receipt=pc)))
    save(EV / 'protected-manifests.json', protected)
    save(R / 'source-sha256.json', {source.name: sha(source)})
    save(R / 'SOURCE_FREEZE.json', dict(status='FROZEN_NONAUTHOR_TARGET_BEFORE_FRESH_BUILD',
        sources={NAME: dict(source=str(source),sha256=sha(source),lines=156,imports=headers[NAME])},
        fresh_modules=[NAME], output_prefix=str(OBJ), output_prefix_initially_empty=not any(OBJ.iterdir()),
        reference_rebuilds=[], author_native_census_claimed=False, author_final_census_compared=False))
    loader = '''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames do
    liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
'''
    external = sorted(set(headers[NAME]) | set(reader_imports[1:]))
    prior_input = ''.join('import ' + n + '\n' for n in external) + loader
    reader = ''.join('import ' + n + '\n' for n in reader_imports) + loader + '''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let forbidden : Array Name := #[`LashofHandleContract.CubicalIndexOneHandleInput,
    `LashofHandleContract.TheoremCOpenEuclideanInput]
  let mut owned : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if env.header.moduleNames[i.toNat]! == `SourceReparametrization then
        if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial own declaration {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then throwError "implemented_by {n}"
        if ci matches .axiomInfo _ then throwError "Own axiom {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Disallowed axioms {n}: {axs}"
        owned := owned.push n
        liftIO <| IO.println s!"DECL\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
  let mut pending := owned
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      if forbidden.contains n then throwError "Unproved Lashof Input dependency {n}"
      let some ci := env.find? n | throwError "Missing dependency body/info {n}"
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      if let .inductInfo value := ci then
        pending := pending ++ value.ctors.toArray
  for n in seen.toArray.qsort Name.lt do
    liftIO <| IO.println s!"DEPENDENCY\t{n}"
  liftIO <| IO.println s!"DEPENDENCY_SUMMARY\t{seen.size}\t{seen.contains `LashofHandleContract.RegularFamily.ofInjectiveEuclidean}\t{seen.contains `PunctureSmoothing.Microbundle.isOpenEmbedding_restrict_of_fiberwise_injective}\t{seen.contains `generalized_tube_lemma}"
'''
    signatures = 'import ' + NAME + '\n' + '\n'.join('#check @CompactIsotopySource.'+n for n in PUBLIC) + '\n'
    for n, data in [('prior-loader.input',prior_input),('all-owned.input',reader),('public-signatures.input',signatures)]:
        (EV / n).write_text(data); tracked.add(EV / n)
    tracked.update([R / 'SOURCE_FREEZE.json',R / 'source-sha256.json',EV / 'environment.json'])
    before = {str(p):sha(p) for p in sorted(tracked)}
    save(EV / 'hashes-before.json',before)
    print('PREFLIGHT',len(resolved),'audit headers;',len(math_closure),'math headers;',len(cache),'old objects;',len(before),'locked hashes',flush=True)
    runs = []
    def run(stage, stdin=None, out=None):
        cmd = [str(tool),'-DautoImplicit=false','-DmaxHeartbeats=8000000']
        if out:
            assert not out.exists() and not out.is_symlink()
            cmd += ['--root='+str(A),str(source),'-o',str(out)]
        else: cmd += ['--stdin']
        start=time.monotonic()
        q=subprocess.run(cmd,input=stdin,cwd=cwd,env=env,capture_output=True,text=True)
        log=q.stdout+q.stderr; (EV / (stage+'.log')).write_text(log)
        row=dict(stage=stage,command=cmd,exit_code=q.returncode,seconds=round(time.monotonic()-start,3),warnings=log.count('warning:'),output_bytes=len(log.encode()))
        if out: row.update(output=str(out),output_initially_absent=True,source_sha256=sha(source),object_sha256=sha(out) if out.is_file() else None)
        runs.append(row); save(EV/'runs.json',runs)
        print(stage,q.returncode,row['warnings'],row['output_bytes'],flush=True)
        assert q.returncode==0 and row['warnings']==0 and 'error:' not in log,(stage,log)
        if out: assert not log,(stage,log)
        return log
    def loaders(log):
        result={}
        for line in log.splitlines():
            if line.startswith('LOAD\t'):
                _,n,p=line.split('\t'); assert n not in result
                result[n]=dict(selected_path=p,physical_object=str(Path(p).resolve()),sha256=sha(p))
        return result
    old = loaders(run('prior-loader',stdin=prior_input))
    assert set(old)==set(cache)
    for n,d in old.items():
        c=cache[n]; assert d==dict(selected_path=c['selected_path'],physical_object=c['physical_object'],sha256=c['object_sha256'])
    save(EV/'prior-loader.json',old)
    run(NAME,out=OBJ/(NAME+'.olean'))
    log=run('independent-all-owned',stdin=reader)
    actual=loaders(log); assert set(actual)==set(resolved)
    for n,d in actual.items():
        if n==NAME: assert d['selected_path']==d['physical_object']==str(OBJ/(NAME+'.olean'))
        else: assert d==old[n]
    rows=[]; dependencies=[]
    for line in log.splitlines():
        if line.startswith('DECL\t'):
            _,n,i,p,a=line.split('\t')
            axs=[x.strip() for x in a.strip('[]').split(',') if x.strip()]
            rows.append(dict(module=NAME,name=n,internal=i=='true',private=p=='true',axioms=axs,
                own_axiom=False,unsafe=False,partial=False,implemented_by=False))
        elif line.startswith('DEPENDENCY\t'): dependencies.append(line.split('\t')[1])
        elif line.startswith('DEPENDENCY_SUMMARY\t'):
            _,count,adapter,native,tube=line.split('\t')
            assert adapter==native==tube=='true'
            assert int(count)==len(dependencies)
    assert len(rows)==len({d['name'] for d in rows})>=5
    assert {d['name'] for d in rows if not d['internal'] and not d['private']}=={'CompactIsotopySource.'+n for n in PUBLIC}
    assert dependencies and not any(n in dependencies for n in ['LashofHandleContract.CubicalIndexOneHandleInput','LashofHandleContract.TheoremCOpenEuclideanInput'])
    save(EV/'all-owned-declarations.json',rows)
    save(EV/'proof-dependency-closure.json',dict(method='Native types and all available values including theorem/opaque bodies; inductive constructors; fixed point from ALL owned constants',
        roots=[d['name'] for d in rows],constants=dependencies,count=len(dependencies),
        forbidden_inputs=['LashofHandleContract.CubicalIndexOneHandleInput','LashofHandleContract.TheoremCOpenEuclideanInput'],forbidden_reachable=[],
        actual_euclidean_adapter_reachable=True,actual_native_parametric_openness_reachable=True,generalized_tube_lemma_reachable=True))
    save(EV/'actual-loader-provenance.json',{n:dict(**d,source=str(resolved[n]),source_sha256=sha(resolved[n])) for n,d in sorted(actual.items())})
    save(EV/'fresh-object-artifacts.json',{str(p):sha(p) for p in family(OBJ/(NAME+'.olean'))})
    (R/'ALL_OWNED_DECLARATIONS.tsv').write_text('module\tname\tprivate\tinternal\taxioms\n'+''.join('\t'.join([NAME,d['name'],str(d['private']),str(d['internal']),','.join(d['axioms'])])+'\n' for d in rows))
    run('public-signatures',stdin=signatures)
    after={str(p):sha(p) for p in sorted(tracked)}; save(EV/'hashes-after.json',after)
    assert before==after,('readonly drift',[p for p in before if before[p]!=after[p]])
    save(EV/'native-verification.json',dict(status='NATIVE_PASS_PENDING_SEMANTIC_REPORT',
        independent_nonauthor_review=True,model='gpt-6.1-sol',reasoning_effort='max',
        fresh_whole_sources=[NAME],fresh_source_count=1,source_lines=156,public_declarations=5,
        all_owned_declarations=len(rows),internal_count=sum(d['internal'] for d in rows),private_count=sum(d['private'] for d in rows),
        allowed_axioms=['propext','Classical.choice','Quot.sound'],observed_axioms=sorted({a for d in rows for a in d['axioms']}),
        all_owned_std3_safety_pass=True,whole_source_zero_diagnostics=True,toolchain=version,
        source_sha256=sha(source),fresh_object_sha256=sha(OBJ/(NAME+'.olean')),
        header_loader_exact=True,actual_loader_count=len(actual),recursive_audit_headers=len(resolved),
        mathematical_header_count=len(math_closure),reader_added_modules=sorted(set(resolved)-math_closure),
        reused_objects=len(cache),accepted_research_objects=1,reused_native_objects=len(cache)-1,
        additional_unaccepted_native_pairs=0,no_author_target_or_development_fallback=True,
        author_native_census_claimed=False,author_final_census_compared=False,
        proof_dependency_count=len(dependencies),unproved_lashof_inputs_reachable=False,
        tracked_hash_count=len(before),before_after_hashes_unchanged=True,
        author_and_accepted_artifacts_unchanged=True,reference_rebuilds=[],old_declarations_reaudited=False,
        mechanically_shared_infrastructure=True,root_acceptance_performed=False,canonical_integration_performed=False,
        theorem_C_proved=False,theorem_B_proved=False,actual_image_constancy_proved=False,
        endpoint_fixed_region_produced=False,original_poincare_complete=False,
        write_scope=str(R),runs=runs,recorded_utc=datetime.now(timezone.utc).isoformat()))
    print('NATIVE PASS',len(rows),'owned;',len(actual),'loaded;',len(dependencies),'dependency constants;',len(before),'unchanged hashes',flush=True)


if __name__=='__main__': main()
