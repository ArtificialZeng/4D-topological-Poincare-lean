"""Independent eight-source gate; shared mechanics from the accepted parent gate.
Only this resume-002 directory is writable. No math source is copied or edited.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, importlib.util, json, os, re, subprocess, sys, time
sys.dont_write_bytecode=True
R=Path(__file__).resolve().parent; PRIOR=R.parent; W=PRIOR.parent; ROOT=W.parents[1]
A=W/'proper_joint_handles/resume-006'; EV=R/'evidence'; OBJ=R/'objects'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def save(p,x):p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
spec=importlib.util.spec_from_file_location('accepted_gate_mechanics',PRIOR/'verify.py')
shared=importlib.util.module_from_spec(spec);spec.loader.exec_module(shared)
clean=shared.clean; imports=shared.imports; family=shared.family

def main():
    EV.mkdir(exist_ok=False);OBJ.mkdir(exist_ok=False)
    av=json.loads((A/'verification.json').read_text());af=json.loads((A/'final-freeze.json').read_text())
    for n,h in af['files'].items():assert sha(A/n)==h,('author freeze drift',n)
    ah=json.loads((A/'source-sha256.json').read_text())
    for n,h in ah.items():assert sha(A/n)==h==av['sources'][n]
    assert av['reference_sources']=={}
    math=json.loads((A/'source-order.json').read_text())
    audits=['NativeSlabProductAxiomAudit','NativeSlabProductAuditCheck']
    fresh={n:A/(n+'.lean') for n in math+audits}
    assert len(math)==6 and len(fresh)==8 and set(A.glob('*.lean'))==set(fresh.values())
    for n in math:
        assert not re.search(r'\b(sorry|admit|axiom|sorryAx|unsafe|partial|implemented_by)\b',clean(fresh[n].read_text())),n
    acfg=json.loads((A/'environment.json').read_text())
    cfg=json.loads((PRIOR/'evidence/environment.json').read_text())
    tool=Path(cfg['tool']);cwd=Path(cfg['cwd'])
    assert acfg['tool']==str(tool) and acfg['cwd']==str(cwd)
    version=subprocess.check_output([str(tool),'--version'],text=True).strip()
    assert version==av['toolchain']
    receipt=json.loads((PRIOR/'root-acceptance.json').read_text())
    assert receipt['status']=='ROOT_ACCEPTED_BOUNDED_NATIVE_FULL_W_FLOW_AND_COMPLETENESS'
    assert sha(PRIOR/'verification.json')==receipt['verification_sha256']=='181ff62aefdd727b5efbc597b830c8cd72f37e71b63ce5c98fd7dbaffb23befb'
    assert sha(PRIOR/'REPORT.md')==receipt['report_sha256']
    assert sha(PRIOR/'FINAL_FREEZE.json')==receipt['final_freeze_sha256']
    tracked={tool,Path(__file__).resolve(),PRIOR/'root-acceptance.json',PRIOR/'FINAL_FREEZE.json',PRIOR/'verify.py'}
    # Freeze entries only: never recursively include this active child review.
    prior_freeze=json.loads((PRIOR/'FINAL_FREEZE.json').read_text())
    for n,d in prior_freeze['frozen_files'].items():
        p=PRIOR/n;assert sha(p)==d['sha256'] and p.stat().st_size==d['bytes'],('accepted parent drift',n)
        tracked.add(p.resolve())
    for n in af['files']:tracked.add(A/n)
    tracked.add(A/'final-freeze.json')
    for n,h in json.loads((A/'evidence/compiled-artifacts-sha256.json').read_text()).items():
        p=A/n;assert sha(p)==h
        tracked.update(x.resolve() for x in family(p))
    for n in fresh:tracked.add(A/'evidence'/(n+'.log'))
    base=list(map(Path,cfg['LEAN_PATH'].split(':')))
    assert base[0]==PRIOR/'objects'
    blocked=[W/'proper_joint_handles'/n for n in ['resume-003','resume-004','resume-005','resume-006','resume-007']]
    assert all(not any(p.is_relative_to(b) for b in blocked) for p in base)
    def prior_object(n):
        f=Path(*n.split('.')).with_suffix('.olean')
        return next((d/f for d in base if (d/f).is_file()),None)
    for n in fresh:assert prior_object(n) is None,('target fallback available',n)
    search=list(map(Path,acfg['source_search_paths']))
    assert all(not p.is_relative_to(W/'proper_joint_handles/resume-007') for p in search)
    resolved={};headers={};order=[]
    def visit(n):
        if n in resolved:return
        frag=Path(*n.split('.')).with_suffix('.lean')
        p=fresh.get(n) or next((d/frag for d in search if (d/frag).is_file()),None)
        assert p,('missing source',n)
        resolved[n]=p.resolve();headers[n]=imports(p)
        for d in headers[n]:visit(d)
        order.append(n)
    for n in fresh:visit(n)
    assert len(resolved)==7189==av['resolved_header_count']
    prior_loader=json.loads((PRIOR/'evidence/actual-loader-provenance.json').read_text())
    author_loader=json.loads((A/'evidence/actual-loader-provenance.json').read_text())
    assert set(resolved)==set(author_loader)|set(audits)
    provenance={}
    for n,p in sorted(resolved.items()):
        tracked.add(p)
        if n in fresh:continue
        assert n in prior_loader and n in author_loader,n
        old=prior_loader[n];author=author_loader[n]
        logical=prior_object(n);assert logical,('missing accepted old object',n)
        physical=logical.resolve();sh=sha(p);oh=sha(physical)
        assert str(p)==old['source']==author['source'] and sh==old['source_sha256']==author['source_sha256'],n
        assert str(physical)==old['physical_object'] and oh==old['sha256']==author['object_sha256'],n
        assert str(logical)==old['selected_path'],('changed logical old cache family',n)
        assert not any(physical.is_relative_to(b) for b in blocked),('author target fallback',n)
        artifacts=family(physical);tracked.update(a.resolve() for a in artifacts)
        provenance[n]=dict(source=str(p),source_sha256=sh,selected_path=str(logical),physical_object=str(physical),
            object_sha256=oh,artifacts={str(a):sha(a) for a in artifacts},
            origin='Exact root-accepted proper_flow_review loader source/physical object pair; bytes also match frozen author006 loader.')
    assert len(provenance)==7181
    # Imported receipts/configurations, not unrelated concurrently integrated source trees.
    for peer in [W/'parametric_compactification/resume-007',W/'parametric_compactification/resume-006']:
        for n in ['root-acceptance.json','verification.json','FINAL_FREEZE.json','evidence/fresh-object-artifacts.json','evidence/cache-provenance.json']:
            tracked.add(peer/n)
    for d in [ROOT/'stable435/formal',ROOT/'stable435/differential-geometry']+[p for p in (ROOT/'stable435/formal/.lake/packages').iterdir() if p.is_dir()]:
        for n in ['lean-toolchain','lake-manifest.json','lakefile.toml','lakefile.lean']:
            if (d/n).is_file():tracked.add((d/n).resolve())
    for p in tool.parent.iterdir():
        if p.is_file():tracked.add(p.resolve())
    for p in tool.parent.parent.glob('lib/lean/*'):
        if p.is_file() and p.suffix in {'.dylib','.so','.a'}:tracked.add(p.resolve())
    env=os.environ.copy()
    for n in ['LEAN_SYSROOT','LEAN_SRC_PATH']:env.pop(n,None)
    env['LEAN_PATH']=':'.join(map(str,[OBJ]+base))
    save(EV/'environment.json',dict(tool=str(tool),cwd=str(cwd),LEAN_PATH=env['LEAN_PATH'],
        source_search_paths=list(map(str,search)),excluded_author_object_prefixes=list(map(str,blocked)),
        preferred_accepted005_prefix=str(PRIOR/'objects'),target_fallbacks=[],
        namespace_policy='No fresh DifferentialGeometry namespace; reuse complete accepted parent overlay with exact native physical family.'))
    freeze=dict(sources={n:dict(source=str(p),sha256=sha(p),lines=len(p.read_text().splitlines())) for n,p in fresh.items()},
        author_final_freeze_sha256=sha(A/'final-freeze.json'),author_verification_sha256=sha(A/'verification.json'),
        accepted005_receipt=dict(source=str(PRIOR/'root-acceptance.json'),sha256=sha(PRIOR/'root-acceptance.json'),**receipt),
        infrastructure_reused_readonly=str(PRIOR/'verify.py'),infrastructure_sha256=sha(PRIOR/'verify.py'))
    save(R/'SOURCE_FREEZE.json',freeze)
    save(R/'source-sha256.json',{n:d['sha256'] for n,d in freeze['sources'].items()})
    (R/'source-sha256.txt').write_text(''.join(sha(p)+'  '+str(p)+'\n' for p in fresh.values()))
    save(EV/'source-resolution.json',{n:dict(source=str(p),imports=headers[n]) for n,p in resolved.items()})
    save(EV/'cache-provenance.json',provenance)
    loader_code='''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames do
    liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
'''
    external=sorted({d for n in fresh for d in headers[n] if d not in fresh})
    prior_src=''.join('import '+n+'\n' for n in external)+loader_code
    names='#['+', '.join('`'+n for n in fresh)+']'
    reader='import NativeSlabProductAuditCheck\n'+loader_code+'''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := '''+names+'''
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (n, ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if targets.contains m then
        if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial declaration {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then throwError "implemented_by declaration {n}"
        if ci matches .axiomInfo _ then throwError "New axiom declaration {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Disallowed axioms {n}: {axs}"
        liftIO <| IO.println s!"DECL\t{m}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
  let scalar : Array Name := #[`DifferentialGeometry.Analysis.ODE.hasDerivAt_df_comp_integralCurve,
    `DifferentialGeometry.Analysis.ODE.f_rate_bounds_of_integralCurve,
    `DifferentialGeometry.Analysis.ODE.f_rate_bounds_of_integralCurve_back,
    `DifferentialGeometry.Analysis.ODE.f_eq_sub_of_integralCurve_on_strip,
    `DifferentialGeometry.Analysis.ODE.f_add_of_integralCurve_back,
    `Poincare4D.NativeRegularSlabProduct.native_integralCurve_slab_rate,
    `Poincare4D.NativeRegularSlabProduct.native_slab_product_of_complete_family,
    `Poincare4D.NativeRegularSlabProduct.exists_actual_joint_handles_and_native_regular_slab_products]
  for n in scalar do
    let ci ← getConstInfo n
    if (ci.type.find? fun e => e.isConstOf `BoundarylessManifold || e.isConstOf `ModelWithCorners.Boundaryless).isSome then
      throwError "Unexpected boundaryless premise in actual exported type {n}"
    liftIO <| IO.println s!"NATIVE_BOUNDARY_PREMISE_CHECK\t{n}\tPASS"
'''
    reader+='set_option pp.maxSteps 500000\nset_option format.width 140\n'
    for n in ['hasDerivAt_df_comp_integralCurve','f_rate_bounds_of_integralCurve','f_rate_bounds_of_integralCurve_back','f_eq_sub_of_integralCurve_on_strip','f_add_of_integralCurve_back']:
        reader+='#check @DifferentialGeometry.Analysis.ODE.'+n+'\n'
    (EV/'prior-loader.input').write_text(prior_src);(EV/'independent-auditor.input').write_text(reader)
    tracked.update([R/'SOURCE_FREEZE.json',R/'source-sha256.json',EV/'environment.json',EV/'prior-loader.input',EV/'independent-auditor.input'])
    hashes=lambda:{str(p):sha(p) for p in sorted(tracked)}
    print('Snapshot',len(tracked),'bounded read-only paths',flush=True)
    before=hashes();save(EV/'hashes-before.json',before);runs=[]
    def run(stage,source=None,out=None,stdin=None):
        cmd=[str(tool),'-DautoImplicit=false','-DmaxHeartbeats=8000000']
        cmd+=['--root='+str(A),str(source)] if source else ['--stdin']
        if out:
            out.parent.mkdir(parents=True,exist_ok=True)
            assert not out.exists() and not out.is_symlink()
            cmd+=['-o',str(out)]
        t=time.monotonic();p=subprocess.run(cmd,input=stdin,cwd=cwd,env=env,capture_output=True,text=True)
        log=p.stdout+p.stderr;(EV/(stage+'.log')).write_text(log)
        row=dict(stage=stage,command=cmd,exit_code=p.returncode,warnings=log.count('warning:'),output_bytes=len(log.encode()),seconds=round(time.monotonic()-t,3))
        if out:row.update(source_sha256=sha(source),output=str(out),output_initially_absent=True,object_sha256=sha(out) if p.returncode==0 else None)
        runs.append(row);save(EV/'runs.json',runs);print(stage,p.returncode,row['warnings'],row['output_bytes'],flush=True)
        assert p.returncode==0 and 'error:' not in log and row['warnings']==0,('native error; see log',stage)
        if out and stage in math:assert log=='',stage
        return log
    def loaders(log):
        d={}
        for line in log.splitlines():
            if line.startswith('LOAD\t'):
                _,n,p=line.split('\t');assert n not in d
                d[n]=dict(selected_path=p,physical_object=str(Path(p).resolve()),sha256=sha(p))
        return d
    old=loaders(run('prior-loader',stdin=prior_src))
    assert set(old)==set(resolved)-set(fresh)
    for n,d in old.items():
        q=provenance[n]
        assert d['selected_path']==q['selected_path'] and d['physical_object']==q['physical_object'] and d['sha256']==q['object_sha256'],n
    save(EV/'prior-loader.json',old)
    for n in fresh:run(n,fresh[n],OBJ/(n+'.olean'))
    log=run('independent-all-owned',stdin=reader);loaded=loaders(log)
    assert set(loaded)==set(resolved)
    actual={}
    for n,d in loaded.items():
        if n in fresh:
            p=OBJ/(n+'.olean')
            assert d['selected_path']==d['physical_object']==str(p) and not p.is_symlink(),n
            assert d['sha256']==next(x['object_sha256'] for x in runs if x['stage']==n)
        else:assert d==old[n],('changed old loader',n)
        actual[n]=dict(**d,source=str(resolved[n]),source_sha256=sha(resolved[n]))
    rows=[]
    for line in log.splitlines():
        if line.startswith('DECL\t'):
            _,m,n,i,p,a=line.split('\t');axes=[a.strip() for a in a.strip('[]').split(',') if a.strip()]
            assert set(axes)<={'propext','Classical.choice','Quot.sound'}
            rows.append(dict(module=m,name=n,internal=i=='true',private=p=='true',axioms=axes))
    counts={n:sum(r['module']==n for r in rows) for n in fresh}
    assert len(rows)==len({r['name'] for r in rows})==15
    assert {n:counts[n] for n in math}==av['compiled_counts'] and all(counts[n]==0 for n in audits)
    assert log.count('NATIVE_BOUNDARY_PREMISE_CHECK\t')==8
    save(EV/'all-owned-declarations.json',rows);save(EV/'compiled-owner-census.json',{n:[r for r in rows if r['module']==n] for n in fresh})
    save(EV/'actual-loader-provenance.json',actual)
    save(EV/'fresh-object-artifacts.json',{n:dict(source=str(p),source_sha256=sha(p),artifacts={str(q):sha(q) for q in family(OBJ/(n+'.olean'))}) for n,p in fresh.items()})
    after=hashes();save(EV/'hashes-after.json',after)
    assert before==after,('read-only drift',[p for p in before if before[p]!=after[p]])
    result=dict(status='PASS',native_gate_pass=True,independent_nonauthor_review=True,model='gpt-6.1-sol',model_reasoning_effort='max',toolchain=version,
        fresh_full_source_compilations=8,fresh_math_modules=math,fresh_command_modules=audits,new_reference_rebuilds=[],
        compiled_declaration_count=len(rows),compiled_counts=counts,private_count=sum(r['private'] for r in rows),internal_count=sum(r['internal'] for r in rows),
        command_module_declarations=0,allowed_axioms=['propext','Classical.choice','Quot.sound'],observed_axioms=sorted({a for r in rows for a in r['axioms']}),
        native_all_owned_private_generated_safety_and_axiom_audit=True,native_exported_boundary_premise_checks=8,
        auditor='Independent stdin reader, setExporting false; no name filtering; axiomInfo/unsafe/partial/implemented_by rejected for all eight module owners; no object emitted.',
        source_warnings=0,source_errors=0,six_math_logs_empty=True,fresh_outputs_initially_absent=True,
        recursive_header_count=len(resolved),actual_native_loader_count=len(loaded),author_math_loader_count=len(author_loader),
        author_math_loader_excludes_two_command_modules=True,reused_source_object_pairs=len(old),
        every_old_pair_matches_accepted005_source_physical_object_and_hash=True,every_old_pair_matches_author006_source_and_object_bytes=True,
        accepted005_root_receipt=freeze['accepted005_receipt'],all_native_loader_paths_locked=True,target_fallbacks=[],
        no_author003_004_005_006_007_objects_loaded=True,tracked_hash_count=len(before),before_after_hashes_equal=True,
        author_frozen_files_unchanged=True,prior_accepted_files_unchanged=True,write_scope='proper_flow_review/resume-002 only',
        mechanically_shared_infrastructure=True,shared_gate_sha256=sha(PRIOR/'verify.py'),runs=runs,recorded_utc=datetime.now(timezone.utc).isoformat())
    save(EV/'native-verification.json',result)
    print('NATIVE PASS',len(fresh),'whole sources;',len(rows),'owned declarations;',len(loaded),'loader modules;',len(before),'unchanged hashes',flush=True)

if __name__=='__main__':main()
