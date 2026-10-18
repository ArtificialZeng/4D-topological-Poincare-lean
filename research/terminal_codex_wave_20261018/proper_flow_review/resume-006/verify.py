"""NONAUTHOR Casson009 fresh native gate. Imported files are always read-only.
Mechanical header/cache/owner-audit patterns are reused from accepted gates.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, importlib.util, json, os, re, subprocess, sys, time

sys.dont_write_bytecode = True
R = Path(__file__).resolve().parent
ROOT = R.parents[3]
W = R.parents[1]
A = W / 'casson_whitehead_geometry/resume-009'
P = R.parent / 'resume-004'
Q = W / 'parametric_compactification/resume-010'
E = R / 'evidence'
O = R / 'objects'
NAMES = ['ClaspBandShear','ClaspShearBands','ClaspShearAmbient','ClaspShearConsumer',
         'ClaspPeriodicShear','ClaspShearFilling','Audit009']
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
def read(p): return json.loads(p.read_text())
def save(p,d): p.write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
spec = importlib.util.spec_from_file_location('accepted_gate_helpers', R.parent/'verify.py')
helper = importlib.util.module_from_spec(spec)
spec.loader.exec_module(helper)


def main():
    E.mkdir(exist_ok=False); O.mkdir(exist_ok=False)
    av=read(A/'verification.json'); source_hashes=read(A/'source-sha256.json')
    fresh={n:A/(n+'.lean') for n in NAMES}
    assert set(A.glob('*.lean'))==set(fresh.values())
    assert sum(len(p.read_text().splitlines()) for p in fresh.values())==926
    for n,p in fresh.items():
        assert sha(p)==source_hashes[p.name]==av['source_sha256'][p.name]
        clean=re.sub(r'"(?:\\.|[^"\\])*"','""',helper.clean(p.read_text()))
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|partial|implemented_by)\b',clean),n
    cfg=read(P/'evidence/environment.json'); tool=Path(cfg['tool']); cwd=Path(cfg['cwd'])
    version=subprocess.check_output([str(tool),'--version'],text=True).strip()
    assert version==cfg['toolchain'] and version.startswith('Lean (version 4.35.0,')
    base=list(map(Path,cfg['LEAN_PATH'].split(':')))
    assert base[0]==P/'objects'
    assert not any('/casson_whitehead_geometry/' in str(p) for p in base)
    assert all(not (p/(n+'.olean')).exists() for p in base for n in NAMES)
    tracked={Path(__file__).resolve(),R.parent/'verify.py',P/'verify.py',tool,
             P/'evidence/environment.json',A/'environment.json',A/'evidence/final/environment.json'}
    protected={}; receipts={}
    def lock(directory,filename,key=None):
        f=directory/filename; d=read(f)
        entries=d[key] if key else d
        for n,item in entries.items():
            p=Path(n) if Path(n).is_absolute() else directory/n
            h=item['sha256'] if isinstance(item,dict) else item
            assert sha(p)==h,('frozen artifact differs',p)
            if isinstance(item,dict) and 'bytes' in item: assert p.stat().st_size==item['bytes']
            tracked.add(p.resolve())
        tracked.add(f)
        protected[str(f)]=dict(sha256=sha(f),artifacts=len(entries))
    lock(A,'artifact-sha256.json')
    for directory,freeze in [(P,'FINAL_REVIEW_FREEZE.json'),(Q,'FINAL_FREEZE.json')]:
        rc=directory/'root-acceptance.json'; d=read(rc)
        assert d['status'].startswith('ROOT_ACCEPTED')
        assert sha(directory/'verification.json')==d['verification_sha256']
        assert sha(directory/'REPORT.md')==d['report_sha256']
        assert sha(directory/freeze)==d.get('freeze_sha256',d.get('final_freeze_sha256'))
        lock(directory,freeze,'artifacts'); tracked.add(rc)
        receipts[str(rc)]=dict(sha256=sha(rc),receipt=d)
    # Preserve the intervening generic bridge review; it is not a math prerequisite here.
    previous=R.parent/'resume-005'
    lock(previous,'FINAL_REVIEW_FREEZE.json','artifacts')
    if (previous/'root-acceptance.json').is_file():
        rc=previous/'root-acceptance.json'; tracked.add(rc)
        receipts[str(rc)]=dict(sha256=sha(rc),receipt=read(rc))
    old=read(P/'evidence/actual-loader-provenance.json')
    oldcache=read(P/'evidence/cache-provenance.json')
    qcache=read(Q/'evidence/cache-reuse.json')
    qhash=read(Q/'evidence/hashes-before.json')
    acache=read(A/'evidence/final/actual-cache-hashes.json')
    ahead=read(A/'evidence/final/source-import-headers.json')
    ahash=read(A/'evidence/final/hashes-before.json')
    roots=list(map(Path,cfg['source_search_paths']))
    resolved,headers={},{}
    def visit(n):
        if n in resolved: return
        relative=Path(*n.split('.')).with_suffix('.lean')
        p=fresh.get(n) or (Path(old[n]['source']) if n in old else None)
        p=p or next((root/relative for root in roots if (root/relative).is_file()),None)
        assert p,('missing source',n)
        resolved[n]=p.resolve(); headers[n]=helper.imports(p)
        for m in headers[n]: visit(m)
    for n in NAMES: visit(n)
    assert set(resolved)==set(acache),('source/native author closure mismatch',set(resolved)^set(acache))
    assert set(ahead)==set(fresh)
    cache={}; selections={}; added_accepted={}; new_native={}
    for n,p in sorted(resolved.items()):
        sh=sha(p); tracked.add(p)
        if n in fresh:
            assert p==Path(ahead[n]['path']).resolve() and sh==ahead[n]['sha256']
            continue
        rel=Path(*n.split('.')).with_suffix('.olean')
        logical=next((root/rel for root in base if (root/rel).is_file()),None)
        assert logical,('missing selected object',n)
        physical=logical.resolve(); oh=sha(physical)
        assert oh==acache[n]['sha256'],('author frozen object bytes differ',n)
        if str(p) in ahash: assert sh==ahash[str(p)],('author known source bytes differ',n)
        artifacts={str(x):sha(x) for x in helper.family(physical) if x.is_file()}
        if n in old:
            d=old[n]
            assert str(p)==d['source'] and sh==d['source_sha256']
            assert str(physical)==d['physical_object'] and oh==d['sha256']
            if n in oldcache:
                assert artifacts==oldcache[n]['artifacts'],('accepted cache family differs',n)
            else:
                ff=read(P/'evidence/fresh-object-artifacts.json')[n]
                assert artifacts==ff
            if physical.is_relative_to(ROOT/'research'):
                origin='Exact ROOT_ACCEPTED research prerequisite selected via accepted Casson008 review'
                author_obj=Path(acache[n]['resolved'])
                assert sha(author_obj)==oh
                selections[n]=dict(source=str(p),source_sha256=sh,
                    selected_peer_object=str(physical),object_sha256=oh,
                    frozen_author_object=str(author_obj),source_and_object_bytes_match=True,
                    correction_008_pending_text=(n in ['ClaspRelativeCutBands','ClaspRelativeEndDisks','ClaspOriginalBandCoordinates']))
            else: origin='Exact native source/physical cache pair in ROOT_ACCEPTED Casson008 closure'
        elif n in qcache:
            d=qcache[n]
            assert str(p)==d['source'] and sh==d['source_sha256']
            assert str(physical)==d['physical_object'] and oh==d['object_sha256']
            for x,h in artifacts.items():
                if x in qhash: assert h==qhash[x]
            origin='Additional to Casson008, exact native source/physical cache pair in ROOT_ACCEPTED parametric010'
            added_accepted[n]=dict(source=str(p),source_sha256=sh,physical_object=str(physical),object_sha256=oh)
        else:
            assert n=='DifferentialGeometry.Topology.Homeomorph.ConjugateFamily',('unrecorded new prerequisite',n)
            assert not p.is_relative_to(ROOT/'research') and not physical.is_relative_to(ROOT/'research')
            assert sh==ahash[str(p)] and oh==ahash[str(physical)]
            assert sh=='89c6fb65502ddfe734923a21cf1b15fafe6f560e0bac50b401e1f0e7942881d9'
            assert oh=='f1e81c9f6cf5cbfa41db167e324aaee3f3155e801bd1c3a698206084cebfcb55'
            origin='Original native ConjugateFamily outside selected prior acceptance manifests; matches frozen author-known source/object, full 72-line source independently read; no prior certification claimed'
            new_native[n]=dict(source=str(p),source_sha256=sh,physical_object=str(physical),object_sha256=oh,prior_certification_claimed=False)
        tracked.update(Path(x).resolve() for x in artifacts)
        cache[n]=dict(source=str(p),source_sha256=sh,selected_path=str(logical),
            physical_object=str(physical),object_sha256=oh,artifacts=artifacts,origin=origin)
    assert len(selections)==25 and len(added_accepted)==5 and len(new_native)==1
    for directory in roots:
        for n in ['lean-toolchain','lakefile.lean','lakefile.toml','lake-manifest.json']:
            if (directory/n).is_file(): tracked.add((directory/n).resolve())
    tracked.update(p.resolve() for p in tool.parent.iterdir() if p.is_file())
    tracked.update(p.resolve() for p in tool.parent.parent.glob('lib/lean/*')
                   if p.is_file() and p.suffix in {'.a','.so','.dylib'})
    env=os.environ.copy()
    for k in ['LEAN_SYSROOT','LEAN_SRC_PATH']: env.pop(k,None)
    env['LEAN_PATH']=':'.join(map(str,[O]+base))
    env['PATH']=str(tool.parent)+os.pathsep+env.get('PATH','')
    env['PYTHONDONTWRITEBYTECODE']='1'
    save(E/'environment.json',dict(tool=str(tool),cwd=str(cwd),toolchain=version,
        LEAN_PATH=env['LEAN_PATH'],source_search_paths=list(map(str,roots)),target_fallbacks=[],
        source_edit=False,author008_prefix_replaced_by_exact_root_accepted_peer=True))
    save(E/'source-resolution.json',{n:dict(source=str(p),sha256=sha(p),imports=headers[n]) for n,p in sorted(resolved.items())})
    save(E/'cache-provenance.json',cache)
    save(E/'accepted-receipts.json',receipts)
    save(E/'protected-manifests.json',protected)
    save(E/'prerequisite-selections.json',selections)
    save(E/'additional-accepted-native.json',added_accepted)
    save(E/'additional-native-not-prior-certified.json',new_native)
    save(R/'source-sha256.json',source_hashes)
    save(R/'SOURCE_FREEZE.json',dict(status='FROZEN_NONAUTHOR_TARGETS_BEFORE_FRESH_BUILD',
        sources={n:dict(source=str(p),sha256=sha(p),lines=len(p.read_text().splitlines()),imports=headers[n]) for n,p in fresh.items()},
        fresh_modules=NAMES,output_prefix=str(O),output_prefix_initially_empty=not any(O.iterdir()),
        whole_source_lines=926,mathematical_lines=896,auditor_lines=30,reference_rebuilds=[]))
    loader='''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames do
    liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
'''
    direct=sorted({n for m in NAMES for n in headers[m] if n not in NAMES})
    prior_input=''.join('import '+n+'\n' for n in direct)+loader
    target_names=', '.join('`'+n for n in NAMES)
    audit='import Audit009\n'+loader+'''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #['''+target_names+''']
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (n, ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if targets.contains m then
        if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial own declaration {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then throwError "implemented_by {n}"
        if ci matches .axiomInfo _ then throwError "Own axiom {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Disallowed axioms {n}: {axs}"
        liftIO <| IO.println s!"DECL\t{m}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
'''
    sig_names=['plane_actual_band','cutHomeomorph_targetBand','full_cut_shear_not_fold_compatible',
        'periodicCut_feet','periodicCut_generator','periodicCut_targetBand','periodicCut_central_band',
        'directionCut_fibers','ambient','ambient_generator','ambient_targetBand','ambient_correctedCandidate',
        'fillingHomeomorph','originalFilledHomeomorph','originalFilledHomeomorph_parent','originalFilledHomeomorph_cell']
    signatures='import Audit009\n'+'\n'.join('#check @Poincare4D.ClaspBandShear.'+n for n in sig_names)+'\n'
    for n,data in [('prior-loader.input',prior_input),('all-owned.input',audit),('public-signatures.input',signatures)]:
        (E/n).write_text(data); tracked.add(E/n)
    tracked.update([R/'SOURCE_FREEZE.json',R/'source-sha256.json',E/'environment.json'])
    before={str(p):sha(p) for p in sorted(tracked)}; save(E/'hashes-before.json',before)
    print('PREFLIGHT',len(resolved),'headers;',len(selections),'accepted peer objects;',len(added_accepted),'additional accepted native;',len(new_native),'native not previously certified;',len(before),'locked hashes',flush=True)
    runs=[]
    def run(stage,stdin=None,out=None):
        cmd=[str(tool),'-DautoImplicit=false','-DmaxHeartbeats=8000000']
        if out:
            assert not out.exists() and not out.is_symlink()
            cmd += ['--root='+str(A),str(fresh[stage]),'-o',str(out)]
        else: cmd+=['--stdin']
        t=time.monotonic(); q=subprocess.run(cmd,input=stdin,cwd=cwd,env=env,capture_output=True,text=True)
        log=q.stdout+q.stderr; (E/(stage+'.log')).write_text(log)
        d=dict(stage=stage,command=cmd,exit_code=q.returncode,seconds=round(time.monotonic()-t,3),warnings=log.count('warning:'),output_bytes=len(log.encode()))
        if out: d.update(source_sha256=sha(fresh[stage]),output=str(out),output_initially_absent=True,object_sha256=sha(out) if out.is_file() else None)
        runs.append(d); save(E/'runs.json',runs)
        print(stage,q.returncode,d['warnings'],d['output_bytes'],flush=True)
        assert q.returncode==0 and not d['warnings'] and 'error:' not in log,(stage,log)
        if out: assert not log,(stage,log)
        return log
    def loaders(log):
        d={}
        for line in log.splitlines():
            if line.startswith('LOAD\t'):
                _,n,p=line.split('\t'); assert n not in d
                d[n]=dict(selected_path=p,physical_object=str(Path(p).resolve()),sha256=sha(p))
        return d
    previous_loader=loaders(run('prior-loader',stdin=prior_input))
    assert set(previous_loader)==set(cache)
    for n,d in previous_loader.items():
        c=cache[n]; assert d==dict(selected_path=c['selected_path'],physical_object=c['physical_object'],sha256=c['object_sha256'])
    save(E/'prior-loader.json',previous_loader)
    for n in NAMES: run(n,out=O/(n+'.olean'))
    log=run('independent-all-owned',stdin=audit)
    actual=loaders(log); assert set(actual)==set(resolved)
    for n,d in actual.items():
        if n in fresh: assert d['selected_path']==d['physical_object']==str(O/(n+'.olean'))
        else: assert d==previous_loader[n]
    rows=[]
    for line in log.splitlines():
        if line.startswith('DECL\t'):
            _,m,n,i,p,a=line.split('\t')
            axs=[x.strip() for x in a.strip('[]').split(',') if x.strip()]
            rows.append(dict(module=m,name=n,internal=i=='true',private=p=='true',axioms=axs,
                own_axiom=False,unsafe=False,partial=False,implemented_by=False))
    assert len(rows)==len({r['name'] for r in rows})==182
    counts={n:sum(r['module']==n for r in rows) for n in NAMES}
    assert counts=={n:av['module_counts'][n]['all_compiled'] for n in NAMES}
    author_rows=read(A/'evidence/final/compiled-declarations.json')
    key=lambda d:(d['module'],d['name'],d['internal'],d['private'],sorted(d['axioms']))
    assert sorted(map(key,rows))==sorted(map(key,author_rows))
    save(E/'all-owned-declarations.json',rows)
    save(E/'author-census-comparison.json',dict(exact_name_flags_axiom_sets_match=True,all_owned=182,auditor_owned=counts['Audit009']))
    save(E/'actual-loader-provenance.json',{n:dict(**d,source=str(resolved[n]),source_sha256=sha(resolved[n])) for n,d in sorted(actual.items())})
    save(E/'fresh-object-artifacts.json',{n:{str(p):sha(p) for p in helper.family(O/(n+'.olean'))} for n in NAMES})
    (R/'ALL_OWNED_DECLARATIONS.tsv').write_text('module\tname\tprivate\tinternal\taxioms\n'+''.join('\t'.join([r['module'],r['name'],str(r['private']),str(r['internal']),','.join(r['axioms'])])+'\n' for r in rows))
    run('public-signatures',stdin=signatures)
    after={str(p):sha(p) for p in sorted(tracked)}; save(E/'hashes-after.json',after)
    assert before==after,('readonly drift',[p for p in before if before[p]!=after[p]])
    save(E/'native-verification.json',dict(status='NATIVE_PASS_PENDING_INDEPENDENT_MATHEMATICAL_REPORT',
        model='gpt-6.1-sol',reasoning_effort='max',independent_nonauthor_review=True,
        fresh_whole_sources=NAMES,fresh_source_count=7,source_lines=926,mathematical_lines=896,auditor_lines=30,
        mathematical_declarations=176,auditor_declarations=6,all_owned_declarations=len(rows),compiled_counts=counts,
        internal_count=sum(r['internal'] for r in rows),private_count=sum(r['private'] for r in rows),
        all_owned_std3_safety_pass=True,allowed_axioms=['propext','Classical.choice','Quot.sound'],
        observed_axioms=sorted({a for r in rows for a in r['axioms']}),whole_sources_zero_diagnostics=True,
        toolchain=version,actual_loader_count=len(actual),recursive_headers=len(resolved),header_loader_exact=True,
        accepted_research_prerequisite_objects=len(selections),old_native_modules_in_accepted008=6951,
        additional_accepted_native_modules=len(added_accepted),additional_native_not_prior_certified=len(new_native),
        reused_objects=len(cache),reused_native_objects=len(cache)-len(selections),
        author008_pending_text_corrected_by_peer_selection=True,source_edits=[],
        author_or_development_target_fallback=False,reference_rebuilds=[],old_declaration_reaudit=False,
        exact_author_owned_census_match=True,
        fresh_objects_equal_author_final={n:sha(O/(n+'.olean'))==av['object_sha256'][n] for n in NAMES},
        tracked_hash_count=len(before),before_after_hashes_unchanged=True,author_artifacts_unchanged=True,
        accepted_artifacts_and_previous_review_unchanged=True,mechanically_shared_gate_infrastructure=True,
        root_acceptance_performed=False,canonical_integration_performed=False,
        original_retained_torus_recognition_proved=False,final_framing_effect_proved=False,
        casson_standardness_proved=False,original_poincare_complete=False,
        write_scope=str(R),runs=runs,recorded_utc=datetime.now(timezone.utc).isoformat()))
    print('NATIVE PASS',len(rows),'owned;',len(actual),'loaded;',len(before),'unchanged hashes',flush=True)


if __name__=='__main__': main()
