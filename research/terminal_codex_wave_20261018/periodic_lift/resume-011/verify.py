"""Independent native-only finite-composition gate.
Mechanical parser/whole-build/ownership/hash plumbing reused from ROOT_ACCEPTED
periodic_lift/resume-010/verify.py, narrowed to one root-authored source.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib,json,os,re,subprocess,time
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
AUTHOR=ROOT/'research/parallel_codex/edwards_kirby_finite_composition'
MOD='LocalDeformationComposition'
AUDIT='IndependentFiniteCompositionAudit'
OBJECTS=HERE/'objects'
TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
VERSION='Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
rel=lambda p:str(Path(p).relative_to(ROOT))
def save(n,v):(HERE/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')

def clean(text):
    result = []
    offset = 0
    depth = 0
    while offset < len(text):
        if text.startswith('/-', offset):
            depth += 1
            offset += 2
        elif depth and text.startswith('-/', offset):
            depth -= 1
            offset += 2
        elif depth:
            offset += 1
        elif text.startswith('--', offset):
            end = text.find('\n', offset)
            offset = len(text) if end < 0 else end
            result.append('\n')
        else:
            result.append(text[offset])
            offset += 1
    return ''.join(result)


def imports(path):
    result = []
    prelude = False
    for line in clean(path.read_text()).splitlines():
        line = line.strip()
        if not line or line == 'module':
            continue
        if line == 'prelude':
            prelude = True
            continue
        match = re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)', line)
        if not match:
            break
        result.extend(match[1].split())
    if not prelude and 'Init' not in result:
        result.insert(0, 'Init')
    return result


def main():
    assert not OBJECTS.exists(), 'Fresh prefix must be initially absent'
    inputs=load(HERE/'SOURCE_FREEZE.json')
    assert inputs['status']=='FROZEN_SINGLE_ROOT_AUTHORED_FINITE_COMPOSITION'
    tracked={Path(__file__).resolve(),HERE/'SOURCE_FREEZE.json',TOOL}
    for key in ['author_final_freeze','author_verification','mechanical_gate','accepted_native_identity_manifest','root_accepted_prior_receipt']:
        p=ROOT/inputs[key]
        assert sha(p)==inputs[key+'_sha256']
        tracked.add(p)
    for label in ['author','previous']:
        snapshot=load(HERE/(label+'-before.json'))
        assert all(sha(ROOT/n)==expected for n,expected in snapshot.items())
        tracked.add(HERE/(label+'-before.json'))
        tracked.update(ROOT/n for n in snapshot)
    af=load(AUTHOR/'FINAL_FREEZE.json');av=load(AUTHOR/'evidence/verification.json')
    assert af['status']=='AUTHOR_FINAL_PASS_PENDING_INDEPENDENT_REVIEW'
    assert av['author_verification'] and not av['independent_mathematical_review'] and av['pass']
    for n,expected in af['files'].items():
        assert sha(AUTHOR/n)==expected
        tracked.add(AUTHOR/n)
    source=AUTHOR/(MOD+'.lean')
    assert sha(source)==af['source_sha256']==av['source_sha256']==inputs['sources'][MOD]['sha256']
    assert not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b',clean(source.read_text()))
    cfg=load(AUTHOR/'evidence/environment.json')
    assert Path(cfg['tool'])==TOOL
    oldpaths=list(map(Path,cfg['LEAN_PATH'].split(':')))
    assert oldpaths[0]==AUTHOR/'evidence/objects'
    loader=oldpaths[1:]
    assert all(not p.is_relative_to(ROOT/'research') for p in loader)
    assert all(not (p/(MOD+'.olean')).exists() for p in loader), 'Native target fallback'
    search=[Path(p) for p in cfg['source_search_paths'] if Path(p)!=AUTHOR]
    assert all(not p.is_relative_to(ROOT/'research') for p in search)
    oldcache=load(AUTHOR/'evidence/cache-reuse.json')
    oldactual=load(AUTHOR/'evidence/actual-loader.json')
    oldhashes=load(AUTHOR/'evidence/hashes-before.json')
    accepted_native=load(ROOT/inputs['accepted_native_identity_manifest'])
    audit=HERE/(AUDIT+'.lean')
    audit.write_text('''import LocalDeformationComposition
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  liftIO do
    for owner in env.header.moduleNames do IO.println s!"LOAD\\t{owner}\\t{← findOLean owner}"
  for (name,info) in env.constants.toList do
    if let some index := env.getModuleIdxFor? name then
      let owner := env.header.moduleNames[index.toNat]!
      if owner == `LocalDeformationComposition then
        let impl := (Lean.Compiler.getImplementedBy? env name).isSome
        if info.isAxiom || info.isUnsafe || info.isPartial || impl then
          throwError "Rejected declaration {name}"
        let axioms ← collectAxioms name
        unless axioms.all allowed.contains do throwError "Disallowed axioms {name}: {axioms}"
        count := count + 1
        liftIO <| IO.println s!"OWNED\\t{owner}\\t{name}\\t{isPrivateName name}\\t{name.isInternalDetail}\\t{info.isAxiom}\\t{info.isUnsafe}\\t{info.isPartial}\\t{impl}\\t{axioms}"
  unless count > 0 do throwError "Empty ownership census"
  liftIO <| IO.println s!"TOTAL\\t{count}"
#check EdwardsKirbyFiniteComposition.LocalDeformation
#check EdwardsKirbyFiniteComposition.LocalDeformation.trans
#check EdwardsKirbyFiniteComposition.LocalDeformation.transDomain_subset
#check EdwardsKirbyFiniteComposition.LocalDeformation.base_mem_transDomain
#check EdwardsKirbyFiniteComposition.LocalDeformation.trans_value
#check EdwardsKirbyFiniteComposition.LocalDeformation.trans_preserves
#check EdwardsKirbyFiniteComposition.LocalDeformation.trans_preserves_relation
#check EdwardsKirbyFiniteComposition.LocalDeformation.controlled_trans
#check EdwardsKirbyFiniteComposition.exists_finite_controlled_composition
#check EdwardsKirbyFiniteComposition.realExpansion
#check EdwardsKirbyFiniteComposition.two_expansions_move_one
''')
    tracked.add(audit)
    resolved={};order=[]
    def visit(name):
        if name in resolved:return
        if name==MOD:p=source
        elif name==AUDIT:p=audit
        else:
            fragment=Path(*name.split('.')).with_suffix('.lean')
            p=next((d/fragment for d in search if (d/fragment).is_file()),None)
            assert p,('Missing native source',name)
        resolved[name]=p.resolve()
        for dep in imports(p):visit(dep)
        order.append(name)
    visit(AUDIT)
    assert set(resolved)-{AUDIT}==set(oldactual)
    assert set(resolved)-{AUDIT,MOD}==set(oldcache)
    cache={}
    for name,p in sorted(resolved.items()):
        tracked.add(p)
        if name in [MOD,AUDIT]:continue
        fragment=Path(*name.split('.')).with_suffix('.olean')
        selected=next((d/fragment for d in loader if (d/fragment).is_file()),None)
        assert selected,('Missing native object',name)
        physical=selected.resolve();expected=oldcache[name]
        assert not physical.is_relative_to(ROOT/'research') and not p.is_relative_to(ROOT/'research')
        assert rel(p)==expected['source'] and sha(p)==expected['source_sha256']
        assert str(selected)==expected['selected_path']==oldactual[name]['selected_path']
        assert str(physical)==expected['resolved_path']==oldactual[name]['resolved_path']
        assert sha(physical)==expected['sha256']==oldactual[name]['sha256']
        # This is a subset identity comparison against an already accepted native
        # manifest, not a rebuild/recensus of the old research dependency closure.
        prev=accepted_native[name]
        assert prev['source']==rel(p) and prev['source_sha256']==sha(p)
        assert prev['resolved_path']==str(physical) and prev['sha256']==sha(physical)
        family=sorted({physical,*physical.parent.glob(physical.name+'.*'),*physical.parent.glob(physical.stem+'.ir*'),*physical.parent.glob(physical.stem+'.ilean')})
        family=[q for q in family if q.is_file()]
        assert {rel(q) for q in family}==set(expected['artifacts'])
        artifacts={rel(q):sha(q) for q in family}
        assert all(oldhashes[n]==value for n,value in artifacts.items())
        tracked.update(family)
        cache[name]=dict(source=rel(p),source_sha256=sha(p),selected_path=str(selected),resolved_path=str(physical),sha256=sha(physical),header_sha256=hashlib.sha256(physical.read_bytes()[:4096]).hexdigest(),artifacts=artifacts,provenance='Exact original native source/object family; matches author frozen provenance and ROOT_ACCEPTED010 native identity manifest; reused read-only, not rebuilt')
    for d in [ROOT/'stable435/formal',*search]:
        for n in ['lean-toolchain','lakefile.toml','lakefile.lean','lake-manifest.json']:
            p=d/n
            if p.is_file():
                tracked.add(p.resolve())
                if rel(p.resolve()) in oldhashes:assert sha(p)==oldhashes[rel(p.resolve())]
    save('real-headers.json',{n:rel(p) for n,p in resolved.items() if n!=AUDIT})
    save('real-import-edges.json',{n:imports(p) for n,p in resolved.items()})
    save('cache-reuse.json',cache)
    version=subprocess.check_output([str(TOOL),'--version'],text=True).strip();assert version==VERSION
    env=os.environ.copy()
    for n in ['LEAN_SYSROOT','LEAN_SRC_PATH']:env.pop(n,None)
    env['LEAN_PATH']=':'.join(map(str,[OBJECTS,*loader]))
    env['PATH']=str(TOOL.parent)+os.pathsep+env.get('PATH','')
    save('environment.json',dict(tool=str(TOOL),tool_sha256=sha(TOOL),toolchain=version,cwd=str(ROOT/'stable435/formal'),LEAN_PATH=env['LEAN_PATH'],source_search_paths=list(map(str,search)),fresh_module=MOD,author_target_fallbacks=[],research_prerequisite_prefixes=[],scope='One whole root-authored mathematical source freshly rebuilt; native pinned Mathlib/toolchain closure only. Earlier research/native closures are not rebuilt or reaudited.'))
    tracked.add(HERE/'environment.json')
    snapshot=lambda:{rel(p):sha(p) for p in sorted(tracked)}
    before=snapshot();save('hashes-before.json',before)
    print('PREFLIGHT PASS',len(cache),'native prerequisites;',len(before),'fixed hashes',flush=True)
    OBJECTS.mkdir();assert not list(OBJECTS.iterdir())
    runs=[]
    def run(stage,p,root,output=None,empty=False):
        command=[str(TOOL),'-DautoImplicit=false','--root='+str(root),str(p)]
        if output:
            assert not output.exists();command+=['-o',str(output)]
        start=time.monotonic();r=subprocess.run(command,cwd=ROOT/'stable435/formal',env=env,capture_output=True,text=True)
        log=r.stdout+r.stderr;(HERE/(stage+'.log')).write_text(log)
        item=dict(stage=stage,command=command,exit_code=r.returncode,seconds=round(time.monotonic()-start,3),diagnostic_bytes=len(log.encode()),warnings=log.count('warning:'))
        if output and output.is_file():item.update(output=rel(output),output_initially_absent=True,output_sha256=sha(output))
        runs.append(item);save('runs.json',runs)
        print(stage,r.returncode,len(log.encode()),flush=True)
        assert r.returncode==0 and 'warning:' not in log and 'error:' not in log,log
        if empty:assert log==''
        return log
    run(MOD,source,AUTHOR,OBJECTS/(MOD+'.olean'),True)
    object_hash=sha(OBJECTS/(MOD+'.olean'))
    log=run(AUDIT,audit,HERE,OBJECTS/(AUDIT+'.olean'))
    rows=[];actual={};total=None
    for line in log.splitlines():
        if line.startswith('LOAD\t'):
            _,name,filename=line.split('\t');assert name not in actual;actual[name]=filename
        elif line.startswith('OWNED\t'):
            _,owner,name,private,internal,ax,unsafe,partial,impl,axes=line.split('\t')
            assert ax==unsafe==partial==impl=='false'
            axioms=[a.strip() for a in axes.removeprefix('#[').removesuffix(']').split(',') if a.strip()]
            assert set(axioms)<={'propext','Classical.choice','Quot.sound'}
            rows.append(dict(module=owner,name=name,private=private=='true',internal=internal=='true',own_axiom=False,unsafe=False,partial=False,implemented_by=False,axioms=axioms))
        elif line.startswith('TOTAL\t'):total=int(line.split('\t')[1])
    save('compiled-declarations.json',sorted(rows,key=lambda r:r['name']))
    assert total==len(rows)==len({r['name'] for r in rows})==av['compiled_declarations']==65
    assert set(actual)==set(resolved)-{AUDIT}
    for n,filename in actual.items():
        if n==MOD:assert Path(filename)==OBJECTS/(MOD+'.olean') and not Path(filename).is_symlink() and sha(filename)==object_hash
        else:assert str(Path(filename).resolve())==cache[n]['resolved_path'] and sha(filename)==cache[n]['sha256']
    save('actual-loader.json',{n:dict(selected_path=p,resolved_path=str(Path(p).resolve()),sha256=sha(p)) for n,p in actual.items()})
    # Frozen author query is a separate cross-check, never represented as the
    # independent mathematical read or independent native audit above.
    authorlog=run('AuthorAllDeclarationsFresh',AUTHOR/'evidence/AllDeclarations.lean',AUTHOR/'evidence')
    def parse_author(lines):
        result=[]
        for line in lines.splitlines():
            if line.startswith('DECL\t'):
                _,module,name,internal,private,axes=line.split('\t')
                result.append(dict(module=module,name=name,internal=internal=='true',private=private=='true',axioms=sorted(a.strip() for a in axes.removeprefix('[').removesuffix(']').split(',') if a.strip())))
        return sorted(result,key=lambda r:r['name'])
    simple=sorted([dict(module=r['module'],name=r['name'],internal=r['internal'],private=r['private'],axioms=sorted(r['axioms'])) for r in rows],key=lambda r:r['name'])
    frozen_rows=load(AUTHOR/'evidence/all-compiled-declarations.json')
    frozen_lines='\n'.join('DECL\t'+'\t'.join(r) for r in frozen_rows)
    assert simple==parse_author(authorlog)==parse_author(frozen_lines)
    author_loaded={line.split('\t')[1]:line.split('\t')[2] for line in authorlog.splitlines() if line.startswith('LOAD\t')}
    assert author_loaded==actual
    save('author-census-comparison.json',dict(independent_count=len(rows),author_rerun_count=len(parse_author(authorlog)),author_frozen_count=len(frozen_rows),exact_names_private_internal_axioms_match=True,exact_loader_match=True,author_is_root=True,independent_review_not_author_audit=True))
    helper=HERE/'AuditHelperOwnership.lean'
    helper.write_text('''import IndependentFiniteCompositionAudit
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut count : Nat := 0
  for (name,_) in env.constants.toList do
    if let some index := env.getModuleIdxFor? name then
      if env.header.moduleNames[index.toNat]! == `IndependentFiniteCompositionAudit then
        count := count+1
  unless count==0 do throwError "Unexpected compiled helper declarations"
  liftIO <| IO.println s!"HELPER_TOTAL\\t{count}"
''')
    helperlog=run('AuditHelperOwnership',helper,HERE);assert helperlog=='HELPER_TOTAL\t0\n'
    after=snapshot();save('hashes-after.json',after);assert before==after
    for label in ['author','previous']:
        fixed=load(HERE/(label+'-before.json'));now={n:sha(ROOT/n) for n in fixed};save(label+'-after.json',now);assert now==fixed
    v=dict(status='INDEPENDENT_FRESH_GATE_PASS_PENDING_REPORT',pass_=True,independent_mathematical_review=True,independent_verification=True,author_verification=False,author_is_root=True,reviewer_authored_targets=[],model='gpt-6.1-sol',model_reasoning_effort='max',sources=inputs['sources'],fresh_sources=1,whole_source_zero_diagnostics=True,compiled_declaration_count=len(rows),internal_count=sum(r['internal'] for r in rows),private_count=sum(r['private'] for r in rows),all_compiled_owners_private_generated_public_checked=True,reviewer_compiled_helper_declarations=0,allowed_axioms=['propext','Classical.choice','Quot.sound'],actual_axioms=sorted({a for r in rows for a in r['axioms']}),own_axioms_unsafe_partial_implemented_by_rejected=True,native_collectAxioms_pass=True,native_safety_pass=True,all_stages_exit_zero=True,actual_loader_count=len(actual),author_expected_loader_count=av['actual_loader_count'],actual_loader_matches_real_headers=True,native_prerequisite_count=len(cache),native_identities_match_author_frozen_and_ROOT_ACCEPTED010=True,additional_native_dependencies=0,research_prerequisite_prefixes=[],target_fallback_excluded=True,final_fresh_prefix=str(OBJECTS),fresh_object_sha256=object_hash,author_certified_object_sha256=oldactual[MOD]['sha256'],fresh_object_equals_author_certified=object_hash==oldactual[MOD]['sha256'],tracked_hash_count=len(before),hashes_unchanged=True,author_files_unchanged=True,previous_files_unchanged=True,author_frozen_and_rerun_censuses_match_independent=True,mechanical_gate=inputs['mechanical_gate'],mechanical_gate_sha256=inputs['mechanical_gate_sha256'],scope='Conditional finite assembly of supplied actual local deformation operators: actual common original open domain and concatenation; arbitrary common ambient predicate; transitive original-value relation; only k<=n local operators for n+1 steps; genuine nonconstant example. No geometric handle/finite chart producer, global E-K, Lees, S2 or Poincare proof.',source_bugs=[],geometric_EK_proved=False,original_poincare_complete=False,toolchain=version,runs=runs,recorded_utc=datetime.now(timezone.utc).isoformat())
    v['pass']=v.pop('pass_');save('verification.json',v)
    print('INDEPENDENT FINITE COMPOSITION PASS',len(rows),len(actual),len(before),flush=True)

if __name__=='__main__':main()
