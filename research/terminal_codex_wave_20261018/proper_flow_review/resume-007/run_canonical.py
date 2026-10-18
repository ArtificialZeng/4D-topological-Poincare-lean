"""Actual default Lake target and new-only native follow-up, after promotion.

Old axiom evidence is reused; no old-universe declaration census is repeated.
This script does not repair any source or configuration on failure.
"""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,subprocess,sys,time
sys.dont_write_bytecode=True
from verify_stage import AUDIT
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[3]
FORMAL=ROOT/'stable435/formal'
TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
BASE=ROOT/'research/parallel_codex/edwards_kirby_finite_gluing/integration-image-reparam'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
def save(p,d):p.write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')

def main():
    promotion=load(HERE/'promotion.json')
    assert promotion['canonical_writes_performed']
    assert promotion['status']=='PRECISE_SOURCE_PROMOTION_DONE_PENDING_CANONICAL_LAKE_GATE'
    sf=load(HERE/'STAGED_FREEZE.json')
    for p,h in sf['files'].items():assert sha(HERE/p)==h
    ev=HERE/sf['staged_gate'];staged=load(ev/'verification.json')
    assert staged['pass_gate']
    mods={r['module']:r for r in promotion['sources']}
    old=load(HERE/'baseline/canonical779-source-hashes.json')
    assert len(list((FORMAL/'Poincare4D').rglob('*.lean')))==860
    for p,h in old.items():assert sha(ROOT/p)==h
    for r in mods.values():assert sha(ROOT/r['destination'])==r['candidate_sha256']
    assert sha(FORMAL/'Poincare4D.lean')==promotion['umbrella_sha256']
    env=os.environ.copy()
    for k in ['LEAN_SYSROOT','LEAN_SRC_PATH','LEAN_PATH']:env.pop(k,None)
    env['PATH']=str(TOOL.parent)+':'+env.get('PATH','');env['PYTHONDONTWRITEBYTECODE']='1'
    cmd=[str(TOOL.with_name('lake')),'build']
    assert not (HERE/'canonical-lake-build.json').exists()
    start=time.monotonic()
    with (HERE/'canonical-lake-build.log').open('w') as log:
        q=subprocess.run(cmd,cwd=FORMAL,env=env,stdout=log,stderr=subprocess.STDOUT,text=True)
    log=(HERE/'canonical-lake-build.log').read_text()
    warnings=[s for s in log.splitlines() if s.startswith('warning: ')]
    baseline_warnings={s for s in (BASE/'default-lake-build.log').read_text().splitlines() if s.startswith('warning: ')}
    new_sources={str(Path(r['destination']).relative_to('stable435/formal')) for r in mods.values()}
    new_warnings=[s for s in warnings if any(s.startswith('warning: '+p+':') for p in new_sources)]
    result=dict(command=cmd,cwd=str(FORMAL),research_path_removed=True,exit_code=q.returncode,
        seconds=round(time.monotonic()-start,3),warning_lines=warnings,
        new_mathematical_source_warnings=new_warnings,
        source_warnings_absent_from_accepted_baseline=[s for s in warnings if s not in baseline_warnings],
        sorry_warning_count=sum('sorry' in s.lower() for s in warnings),
        whole_build_zero_diagnostics=not bool(log),
        pass_build=q.returncode==0 and not new_warnings and not any('sorry' in s.lower() for s in warnings))
    save(HERE/'canonical-lake-build.json',result)
    assert result['pass_build'],log[-5000:]
    print('Canonical default Lake target PASS; native new-only gate follows.',flush=True)
    query=HERE/'CanonicalAudit.lean'
    query.write_text(AUDIT.replace('TARGET_MODULES',','.join('`'+n for n in mods)))
    ncmd=[str(TOOL.with_name('lake')),'env','lean','-DautoImplicit=false','-DmaxHeartbeats=8000000',
          '--root='+str(HERE),str(query)]
    start=time.monotonic();q=subprocess.run(ncmd,cwd=FORMAL,env=env,capture_output=True,text=True)
    text=q.stdout+q.stderr;(HERE/'canonical-native-all-owned.log').write_text(text)
    assert q.returncode==0 and 'error:' not in text and 'warning:' not in text,text[-5000:]
    loaded={};decl=[];endpoint=None
    for line in text.splitlines():
        if line.startswith('LOAD\t'):
            _,n,p=line.split('\t');loaded[n]=p
        elif line.startswith('DECL\t'):decl.append(json.loads(line.split('\t',1)[1]))
        elif line.startswith('ENDPOINT_META\t'):endpoint=json.loads(line.split('\t',1)[1])
    headers=load(HERE/'staged-source-headers.json')
    assert set(loaded)==set(headers)
    stage_decls=load(ev/'all-owned-declarations.json')
    def normalized(rows):
        return {r['name']:{**r,'axioms':sorted(r['axioms'])} for r in rows}
    assert normalized(decl)==normalized(stage_decls),'Stage/native ownership, flags or axioms differ'
    assert endpoint==load(ev/'endpoint-type-and-value.json'),'Endpoint type/value changed between staged and native'
    cache=load(HERE/'staged-cache-selections.json')
    seven=load(HERE/'additional-accepted-reference-inputs.json')
    actual={};reference_changes={}
    for n,selected in loaded.items():
        p=Path(selected);p=p if p.is_absolute() else FORMAL/p;p=p.resolve()
        h=sha(p)
        if n in mods or n=='Poincare4D':
            expected=FORMAL/'.lake/build/lib/lean'/Path(*n.split('.')).with_suffix('.olean')
            assert p==expected and not expected.is_symlink(),('canonical target fallback',n,p)
        elif n in seven:
            expected=ROOT/'stable435/differential-geometry/.lake/build/lib/lean'/Path(*n.split('.')).with_suffix('.olean')
            assert p==expected.resolve(),('unexpected native reference path',n,p)
            assert h==cache[n]['object_sha256'],('native reference bytes differ from accepted reference',n)
            reference_changes[n]=dict(accepted_physical_object=cache[n]['object'],native_physical_object=str(p),
                source=cache[n]['source'],source_sha256=cache[n]['source_sha256'],object_sha256=h,
                accepted_source_and_object_bytes_match=True)
        else:
            assert p==Path(cache[n]['object']) and h==cache[n]['object_sha256'],('old native object changed',n,p)
        actual[n]=dict(selected_path=selected,physical_object=str(p),sha256=h)
    inputs=load(ev/'hashes-after.json');unchanged={};expected_changes={}
    umbrella_cache=FORMAL/'.lake/build/lib/lean'
    for name,h in inputs.items():
        p=Path(name)
        if p.parent==umbrella_cache and p.name.startswith('Poincare4D.'):
            expected_changes[name]=dict(before=h,after=sha(p),reason='Rebuilt umbrella only')
        else:
            assert sha(p)==h,('readonly staged input changed',p)
            unchanged[name]=h
    for p,h in old.items():assert sha(ROOT/p)==h
    for r in mods.values():assert sha(ROOT/r['destination'])==r['candidate_sha256']
    save(HERE/'canonical-actual-loader.json',actual)
    save(HERE/'canonical-all-owned-declarations.json',decl)
    save(HERE/'canonical-endpoint-type-and-value.json',endpoint)
    save(HERE/'canonical-reference-path-changes.json',reference_changes)
    save(HERE/'canonical-unchanged-inputs.json',unchanged)
    save(HERE/'canonical-expected-umbrella-cache-changes.json',expected_changes)
    save(HERE/'canonical-verification.json',dict(pass_gate=True,
        recorded_utc=datetime.now(timezone.utc).isoformat(),command=ncmd,exit_code=0,
        seconds=round(time.monotonic()-start,3),actual_recursive_headers=len(loaded),
        new_owned=len(decl),stage_native_exact_owned_flags_axioms=True,endpoint_type_value_exact=True,
        old_canonical_sources_preserved=779,canonical_sources=860,
        canonical_names_from_accepted_old_plus_fresh_new=18901+len(decl),
        old_all_axioms_not_requeried=True,unchanged_inputs=len(unchanged),
        actual_default_lake_target_pass=True,root_acceptance_separate=True,
        independent_semantic_review_not_repeated=True,original_poincare_formalization_complete=False))
    print('Canonical native PASS: all'+str(len(decl))+' new declarations; 779 old sources preserved.',flush=True)

if __name__=='__main__':main()
