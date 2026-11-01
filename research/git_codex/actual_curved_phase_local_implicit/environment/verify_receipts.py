#!/usr/bin/env python3
import datetime,hashlib,json,pathlib,re,subprocess
r=pathlib.Path(__file__).resolve().parent.parent
repo=r.parents[2]
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
env=json.loads((r/'environment/environment.json').read_text())
parent=json.loads((r/'environment/parent_environment.json').read_text())
assert env['LEAN_PATH'].split(':')==[str(r/'objects'),str(r/'source')]+parent['LEAN_PATH'].split(':')
assert env['watchdog']==parent['watchdog'] and env['explicit_module_aliases']==parent['explicit_module_aliases']
assert env['watchdog']['timeout_seconds']==240 and env['watchdog']['rss_limit_bytes']==8589934592
paths=list(map(pathlib.Path,env['LEAN_PATH'].split(':')))
def first(m):
    frag=m.replace('.','/')+'.olean'
    return next(p/frag for p in paths if (p/frag).exists())
def git_bytes(p,pin):
    gr=next(a for a in p.parents if (a/'.git').exists())
    assert subprocess.check_output(['git','-C',str(gr),'show',pin+':'+str(p.relative_to(gr))])==p.read_bytes()
    return gr
def binding(m,scope,own=False):
    s=scope/'source'/(m+'.lean');o=first(m)
    candidates=[]
    for p in (scope/'build').glob(m+'-*.json'):
        d=json.loads(p.read_text())
        if d['exit_code']==0 and d['source_sha256']==sha(s) and d.get('olean_sha256')==sha(o):candidates.append((p,d))
    assert candidates,('no actual current receipt',m)
    p,d=max(candidates,key=lambda x:x[0].name)
    assert sha(s)==d['source_sha256_after']==sha(d['source_snapshot'])==d['source_snapshot_sha256']
    assert sha(d['log_path'])==d['log_sha256'] and sha(d['olean_path'])==sha(o)
    assert sha(d['environment_snapshot'])==d['environment_sha256']
    assert sha(scope/'environment/build.py')==d['wrapper_sha256']
    assert not d['watchdog_reason'] and not d['timed_out']
    log=pathlib.Path(d['log_path']).read_text()
    assert not re.search('error:|sorryAx',log)
    warnings=len(re.findall(r'(?m)^.*\.lean:\d+:\d+: warning:',log))
    if own:
        assert warnings==0 and o==r/'objects'/(m+'.olean')
        assert sha(r/'environment/environment.json')==d['environment_sha256']==d['environment_sha256_after']
        assert '-DmaxHeartbeats=8000000' in d['command'] and d['raw_exit_code']==0
        assert not any((pathlib.Path(p)/(m+'.olean')).exists() for p in parent['LEAN_PATH'].split(':'))
    return dict(module=m,source=str(s),source_sha256=sha(s),receipt=str(p),receipt_sha256=sha(p),
        source_snapshot=d['source_snapshot'],log=d['log_path'],log_sha256=d['log_sha256'],
        first_object=str(o),object_sha256=sha(o),environment_snapshot=d['environment_snapshot'],
        environment_sha256=d['environment_sha256'],wrapper_sha256=d['wrapper_sha256'],historical_warning_count=warnings)
mods=['CurvedLocalTarget','CurvedLocalLinear','CurvedLocalCore','CurvedLocalMain','AuditCurvedLocal']
rows=[binding(m,r,True) for m in mods]
freeze='d41117d78d7cf2f0f194e90650c5e4d52e9ffe72'
git_bytes(r/'source/CurvedLocalTarget.lean',freeze)
raw_paths=subprocess.check_output(['git','-C',str(repo),'diff-tree','--no-commit-id','--name-only','-r',freeze,'--',str(r.relative_to(repo))],text=True).splitlines()
assert len(raw_paths)==10
for p in raw_paths:git_bytes(repo/p,freeze)
providers=[]
phase_pin='74aa4378f4e5ffcfc6879c141156315758f7376e'
for m in ['CurvedPhaseTarget','CurvedPhaseAlgebra','CurvedPhaseJet','CurvedPhaseMain']:
    o=first(m);scope=o.parent.parent;row=binding(m,scope)
    s=pathlib.Path(row['source']);git_bytes(s,phase_pin)
    row.update(actual_source_git_commit=phase_pin,source_git_bytes_match=True,existing_provider_not_rebuilt=True)
    providers.append(row)
mathlib=pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib')
mathlib_pin=subprocess.check_output(['git','-C',str(mathlib),'rev-parse','HEAD'],text=True).strip()
official=[]
for m in ['Mathlib.Analysis.Calculus.ImplicitContDiff','Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain','Mathlib.Analysis.Normed.Operator.BoundedLinearMaps','Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible','Mathlib.Analysis.Calculus.ContDiff.Defs']:
    s=mathlib/(m.replace('.','/')+'.lean');o=first(m)
    assert subprocess.check_output(['git','-C',str(mathlib),'show',mathlib_pin+':'+str(s.relative_to(mathlib))])==s.read_bytes()
    official.append(dict(module=m,source=str(s),source_sha256=sha(s),first_object=str(o),object_sha256=sha(o),
        official_source_commit=mathlib_pin,official_source_git_bytes_match=True,
        boundary='Inherited official shared/prebuilt object. Current source/object pinned; no fresh library source-to-object rebuild receipt claimed.'))
aliases=[]
for m in ['NativeInteriorCharts','CapPairingCompletionCharts']:
    o=first(m);aliases.append(dict(module=m,first_object=str(o),object_sha256=sha(o),
        boundary='Inherited exact first provider retained; no alias/cache replacement or fresh library rebuild.'))
log=pathlib.Path(rows[-1]['log']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3',log)
assert g
uses=re.findall(r'^USES (.+)$',log,re.M)
assert len(uses)==len(set(uses))==int(g[5]) and int(g[6])==1 and int(g[7])==1
attempts=[]
for p in sorted((r/'build').glob('*.json')):
    d=json.loads(p.read_text())
    assert sha(d['source_snapshot'])==d['source_snapshot_sha256']==d['source_sha256']==d['source_sha256_after']
    assert sha(d['log_path'])==d['log_sha256'] and sha(d['environment_snapshot'])==d['environment_sha256']==d['environment_sha256_after']
    assert d['wrapper_sha256']==sha(r/'environment/build.py')
    attempts.append(dict(receipt=str(p),receipt_sha256=sha(p),source_sha256=d['source_sha256'],exit_code=d['exit_code'],
        watchdog_reason=d['watchdog_reason'],warning_count=len(re.findall(r'(?m)^.*\.lean:\d+:\d+: warning:',pathlib.Path(d['log_path']).read_text()))))
v=dict(status='AUTHOR_COMPILED_ACTUAL_COMMON_EPSILON_LOCAL_CURVED_PHASE_ROOT_UNIQUE_TRANSVERSE',task='CX-CURVED-PHASE-LOCAL-IMPLICIT-20261101',
    at=datetime.datetime.now(datetime.timezone.utc).isoformat(),raw_freeze_commit=freeze,all_ten_raw_frozen_files_unchanged=raw_paths,
    lean_binary=env['lean'],lean_binary_sha256=sha(env['lean']),lean_version=subprocess.check_output([env['lean'],'--version'],text=True).strip(),
    phase_proof_commit=phase_pin,accepted=rows,selected_providers=providers,official_library_pins=official,inherited_alias_pins=aliases,
    owned=int(g[1]),private=int(g[2]),generated=int(g[3]),actual_closure=int(g[4]),actual_suppliers=uses,exact_targets=int(g[6]),literal_consumers=int(g[7]),
    standard_axioms=['propext','Classical.choice','Quot.sound'],all_attempts_retained=attempts,failed_attempts=sum(a['exit_code']!=0 for a in attempts),
    official_compiler_calls=len(attempts),warning_bearing_successful_attempts=sum(a['exit_code']==0 and a['warning_count']>0 for a in attempts),
    guard_hits=sum(bool(a['watchdog_reason']) for a in attempts),finite_guards_unchanged=True,environment_sha256=sha(r/'environment/environment.json'),
    actual_common_parameter_IFT=True,actual_root_and_local_uniqueness=True,actual_partial_fderiv_invertible=True,
    actual_branch_C_infinity_at_zero=True,actual_branch_C1_on_entire_parameter_interval=True,
    smallness_independent_of_integer_frequency=True,global_circle_phase_uniqueness=False,all_frequency_source_count=False,
    independent_Whitney_or_DET_or_Casson_or_original_theorem_complete=False,
    independent_semantic_review='PENDING substantive geometric assembly; no author self-acceptance',whole_library_rebuild=False,
    inherited_compatibility_cache_limits='Exact parent aliases and first cached providers retained, no fresh shared library source-to-object receipt asserted.')
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','owned','private','generated','actual_closure','exact_targets','literal_consumers','failed_attempts','guard_hits']},indent=2))
