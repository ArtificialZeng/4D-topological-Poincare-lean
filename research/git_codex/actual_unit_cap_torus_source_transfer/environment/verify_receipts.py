#!/usr/bin/env python3
"""Read-only provider checks; writes only this packet's VERIFICATION.json."""
import datetime,hashlib,json,pathlib,re,subprocess
shared_raw='165500ecf9bacfc07fcd7e15bf892f2f8fbc9d5f'
physical_pin='eee687281336fe3d1984558d341c01e5cc171404'
general_pin='5d7e4193b251a21505a4a0623bbe4a87a2474f6d'
r=pathlib.Path(__file__).resolve().parent.parent
repo=r.parents[2]
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
env=json.loads((r/'environment/environment.json').read_text())
parent=json.loads((r/'environment/parent_environment.json').read_text())
assert env['LEAN_PATH'].split(':')==[str(r/'objects'),str(r/'source')]+parent['LEAN_PATH'].split(':')
assert env['explicit_appended_compact_control_providers']==parent['explicit_appended_compact_control_providers']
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
mods=['TorusSourceTransferTarget','TorusSourceGeometry','TorusSourceImage','TorusSourceTransferMain','AuditTorusSourceTransfer']
rows=[binding(m,r,True) for m in mods]
freeze='bb1e79cef9e27d5dbf23543d67ab25a029b8f47f'
git_bytes(r/'source/TorusSourceTransferTarget.lean',freeze)
raw_paths=subprocess.check_output(['git','-C',str(repo),'diff-tree','--no-commit-id','--name-only','-r',freeze,'--',str(r.relative_to(repo))],text=True).splitlines()
assert len(raw_paths)==10
for p in raw_paths:git_bytes(repo/p,freeze)
providers=[]
physical=['UnitCurvedTorusTarget','UnitCurvedTorusAlgebra','UnitCurvedTorusChart','UnitCurvedTorusCore','UnitCurvedTorusAdded','UnitCurvedTorusMain']
general=['GeneralPhaseTarget','GeneralPhaseMain']
selected=['GenuineTorusCountTarget']+physical+general+['UnitCapInsertionTarget','UnitPolarTwistTarget','UnitPolarTwistCore','UnitPolarFitting','UnitBoundaryPolarTarget']
for m in selected:
    o=first(m);scope=o.parent.parent;row=binding(m,scope)
    s=pathlib.Path(row['source']);gr=next(p for p in s.parents if (p/'.git').exists())
    pin=subprocess.check_output(['git','-C',str(gr),'log','-1','--format=%H','--',str(s.relative_to(gr))],text=True).strip()
    assert pin;git_bytes(s,pin)
    if m=='GenuineTorusCountTarget':git_bytes(s,shared_raw)
    if m in physical:git_bytes(s,physical_pin)
    if m in general:git_bytes(s,general_pin)
    row.update(actual_source_git_commit=pin,source_git_bytes_match=True,existing_provider_not_rebuilt=True)
    if m=='GenuineTorusCountTarget':row['root_shared_definitions_raw_commit']=shared_raw
    if m in physical:row['actual_physical_incidence_proof_commit']=physical_pin
    if m in general:row['actual_general_phase_parent_commit']=general_pin
    providers.append(row)
mathlib=pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib')
mathlib_pin=subprocess.check_output(['git','-C',str(mathlib),'rev-parse','HEAD'],text=True).strip()
official=[]
for m in ['Mathlib.Logic.Equiv.Set','Mathlib.SetTheory.Cardinal.Finite','Mathlib.Topology.Maps.Basic']:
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
assert 'NO_MODEL_OR_PHYSICAL_COUNT_SUCCESS_RAW_IN_ACTUAL_CLOSURE' in log
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3',log)
assert g
uses=re.findall(r'^USES (.+)$',log,re.M)
assert len(uses)==len(set(uses))==int(g[5]) and int(g[6])==2 and int(g[7])==2
attempts=[]
for p in sorted((r/'build').glob('*.json')):
    d=json.loads(p.read_text())
    assert sha(d['source_snapshot'])==d['source_snapshot_sha256']==d['source_sha256']==d['source_sha256_after']
    assert sha(d['log_path'])==d['log_sha256'] and sha(d['environment_snapshot'])==d['environment_sha256']==d['environment_sha256_after']
    assert d['wrapper_sha256']==sha(r/'environment/build.py')
    attempts.append(dict(receipt=str(p),receipt_sha256=sha(p),source_sha256=d['source_sha256'],exit_code=d['exit_code'],
        watchdog_reason=d['watchdog_reason'],warning_count=len(re.findall(r'(?m)^.*\.lean:\d+:\d+: warning:',pathlib.Path(d['log_path']).read_text()))))
v=dict(status='AUTHOR_COMPILED_ACTUAL_SAME_L_PHYSICAL_TORUS_SOURCE_IMAGE_TRANSFER',task='CX-UNIT-CAP-TORUS-SOURCE-TRANSFER-20261101',
    at=datetime.datetime.now(datetime.timezone.utc).isoformat(),raw_freeze_commit=freeze,all_ten_raw_frozen_files_unchanged=raw_paths,
    lean_binary=env['lean'],lean_binary_sha256=sha(env['lean']),
    lean_version=subprocess.check_output([env['lean'],'--version'],text=True).strip(),
    root_shared_definitions_raw_commit=shared_raw,physical_incidence_proof_commit=physical_pin,general_phase_parent_commit=general_pin,accepted=rows,selected_providers=providers,official_library_pins=official,inherited_alias_pins=aliases,
    owned=int(g[1]),private=int(g[2]),generated=int(g[3]),actual_closure=int(g[4]),actual_suppliers=uses,exact_targets=int(g[6]),literal_consumers=int(g[7]),
    standard_axioms=['propext','Classical.choice','Quot.sound'],all_attempts_retained=attempts,failed_attempts=sum(a['exit_code']!=0 for a in attempts),
    official_compiler_calls=len(attempts),warning_bearing_successful_attempts=sum(a['exit_code']==0 and a['warning_count']>0 for a in attempts),
    guard_hits=sum(bool(a['watchdog_reason']) for a in attempts),finite_guards_unchanged=True,environment_sha256=sha(r/'environment/environment.json'),
    all_unit_beta_without_realpart_or_epsilon_smallness=True,same_L_data_unchanged=True,
    actual_physical_sources_equal_literal_model=True,whole_rectangle_actual_physical_point_injective=True,
    literal_identity_source_model_equivalence=True,actual_physical_point_model_image_equivalence=True,
    finite_iff_and_Nat_card_transfer_include_empty_and_infinite=True,successful_count_raw_excluded_from_actual_closure=True,
    numerical_natAbs_count_proved=False,ambient_torus_transverse_difference_proved=False,wholecap_clearance_proved=False,
    integer_zero_or_Whitney_or_original_theorem_proved=False,
    independent_semantic_review='NOT_PERFORMED_BY_AUTHOR; author must not independently accept own proof',whole_library_rebuild=False,
    inherited_compatibility_cache_limits='Existing compatibility objects and NativeInteriorCharts/CapPairingCompletionCharts first providers retained; no fresh source-to-object receipt asserted for shared cached libraries.')
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','owned','private','generated','actual_closure','exact_targets','literal_consumers','failed_attempts','guard_hits']},indent=2))
