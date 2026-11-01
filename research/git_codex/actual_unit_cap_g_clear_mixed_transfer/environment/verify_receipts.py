#!/usr/bin/env python3
"""Bind actual own g-clear/mixed-transfer source, receipts, raw and selected suppliers."""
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
    row=dict(module=m,source=str(s),source_sha256=sha(s),receipt=str(p),receipt_sha256=sha(p),
        source_snapshot=d['source_snapshot'],log=d['log_path'],log_sha256=d['log_sha256'],
        first_object=str(o),object_sha256=sha(o),environment_snapshot=d['environment_snapshot'],
        environment_sha256=d['environment_sha256'],wrapper_sha256=d['wrapper_sha256'],historical_warning_count=warnings)
    return row
mods=['UnitGClearTarget','UnitGClearRoom','UnitGClearMixed','UnitGClearMain','AuditUnitGClear']
rows=[binding(m,r,True) for m in mods]
freeze='407ff8330dd5e25139b18aaa7fdaea7b9a516625'
target=r/'source/UnitGClearTarget.lean'
assert subprocess.check_output(['git','-C',str(repo),'show',freeze+':'+str(target.relative_to(repo))])==target.read_bytes()
providers=[]
for m in ['UnitBoundaryPolarMain','PolarRoomCore','PolarLocalIFT','PolarJetCore','UnitBoundaryPolarTarget','UnitCapInsertionTarget','UnitCapInsertionMain','UnitPolarTwistTarget']:
    o=first(m);scope=o.parent.parent;row=binding(m,scope)
    s=pathlib.Path(row['source']);sr=next(p for p in s.parents if (p/'.git').exists())
    pin=subprocess.check_output(['git','-C',str(sr),'log','-1','--format=%H','--',str(s.relative_to(sr))],text=True).strip()
    assert pin and subprocess.check_output(['git','-C',str(sr),'show',pin+':'+str(s.relative_to(sr))])==s.read_bytes()
    row.update(actual_source_git_commit=pin,source_git_bytes_match=True,existing_provider_not_rebuilt=True)
    providers.append(row)
mathlib=pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib')
official=[]
for m in ['Mathlib.Topology.Compactness.Compact','Mathlib.Topology.Separation.Basic','Mathlib.Geometry.Manifold.MFDeriv.Basic']:
    s=mathlib/(m.replace('.','/')+'.lean');o=first(m)
    official.append(dict(module=m,source=str(s),source_sha256=sha(s),first_object=str(o),object_sha256=sha(o),
        boundary='Inherited official shared/prebuilt library object. Current source/object pinned; no fresh library source-to-object rebuild receipt claimed.'))
aliases=[]
for m in ['NativeInteriorCharts','CapPairingCompletionCharts']:
    o=first(m);aliases.append(dict(module=m,first_object=str(o),object_sha256=sha(o),boundary='Inherited exact first provider retained; no alias/cache replacement or fresh library rebuild.'))
log=pathlib.Path(rows[-1]['log']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3',log)
assert g
uses=re.findall(r'^USES (.+)$',log,re.M)
assert len(uses)==len(set(uses))==int(g[5]) and int(g[6])==2 and int(g[7])==1
attempts=[]
for p in sorted((r/'build').glob('*.json')):
    d=json.loads(p.read_text());assert sha(d['source_snapshot'])==d['source_snapshot_sha256']==d['source_sha256']
    assert sha(d['log_path'])==d['log_sha256'] and sha(d['environment_snapshot'])==d['environment_sha256']
    attempts.append(dict(receipt=str(p),receipt_sha256=sha(p),source_sha256=d['source_sha256'],exit_code=d['exit_code'],watchdog_reason=d['watchdog_reason']))
v=dict(status='AUTHOR_COMPILED_ACTUAL_G_CLEAR_ROOM_AND_SAME_L_MIXED_TRANSFER',task='CX-UNIT-CAP-G-CLEAR-MIXED-TRANSFER-20261101',at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    raw_freeze_commit=freeze,accepted=rows,selected_providers=providers,official_library_pins=official,inherited_alias_pins=aliases,
    owned=int(g[1]),private=int(g[2]),generated=int(g[3]),actual_closure=int(g[4]),actual_suppliers=uses,exact_targets=int(g[6]),literal_consumers=int(g[7]),
    standard_axioms=['propext','Classical.choice','Quot.sound'],all_attempts_retained=attempts,failed_attempts=sum(a['exit_code']!=0 for a in attempts),
    guard_hits=sum(bool(a['watchdog_reason']) for a in attempts),finite_guards_unchanged=True,environment_sha256=sha(r/'environment/environment.json'),
    actual_g_clear_room_constructed_from_original_compact_image=True,same_L_true_mixed_relation_and_actual_native_germs=True,actual_mixed_pair_set_equality=True,actual_mixed_native_derivative_equality=True,
    arbitrary_chosen_L_or_U_modified_to_force_clearance=False,new_self_incidence_or_full_ledger_supplied=False,integer_shift_or_zero_proved=False,original_theorem_complete=False,
    independent_semantic_review='NOT_PERFORMED_BY_AUTHOR; author must not independently accept own proof',whole_library_rebuild=False,
    inherited_compatibility_cache_limits='Existing degree compatibility objects and NativeInteriorCharts/CapPairingCompletionCharts provenance retained; no fresh source-to-object receipt asserted for shared cached libraries.')
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','owned','private','generated','actual_closure','exact_targets','literal_consumers','failed_attempts','guard_hits']},indent=2))
