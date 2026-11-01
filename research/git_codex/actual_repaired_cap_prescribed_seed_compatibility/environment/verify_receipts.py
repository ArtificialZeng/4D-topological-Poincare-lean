#!/usr/bin/env python3
import datetime,hashlib,json,pathlib,re,subprocess
r=pathlib.Path(__file__).resolve().parent.parent
repo=r.parents[2]
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
env=json.loads((r/'environment/environment.json').read_text())
parent=json.loads((r/'environment/parent_environment.json').read_text())
assert env['LEAN_PATH'].split(':')==[str(r/'objects')]+parent['LEAN_PATH'].split(':')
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
mods=['PrescribedSeedTarget', 'GivenCoordinatesZeroJet', 'GivenCoordinatesSeedCore', 'GivenCoordinatesSeedMain', 'SelectedSelfPairs', 'SelectedSelfCellRoom', 'SelectedOpenBranches', 'SelectedSelfPacket', 'GivenSeedPlumbingJets', 'GivenJetsSupportedFamily', 'GivenAssemblyCompatibility', 'GivenJetsGlobalCore', 'PrescribedSeedCore', 'PrescribedSeedMain', 'AuditPrescribedSeed']
rows=[binding(m,r,True) for m in mods]
freeze='99e65a518540214e18c18d7e4f2a90b46bf8d22e'
git_bytes(r/'source/PrescribedSeedTarget.lean',freeze)
raw_paths=subprocess.check_output(['git','-C',str(repo),'diff-tree','--no-commit-id','--name-only','-r',freeze,'--',str(r.relative_to(repo))],text=True).splitlines()
assert len(raw_paths)==10
for p in raw_paths:git_bytes(repo/p,freeze)
spec=repo/'research/git_codex/actual_repaired_cap_thickening_spec/SOURCE_PINS.json'
git_bytes(spec,'400d73d1a210038232cc72177c776fac63d639ff')
providers=[]
for old in json.loads(spec.read_text())['providers']:
    m=old['module'];s=pathlib.Path(old['source']);o=first(m)
    assert o==pathlib.Path(old['actual_first_object']) and sha(o)==old['object_sha256']
    assert sha(s)==old['source_sha256'];git_bytes(s,old['source_git_commit'])
    rp=pathlib.Path(old['existing_matching_receipt']);d=json.loads(rp.read_text())
    assert sha(rp)==old['receipt_sha256'] and d['exit_code']==0 and not d.get('watchdog_reason') and not d['timed_out']
    assert sha(s)==d['source_sha256']==d['source_sha256_after']==d['source_snapshot_sha256']==sha(d['source_snapshot'])
    assert sha(o)==d['olean_sha256']==sha(d['olean_path'])
    assert sha(d['log_path'])==d['log_sha256']
    provider_env=pathlib.Path(d.get('environment_snapshot',d['environment']))
    assert sha(provider_env)==d['environment_sha256']
    wrapper=s.parent.parent/'environment/build.py'
    if d.get('wrapper_sha256'):
        actual_wrapper=pathlib.Path(d.get('wrapper_snapshot',wrapper))
        assert sha(actual_wrapper)==d['wrapper_sha256']
        wrapper_note=dict(mode='HASH_BOUND_EXISTING_WRAPPER_OR_ARCHIVE',path=str(actual_wrapper),sha256=sha(actual_wrapper))
    else:
        wrapper_note=dict(mode='INHERITED_LEGACY_RECEIPT_HAS_NO_WRAPPER_HASH_FIELD',current_wrapper=str(wrapper),current_wrapper_sha256=sha(wrapper),
            limit='Source/object/snapshot/log/environment and recorded command are bound; no legacy wrapper-hash or fresh rebuild claim.')
    providers.append(dict(module=m,source=str(s),source_sha256=sha(s),first_object=str(o),object_sha256=sha(o),
        receipt=str(rp),receipt_sha256=sha(rp),source_git_commit=old['source_git_commit'],source_git_bytes_match=True,
        existing_source_to_object_receipt_retained=True,driver_provenance=wrapper_note,provider_environment=str(provider_env),provider_environment_sha256=sha(provider_env)))
assert len(providers)==49
aliases=[]
for m in ['NativeInteriorCharts','CapPairingCompletionCharts']:
    o=first(m);aliases.append(dict(module=m,first_object=str(o),object_sha256=sha(o),
        boundary='Exact inherited first provider retained; no alias or cache replacement or fresh library source-object receipt claim.'))
log=pathlib.Path(rows[-1]['log']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3',log)
assert g and int(g[6])==2 and int(g[7])==2
uses=re.findall(r'^USES (.+)$',log,re.M);assert len(uses)==len(set(uses))==int(g[5])
attempts=[]
for p in sorted((r/'build').glob('*.json')):
    d=json.loads(p.read_text())
    if 'module' not in d:continue
    assert sha(d['source_snapshot'])==d['source_snapshot_sha256']==d['source_sha256']==d['source_sha256_after']
    assert sha(d['log_path'])==d['log_sha256'] and sha(d['environment_snapshot'])==d['environment_sha256']==d['environment_sha256_after']
    assert d['wrapper_sha256']==sha(r/'environment/build.py')
    attempts.append(dict(receipt=str(p),receipt_sha256=sha(p),source_sha256=d['source_sha256'],exit_code=d['exit_code'],
        watchdog_reason=d['watchdog_reason'],warning_count=len(re.findall(r'(?m)^.*\.lean:\d+:\d+: warning:',pathlib.Path(d['log_path']).read_text()))))
v=dict(status='AUTHOR_COMPILED_ACTUAL_SAME_SELECTED_CELLS_NORMAL_SEED_GLOBAL_COMPATIBILITY',task='CX-REPAIRED-CAP-PRESCRIBED-SEED-COMPATIBILITY-20261101',
    at=datetime.datetime.now(datetime.timezone.utc).isoformat(),raw_freeze_commit=freeze,all_ten_raw_frozen_files_unchanged=raw_paths,
    source_spec='400d73d1a210038232cc72177c776fac63d639ff',lean_binary=env['lean'],lean_binary_sha256=sha(env['lean']),
    lean_version=subprocess.check_output([env['lean'],'--version'],text=True).strip(),accepted=rows,selected_providers=providers,inherited_alias_pins=aliases,
    owned=int(g[1]),private=int(g[2]),generated=int(g[3]),actual_closure=int(g[4]),actual_suppliers=uses,exact_targets=int(g[6]),literal_consumers=int(g[7]),
    standard_axioms=['propext','Classical.choice','Quot.sound'],all_attempts_retained=attempts,failed_attempts=sum(a['exit_code']!=0 for a in attempts),
    official_compiler_calls=len(attempts),warning_bearing_successful_attempts=sum(a['exit_code']==0 and a['warning_count']>0 for a in attempts),
    guard_hits=sum(bool(a['watchdog_reason']) for a in attempts),finite_guards_unchanged=True,environment_sha256=sha(r/'environment/environment.json'),
    actual_given_B_frame_integrated=True,actual_same_SF_cells_charts_radii_source_order=True,actual_selected_seed_G_free_frame=True,
    actual_full_global_physical_compatibility=True,actual_mixed_support_avoidance_of_selected_targets=True,
    whole_foot_final_H_jet_equal_B_frame=False,canonical_Gprime_frame_equal_B_frame=False,mixed_GH_matching_proved=False,
    original_only_factory_or_independent_Whitney_or_DET_or_Casson_or_original_theorem_complete=False,
    independent_semantic_review='PENDING: new packet is excluded from earlier independent66 review d92686cb',whole_library_rebuild=False,
    terminal_provider_fault='Original author stopped on usage limit. Root verified terminal/no live compiler before taking scope; corrected one Ne.symm elaboration error and completed actual Core/Main/Audit, without model restart/account/budget changes.')
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','owned','private','generated','actual_closure','exact_targets','literal_consumers','failed_attempts','guard_hits']},indent=2))
