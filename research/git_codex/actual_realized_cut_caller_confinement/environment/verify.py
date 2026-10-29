#!/usr/bin/env python3
"""Reproduce own official bindings and explicit additive old-module repair."""
from pathlib import Path
import datetime,hashlib,json,re,subprocess
scope=Path(__file__).resolve().parents[1]
repo=scope.parents[2]
H=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
J=lambda p:json.loads(Path(p).read_text())
c=J(scope/'environment/environment.json')
a=J(scope/'environment/dependency_additions.json')
p=J(scope/'environment/parent_environment.json')
assert H(scope/'environment/parent_environment.json')==a['parent_sha256']==H(a['parent'])
assert H(scope/'environment/old_realcut_environment.json')==a['old_supplier_environment_sha256']==H(a['old_supplier_environment'])
assert c['LEAN_PATH'].split(':')==a['unique_prefixes_added']+p['LEAN_PATH'].split(':')+a['old_provider_paths_appended']
aliases=J(scope/'environment/compatibility_aliases.json')
for k,v in p.get('explicit_module_aliases',{}).items():assert c['explicit_module_aliases'][k]==v
assert set(c['explicit_module_aliases'])==set(p.get('explicit_module_aliases',{}))|set(aliases)
assert H(scope/'environment/build.py')==H(Path(a['parent']).parent/'build.py')
def resolve(module,paths=None):
    return next(Path(x)/(module+'.olean') for x in (paths or c['LEAN_PATH'].split(':')) if (Path(x)/(module+'.olean')).is_file())
first=resolve('NativeInteriorCharts')
assert first==resolve('NativeInteriorCharts',p['LEAN_PATH'].split(':'))
assert not (scope/'objects/NativeInteriorCharts.olean').exists()
for name,e in aliases.items():
    assert c['explicit_module_aliases'][name]==e
    assert H(e['original_object'])==e['sha256']==H(resolve(name))
    assert H(e['original_source'])==e['source_sha256']==H(e['source_snapshot'])==e['source_snapshot_sha256']
    assert H(e['original_receipt'])==e['receipt_sha256'] and H(e['original_log'])==e['original_log_sha256']
    r=J(e['original_receipt']);assert r['exit_code']==0 and r['olean_sha256']==e['sha256'] and r['source_sha256']==e['source_sha256']

def verify(receipt,own=False,load_name=None):
    d=J(receipt);assert d['exit_code']==0 and not d.get('timed_out') and not d.get('watchdog_reason') and not d.get('error')
    module=d['module'];root=Path(d['cwd']);source=root/'source'/(module+'.lean')
    checks={
      'source_current':H(source)==d['source_sha256']==d['source_sha256_after'],
      'snapshot':H(d['source_snapshot'])==d['source_snapshot_sha256']==d['source_sha256'],
      'log':H(d['log_path'])==d['log_sha256'],
      'object':H(d['olean_path'])==d['olean_sha256'],
      'environment_recorded':H(d['environment'])==d['environment_sha256'] or (bool(d.get('environment_snapshot')) and H(d['environment_snapshot'])==d['environment_sha256']),
      'first_provider_exact':H(resolve(load_name or module))==d['olean_sha256'],
    }
    if own:
      assert root==scope
      checks.update({
       'environment_after':d['environment_sha256_after']==d['environment_sha256'],
       'own_environment_current':H(d['environment'])==d['environment_sha256'],
       'environment_archive':H(d['environment_snapshot'])==d['environment_sha256'],
       'wrapper':H(scope/'environment/build.py')==d['wrapper_sha256'],
       'zero_errors_warnings':not re.search(r'(?:warning:|error:)',Path(d['log_path']).read_text()),
       'no_placeholder_forbidden_source':not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implementedBy)\b',source.read_text()),
      })
    assert all(checks.values()),(str(receipt),checks)
    return {'module':module,'historical_environment_current_matches':H(d['environment'])==d['environment_sha256'],'historical_environment_archive':d.get('environment_snapshot'),'receipt':str(receipt),'receipt_sha256':H(receipt),'source_sha256':H(source),'object_sha256':H(d['olean_path']),'checks':checks,'fresh_compile':own}
final_names=['RealizedCutInsideOpenTarget-007','RealizedCutInsideOpenCore-005','CallerCutOriginalContextCheck-001','AuditRealizedCutInsideOpen-003']
final=[verify(scope/'build'/(n+'.json'),True) for n in final_names]
raw=subprocess.check_output(['git','show','6a3b6ea01:research/git_codex/actual_realized_cut_caller_confinement/source/RealizedCutInsideOpenTarget.lean'],cwd=repo)
assert raw==(scope/'source/RealizedCutInsideOpenTarget.lean').read_bytes()
log=(scope/'build/AuditRealizedCutInsideOpen-003.log').read_text()
m=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',log);assert m
assert len(re.findall(r'^SUPPLIED ',log,re.M))==1
assert 'STD3 #[propext, Classical.choice, Quot.sound]' in log
assert 'EXACT_EXISTING_PROVIDER' in log and 'PRESERVED' in log
assert aliases=={}
reused=J(scope/'environment/reused_completion_chart_module.json')
assert c['explicit_reused_completion_chart_module']==reused
assert H(reused['source'])==reused['source_sha256']==H(reused['old_source'])
assert H(reused['source_snapshot'])==reused['source_snapshot_sha256']==reused['source_sha256']
assert H(reused['object'])==reused['object_sha256']==H(resolve('CapPairingCompletionCharts'))
assert H(reused['receipt'])==reused['receipt_sha256']
supplier_specs=[
 (scope.parent/'actual_realized_plumbing_cut','RealizedCutCore',None),
 (scope.parent/'actual_realized_plumbing_cut','RealizedCutTarget',None),
 (Path('/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_immersed_normal_thickening'),'ConstructedNormalFamily',None),
 (Path('/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_global_plumbing_compatibility'),'GlobalPlumbingTarget',None),
 (Path('/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_plumbing_collision_classification'),'PlumbingCollisionQuotientTarget',None),
 (scope.parent/'actual_compression_cap_pairing','CapPairingCompletionCharts',None),
 (scope.parent/'actual_original_supported_whole_image_sdr','OriginalWholeImageSDRForget',None),
]
suppliers=[]
for root,module,load in supplier_specs:
    source=root/'source'/(module+'.lean')
    receipt=next(x for x in sorted((root/'build').glob(module+'-*.json'),reverse=True) if J(x)['exit_code']==0 and J(x)['source_sha256']==H(source))
    suppliers.append(verify(receipt,False,load))
version=subprocess.check_output([c['lean'],'--version'],text=True).strip();assert 'version 4.35.0,' in version
r={
 'task':'CX-REALIZED-CUT-CALLER-CONFINEMENT',
 'status':'AUTHOR_VERIFIED_SAME_G_FULL_REALIZED_QUOTIENT_INSIDE_ARBITRARY_OPEN_CALLER',
 'verified_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'lean_version':version,'raw_freeze_commit':'6a3b6ea010ef967bcacbcc1829c02892158d36bb',
 'raw_sha256':hashlib.sha256(raw).hexdigest(),'raw_unchanged_since_freeze':True,
 'owned_declarations':int(m[1]),'private_declarations':int(m[2]),'generated_declarations':int(m[3]),'actual_proof_closure':int(m[4]),
 'allowed_axioms':['propext','Classical.choice','Quot.sound'],'literal_raw_types':1,
 'required_actual_suppliers':len(re.findall(r'^USES ',log,re.M)),
 'final_builds':final,'source_bound_existing_suppliers':suppliers,
 'environment_additions':a,'active_additive_aliases':aliases,'exact_existing_completion_chart_provider':reused,'rejected_alias_history':'environment/rejected_compatibility_aliases.json','full_accepted_original_import_context_checked':True,
 'original_NativeInteriorCharts_first_provider_preserved':str(first),
 'original_NativeInteriorCharts_first_provider_sha256':H(first),
 'all_parent_provider_order_and_aliases_preserved':True,'same_name_substitution':False,
 'entire_actual_quotient_range_inside_caller':True,'same_d_S_P_G_retained':True,
 'actual_old_realcut_producer_applied_at_min_rmax_caller_radius':True,
 'fixed_G_uniform_compact_source_bound':True,'actual_CompactParameters_closed_normal_radius':'r/2',
 'actual_Quotient_inductionOn_and_realization_mk':True,
 'orientation_contractibility_nonempty_success_cut_inputs':False,
 'empty_source_and_self_pair_families_supported':True,
 'failed_attempts_preserved':True,'independent_semantic_review':'pending',
 'original_same_cap_adapter':'root owned separate scope','original_theorem_complete':False,
}
assert r['required_actual_suppliers']==21
(scope/'VERIFICATION.json').write_text(json.dumps(r,indent=2)+'\n')
print('VERIFIED',r['owned_declarations'],'owned',r['generated_declarations'],'generated',r['actual_proof_closure'],'closure',r['required_actual_suppliers'],'suppliers',len(final),'clean own receipts',len(suppliers),'source-bound existing modules; direct existing provider, no active alias')
