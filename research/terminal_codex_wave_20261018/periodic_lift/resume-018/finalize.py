"""Freeze the passed independent initial collar patch review, without redundant builds."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json
R=Path(__file__).resolve().parent;ROOT=R.parents[3];EV=R/'evidence';A=ROOT/'research/parallel_codex/lashof_initial_collar_patch'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();load=lambda p:json.loads(Path(p).read_text());rel=lambda p:str(Path(p).relative_to(ROOT))
def save(n,d):(R/n).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
v=load(EV/'native-verification.json');assert v['status']=='INDEPENDENT_FRESH2_NATIVE_PASS_REPORT_PENDING'
assert len(v['runs'])==5 and all(d['exit_code']==0 and d['warning_count']==0 for d in v['runs'])
assert load(EV/'hashes-before.json')==load(EV/'hashes-after.json')
before=load(EV/'hashes-before.json');sf=load(R/'SOURCE_FREEZE.json');rows=load(EV/'compiled-declarations.json');counts=load(EV/'module-census.json')
assert len(rows)==len({d['name'] for d in rows})==sum(counts.values())==v['all_owned']
assert all(not any(d[k] for k in ['own_axiom','unsafe','partial','implemented_by']) for d in rows)
assert {a for d in rows for a in d['axioms']}=={'propext','Classical.choice','Quot.sound'}
assert 'REVIEWER_LOCAL_DECLARATIONS\t0' in (EV/'all-owned.log').read_text().splitlines()
fresh=load(EV/'fresh-object-identities.json');assert len(fresh)==2 and len(list((R/'objects').glob('*.olean')))==2
for m,d in fresh.items():
 assert sha(ROOT/d['source'])==d['source_sha256']==sf['sources'][m]['sha256']
 assert sha(ROOT/d['object'])==d['object_sha256'] and not (ROOT/d['object']).is_symlink()
 assert (EV/(m+'.log')).read_bytes()==b''
for label,first,last in [('author','author-before.json','author-after.json'),('prior','prior-receipt-before.json','prior-receipt-after.json')]:
 fixed=load(R/first);assert fixed==load(R/last);assert all(sha(ROOT/n)==h for n,h in fixed.items()),label
assert sha(A/'FINAL_FREEZE.json')==sf['author_final_freeze_sha256'] and sha(A/'verification.json')==sf['author_verification_sha256']
for p,d in load(R/'semantic-reference-lock.json').items():assert sha(ROOT/p)==d['sha256']
# Check small receipt and controlling metadata identities; reuse the passed selected native-cache before/after lock.
for name,d in load(EV/'accepted-receipts.json').items():
 peer=ROOT/name;assert load(peer/'root-acceptance.json')['status']=='ROOT_ACCEPTED'
 assert sha(peer/'root-acceptance.json')==d['receipt_sha256']
 for n in ['REPORT.md','verification.json','FINAL_REVIEW_FREEZE.json','evidence/actual-loader.json','evidence/real-headers.json','evidence/headers.json','evidence/hashes-before.json','evidence/hashes-after.json','INPUT_LOCK.json']:
  p=peer/n
  if p.is_file() and rel(p) in before:assert sha(p)==before[rel(p)]
headers=load(EV/'real-headers.json');actual=load(EV/'actual-loader.json');pairs=load(EV/'accepted-prerequisite-pairs.json')
assert set(headers)==set(actual) and set(actual)-set(pairs)==set(sf['source_order']) and len(actual)==len(pairs)+2
assert 'LashofInitialPatch.exists_initial_collar_patch' in {d['name'] for d in rows}
semantic=load(R/'MATHEMATICAL_REVIEW.json');assert semantic['source_defects']==[] and semantic['reviewer_authored_current_targets']==False
now=datetime.now(timezone.utc).isoformat();steering=R.parent/'STEERING.md'
save('steering-observation.json',dict(source=rel(steering),sha256=sha(steering),text=steering.read_text(),read_utc=now,
 interpretation='Current steering assigns exactly resume018. No root seam-good-position or geometry basechange/time-pasting work is undertaken.'))
(R/'ALL_OWNED_DECLARATIONS.tsv').write_text('module\tname\tinternal\tprivate\town_axiom\tunsafe\tpartial\timplemented_by\taxioms\n'+''.join('\t'.join([d['module'],d['name'],*[str(d[k]).lower() for k in ['internal','private','own_axiom','unsafe','partial','implemented_by']],','.join(d['axioms'])])+'\n' for d in sorted(rows,key=lambda d:(d['module'],d['name']))))
save('OBJECT_MANIFEST.json',fresh)
v.update(status='INDEPENDENT_REVIEW_PASS_PENDING_ROOT_ACCEPTANCE',pass_result=True,independent_nonauthor_mathematical_review=True,
 mathematical_author='proper_joint_review',reviewer_authored_targets=[],whole_source_lines_read=380,source_defects=[],
 original_Euclidean4_collar_and_regions_checked=True,actual_compact_closure_D2_and_original_attaching_C_checked=True,
 actual_T_Nb_J_q_obtained=True,q_obstacle_is_same_K_union_actual_S=True,actual_open_cover_and_overlap_equality_produced=True,
 qfixed_Nb_minus_T_assumed=False,desired_cover_overlap_F_regularity_or_H_avoidance_assumed=False,
 actual_F_total_RegularFamily_proved=True,whole_initial_face_original_f_proved=True,same_original_attaching_common_N_proved=True,
 exact_scaled_original_h_epsilon_times_t_proved=True,same_endpoint_total_H_J1_after_q1_checked=True,
 hnew_total_RegularFamily_on_whole_innerAnnulus_proved=True,same_F1_tau_hnew_proved=True,
 whole_closed_inner_section_both_signs_rim_avoids_same_arbitrary_K=True,
 special_W_and_whole_intersection_factorization_and_zero_vertex_normalization_retained_inputs=True,
 arbitrary_original_AgreeNear_reduction_proved=False,prescribed_U1_support_proved=False,remaining_time_good_position_proved=False,
 full_good_position_or_B_proved=False,smoothing_proved=False,S2_proved=False,original_poincare_complete=False,
 prior_authorship=load(R/'prerequisite-authorship.json'),old_selected_hashes_reused_from_completed_before_after_gate=True,
 preparation_only_receipt_status_failure_preserved='prepare-first.py and prepare-first-failure.json; no native/proof failure',
 native_verification_sha256=sha(EV/'native-verification.json'),author_final_freeze_sha256=sf['author_final_freeze_sha256'],
 exact_next_consumer='Root-owned lashof_seam_good_position/SeamGoodPosition.lean; not imported or duplicated',
 report='REPORT.md',handoff='HANDOFF.md',root_acceptance_claimed=False,recorded_utc=now)
save('verification.json',v)
p=load(R/'progress.json');p.update(status=v['status'],complete=True,model='gpt-6.1-sol',model_reasoning_effort='max',
 milestone='Independent fresh2/all44/std3/strict safety and full380-line semantic read PASS. Actual total patch, whole original front/common N, same endpoint and closed-section same-K avoidance checked; explicit special inputs/residual scope preserved. Final immutable evidence delivered, root decides acceptance.',
 read_complete=[*p['read_complete'],'HANDOFF.md','REPORT.md','SOURCE_OBJECT_FREEZE.json','verification.json','FINAL_FREEZE.json'],
 requires_author_final_freeze=False,author_final_freeze_validated_before_gate=True,report='REPORT.md',verification='verification.json',final_freeze='FINAL_REVIEW_FREEZE.json',
 root_acceptance_claimed=False,original_poincare_complete=False,updated_utc=now);save('progress.json',p)
sources={d['source']:d['sha256'] for d in sf['sources'].values()}
for p in R.rglob('*'):
 if p.is_file() and p.suffix in ['.py','.lean','.input']:sources[rel(p)]=sha(p)
save('source-sha256.json',sources)
excluded={'RESUME.md','STEERING.md','events.jsonl','process.json','previous-process.json','stderr.log','stdout.log','exit.json','FINAL.txt','root-acceptance.json','artifact-sha256.json','FINAL_REVIEW_FREEZE.json'}
artifacts={rel(p):sha(p) for p in sorted(R.rglob('*')) if p.is_file() and p.name not in excluded}
save('artifact-sha256.json',artifacts);artifacts[rel(R/'artifact-sha256.json')]=sha(R/'artifact-sha256.json')
save('FINAL_REVIEW_FREEZE.json',dict(status=v['status'],recorded_utc=now,model='gpt-6.1-sol',model_reasoning_effort='max',
 independent_nonauthor_target_review=True,mathematical_author='proper_joint_review',sources=sources,artifacts=artifacts,artifact_count=len(artifacts),
 source_freeze_sha256=sha(R/'SOURCE_FREEZE.json'),verification_sha256=sha(R/'verification.json'),report_sha256=sha(R/'REPORT.md'),
 author_final_freeze_sha256=sf['author_final_freeze_sha256'],fresh_whole_sources=2,all_owned=len(rows),private_count=v['private_count'],internal_count=v['internal_count'],
 generated_nonprivate_count=v['generated_nonprivate_count'],actual_loader=len(actual),accepted_pairs=len(pairs),fixed_selected_hashes=len(before),
 author_fixed_files=80,prior_review_receipt_controls=4,existing_prefixes_reused=v['existing_prefixes_reused'],native_cache_copies=0,new_namespace_overlay=False,
 old_proof_rebuild=False,old_declaration_recensus=False,old_unselected_manifest_tree_rehash=False,author_target_fallback=False,
 reviewer_helper_objects=0,reviewer_local_declarations=0,current_targets_edited=False,
 actual_initial_patch_and_same_endpoint_H_newh_verified=True,whole_closed_inner_section_same_K_avoidance_verified=True,
 special_input_domain_factorization_retained=True,arbitrary_germ_reduction_full_good_position_B_smoothing_S2_proved=False,
 root_acceptance_claimed=False,original_poincare_complete=False,excluded_live_or_self_files=sorted(excluded)))
f=load(R/'FINAL_REVIEW_FREEZE.json');assert all(sha(ROOT/n)==h for n,h in f['sources'].items());assert all(sha(ROOT/n)==h for n,h in f['artifacts'].items())
print('FINAL INDEPENDENT PASS',len(rows),'owned;',len(actual),'loader;',len(artifacts),'fixed artifacts; concrete initial patch only')
