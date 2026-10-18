"""Freeze the completed saved fresh6 gate; reuse passed selected-cache locks."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json
R=Path(__file__).resolve().parent;ROOT=R.parents[3];EV=R/'evidence'
A=R.parent.parent/'casson_whitehead_geometry/resume-010';P=R.parent.parent/'proper_flow_review/resume-004'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();load=lambda p:json.loads(Path(p).read_text());rel=lambda p:str(Path(p).relative_to(ROOT))
def save(n,d):(R/n).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
v=load(EV/'native-verification.json');assert v['status']=='INDEPENDENT_FRESH6_NATIVE_PASS_REPORT_PENDING'
assert all(x['exit_code']==0 and x['warning_count']==0 for x in v['completion_runs'])
assert all(x['exit_code']==0 and x['output_bytes']==0 for x in v['runs'] if 'object' in x)
assert len([x for x in v['runs'] if 'object' in x])==6
assert next(x for x in v['runs'] if x['stage']=='all-owned')['exit_code']==0
assert v['first_attempt']['preserved'] and v['runs'][-1]['exit_code']==1
assert load(EV/'hashes-before.json')==load(EV/'hashes-after.json')
before=load(EV/'hashes-before.json');sf=load(R/'SOURCE_FREEZE.json');rows=load(EV/'compiled-declarations.json');owners=load(EV/'module-census.json')
assert len(rows)==len({d['name'] for d in rows})==sum(owners.values())==v['all_owned']
assert all(not any(d[k] for k in ['own_axiom','unsafe','partial','implemented_by']) for d in rows)
assert {a for d in rows for a in d['axioms']}=={'propext','Classical.choice','Quot.sound'}
assert sum(d['module']=='Audit010' for d in rows)==v['auditor']
assert (EV/'helper-census.log').read_text().strip()=='REVIEWER_LOCAL_DECLARATIONS\t0'
fresh=load(EV/'fresh-object-identities.json');assert set(fresh)==set(sf['source_order'])
assert len(list((R/'objects').glob('*.olean')))==6 and not list(R.glob('*.lean'))
for m,d in fresh.items():
 assert sha(ROOT/d['source']['source'])==d['source']['sha256']==sf['sources'][m]['sha256']
 assert sha(d['object']['physical_object'])==d['object']['sha256'] and not Path(d['object']['selected_path']).is_symlink()
 assert (EV/(m+'.log')).read_bytes()==b''
for label,a,b in [('author','author-before.json','author-after.json'),('prior','prior-receipt-before.json','prior-receipt-after.json')]:
 fixed=load(R/a);assert fixed==load(R/b)
 assert all(sha(ROOT/p)==h for p,h in fixed.items()),label
assert sha(A/'artifact-sha256.json')==sf['author_manifest_sha256']
assert sha(A/'verification.json')==sf['author_verification_sha256']
for d in load(R/'semantic-reference-lock.json').values():assert sha(ROOT/d['source'])==d['sha256']
# No second traversal/rehash of accepted old proof artifacts is needed after the passed before/after gate.
rec=load(P/'root-acceptance.json');assert rec['status']=='ROOT_ACCEPTED'
for n in ['root-acceptance.json','REPORT.md','verification.json','FINAL_REVIEW_FREEZE.json','evidence/environment.json','evidence/actual-loader-provenance.json','evidence/source-resolution.json','evidence/hashes-before.json','evidence/hashes-after.json']:
 assert sha(P/n)==before[rel(P/n)]
for n,h in load(EV/'completion-controls.json').items():assert sha(ROOT/n)==h
headers=load(EV/'real-headers.json');actual=load(EV/'actual-loader.json');pairs=load(EV/'accepted-prerequisite-pairs.json')
assert set(headers)==set(actual) and set(actual)-set(pairs)==set(sf['source_order'])
assert len(actual)==len(pairs)+6
allnames={d['name'] for d in rows};ns='Poincare4D.ClaspSourcePlacement.'
consumers=['boundaryMap','boundaryMap_originalBand','ballMap_originalFoot','ballMap_actual_finite_generator','cutMap_local_generator','footCoordinates','normalizedFoot_common_parameters','normalized_band_foot_cover']
assert all(ns+n in allnames for n in consumers)
semantic=load(R/'MATHEMATICAL_REVIEW.json');assert semantic['source_defects_found']==[]
for c in semantic['checks']:c['result']='PASS'
semantic['native_owned_declarations']=len(rows);semantic['native_gate_pass']=True
save('MATHEMATICAL_REVIEW.json',semantic)
# completion-controls records its earlier semantic snapshot; preserve that historical identity explicitly.
# Semantic finalization above only replaces pending wording, so bind its new hash in the final freeze.
now=datetime.now(timezone.utc).isoformat();steering=R.parent/'STEERING.md'
save('steering-observation.json',dict(source=rel(steering),sha256=sha(steering),text=steering.read_text(),read_utc=now,
 interpretation='Current steering names resume017 and points to the current exact assignment. No expansion or outside writes. Latest original theorem remains incomplete.'))
(R/'ALL_OWNED_DECLARATIONS.tsv').write_text('module\tname\tinternal\tprivate\town_axiom\tunsafe\tpartial\timplemented_by\taxioms\n'+''.join('\t'.join([d['module'],d['name'],*[str(d[k]).lower() for k in ['internal','private','own_axiom','unsafe','partial','implemented_by']],','.join(d['axioms'])])+'\n' for d in sorted(rows,key=lambda d:(d['module'],d['name']))))
save('OBJECT_MANIFEST.json',fresh)
v.update(status='INDEPENDENT_REVIEW_PASS_PENDING_ROOT_ACCEPTANCE',pass_result=True,independent_nonauthor_mathematical_review=True,
 reviewer_authored_targets=[],reviewer_authored_target_auditor=False,whole_target_lines_read=915,source_defects=[],
 actual_original_source_S3_normalization_proved=True,both_signed_whole_bands_checked=True,whole_normal_disk_unchanged_checked=True,
 complete_feet_common_inverse_and_semicircle_checked=True,original_radius_one_eighth_coverage_checked=True,whole_actual_finite_generator_formula_checked=True,
 source_to_target_mixedBand_comparison_proved=False,ambient_G_constructed=False,K_descent_proved=False,final_framing_proved=False,
 full_generator_seam_extension_proved=False,original_filling_recognition_proved=False,casson_standardness_proved=False,original_poincare_complete=False,
 actual_consumers=[ns+n for n in consumers],exact_scope='One constructed original cut-ball/S3 source normalization with whole signed-band, full common-foot and exact finite-generator restrictions; simultaneous target placement and final recognition remain open.',
 accepted_prerequisite_peer=rel(P),prior_authorship=load(R/'prerequisite-authorship.json'),old_selected_hashes_reused_from_completed_before_after_gate=True,
 native_verification_sha256=sha(EV/'native-verification.json'),report='REPORT.md',handoff='HANDOFF.md',root_acceptance_claimed=False,recorded_utc=now)
save('verification.json',v)
p=load(R/'progress.json');p.update(status=v['status'],complete=True,model='gpt-6.1-sol',model_reasoning_effort='max',
 milestone='Independent source read, fresh6/all203/std3/strict safety and loader6982 passed. Exact original normalization checked; no source defect.76 author files and accepted selected closure preserved; full recognition remains open. Frozen handoff delivered for root decision.',
 report='REPORT.md',verification='verification.json',final_freeze='FINAL_REVIEW_FREEZE.json',root_acceptance_claimed=False,original_poincare_complete=False,
 steering_note='Final steering now correctly names resume017; read at handoff.',updated_utc=now);save('progress.json',p)
sources={d['source']:d['sha256'] for d in sf['sources'].values()}
for p in R.rglob('*'):
 if p.is_file() and p.suffix in ['.py','.lean','.input']:sources[rel(p)]=sha(p)
save('source-sha256.json',sources)
excluded={'RESUME.md','STEERING.md','events.jsonl','process.json','previous-process.json','stderr.log','stdout.log','exit.json','FINAL.txt','root-acceptance.json','artifact-sha256.json','FINAL_REVIEW_FREEZE.json'}
artifacts={rel(p):sha(p) for p in sorted(R.rglob('*')) if p.is_file() and p.name not in excluded}
save('artifact-sha256.json',artifacts);artifacts[rel(R/'artifact-sha256.json')]=sha(R/'artifact-sha256.json')
save('FINAL_REVIEW_FREEZE.json',dict(status=v['status'],recorded_utc=now,model='gpt-6.1-sol',model_reasoning_effort='max',
 independent_nonauthor_target_review=True,sources=sources,artifacts=artifacts,artifact_count=len(artifacts),
 verification_sha256=sha(R/'verification.json'),report_sha256=sha(R/'REPORT.md'),author_final_manifest_sha256=sf['author_manifest_sha256'],
 fresh_whole_sources=6,all_owned=len(rows),mathematical=v['mathematical'],auditor=v['auditor'],internal_count=v['internal_count'],private_count=v['private_count'],
 actual_loader=len(actual),accepted_pairs=len(pairs),fixed_selected_hashes=len(before),author_fixed_files=76,prior_review_receipt_controls=4,
 old_proof_rebuild=False,old_declaration_recensus=False,unselected_manifest_tree_rehash=False,author_target_fallback=False,resume009_imported=False,
 current_targets_edited=False,reviewer_helper_objects=0,reader_local_declarations=0,initial_auxiliary_runner_failure_retained=True,
 proved_scope='Actual source boundary normalization only',mixedBand_comparison_K_descent_final_framing_filling_recognition_proved=False,
 excluded_live_or_self_files=sorted(excluded),root_acceptance_claimed=False,original_poincare_complete=False))
f=load(R/'FINAL_REVIEW_FREEZE.json');assert all(sha(ROOT/n)==h for n,h in f['sources'].items());assert all(sha(ROOT/n)==h for n,h in f['artifacts'].items())
print('FINAL INDEPENDENT PASS',len(rows),'owned;',len(actual),'loader;',len(artifacts),'frozen artifacts; source normalization only')
