"""Freeze the completed bounded nonauthor Casson007 review; HERE-only writes."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib,json
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[3]
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
rel=lambda p:str(Path(p).relative_to(ROOT))
def save(n,v):(HERE/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
v=load(HERE/'verification.json');inputs=load(HERE/'SOURCE_FREEZE.json')
assert v['pass'] and v['all_compiled_declaration_count']==88 and v['mathematical_declaration_count']==82
assert v['internal_or_private_count']==42 and v['actual_header_count']==6974
assert v['accepted_research_prerequisite_reuse_count']==19 and v['accepted_native_object_reuse_count']==6950 and v['additional_native_object_reuse_count']==1
assert v['reviewer_compiled_helper_declarations']==0 and v['fresh_objects_equal_author_final']
assert all(r['exit_code']==0 and r['warnings']==0 for r in v['runs'])
assert set(v['axioms'])=={'propext','Classical.choice','Quot.sound'}
assert load(HERE/'hashes-before.json')==load(HERE/'hashes-after.json')
for item in inputs['sources'].values():assert sha(ROOT/item['source'])==item['sha256']
for label in ['author','previous']:
 before=load(HERE/(label+'-before.json'));after=load(HERE/(label+'-after.json'))
 assert before==after and all(sha(ROOT/n)==expected for n,expected in before.items())
for n,expected in inputs['accepted_peer_artifacts'].items():assert sha(ROOT/n)==expected
for n,expected in v['fresh_object_sha256'].items():assert sha(Path(v['final_fresh_prefix'])/(n+'.olean'))==expected
flags=load(HERE/'compiled-declaration-safety-flags.json')
assert len(flags)==88 and all(not row[k] for row in flags for k in ['own_axiom','unsafe','partial','implemented_by'])
provenance=load(HERE/'native-author-provenance-comparison.json')
assert provenance['all_reused_objects_equal_frozen_author'] and provenance['all_reused_object_count']==6970
steering=HERE.parent/'STEERING.md'
save('STEERING-read-at-handoff.json',dict(path=rel(steering),sha256=sha(steering),text=steering.read_text(),stale_prior_assignment=True,governing_assignment='Latest explicit user message and resume-010/RESUME.md',read_utc=datetime.now(timezone.utc).isoformat()))
sources={item['source']:item['sha256'] for item in inputs['sources'].values()}
for p in HERE.rglob('*'):
 if p.is_file() and p.suffix in ['.lean','.py']:sources[rel(p)]=sha(p)
save('source-sha256.json',sources)
v.update(status='INDEPENDENT_PASS_ORIGINAL_ZEROFRAMING',mathematical_review_pass=True,review_assignment_complete=True,canonical_integration_performed=False,root_acceptance='Pending root; independent bounded PASS only',report='REPORT.md',mathematical_inspection_notes='REVIEW_NOTES.md',handoff='HANDOFF.md',source_manifest='source-sha256.json',final_artifact_freeze='FINAL_REVIEW_FREEZE.json',all_four_whole_sources_fresh=True,native_collectAxioms_pass=True,native_safety_and_implementedBy_checks_pass=True,all_gate_stages_exit_zero=True,author_fixed_artifact_count=len(load(HERE/'author-before.json')),previous_worker_preserved_artifact_count=len(load(HERE/'previous-before.json')),author_mutable_process_events_and_steering_excluded='author-mutable-observation.json',additional_native_source_freeze_provenance='native-author-provenance-comparison.json',new_native_sources_matching_author_scoped_or_direct_records=provenance['additional_native_sources_matching_author_record'],author008_recognition_read_or_imported_or_credited=False,final_steering_read='STEERING-read-at-handoff.json',literal_original_target_check='literal-target-check.json',exact_target_theorem='Poincare4D.ReverseClasp.frozen_zeroFraming',exact_original_proposition='Poincare4D.ClaspSpanning.ZeroFraming',both_bool_signs_and_every_actual_circle_class=True,no_geometric_wanted_value_premise=True,finished_at=datetime.now(timezone.utc).isoformat())
save('verification.json',v)
progress=load(HERE/'progress.json')
progress.update(status='complete',complete=True,bounded_result='PASS',model='gpt-6.1-sol',model_reasoning_effort='max',milestone='Independent mathematical review PASS for ORIGINAL ZeroFraming both signs; fresh official435 whole4/all88/std3/safety PASS;42 private/generated,Audit007 all6;actual loader6974,19 accepted research+6950 prior native+1 explicit RelativeVanishing;66404 hashes unchanged;full report/freeze complete. Root acceptance separate.',all_compiled_declarations=88,mathematical_declarations=82,private_or_generated=42,actual_loader_modules=6974,final_fresh_prefix='objects',source_defects=[],all_gate_stages_exit_zero=True,hashes_unchanged=True,original_poincare_theorem_complete=False,zero_framing_proved=True,final_report='REPORT.md',verification='verification.json',final_freeze='FINAL_REVIEW_FREEZE.json',updated=datetime.now(timezone.utc).isoformat())
save('progress.json',progress)
excluded={'events.jsonl','process.json','previous-process.json','stderr.log','FINAL.txt','FINAL.md','exit.json'}
files={rel(p):sha(p) for p in sorted(HERE.rglob('*')) if p.is_file() and p.name not in excluded and p!=HERE/'FINAL_REVIEW_FREEZE.json' and '__pycache__' not in p.parts}
manifest=dict(status='FINAL_INDEPENDENT_BOUNDED_PASS_FROZEN',reviewer='gpt-6.1-sol',model_reasoning_effort='max',independent_bounded_pass=True,root_acceptance=False,artifact_count=len(files),artifacts=files,target_sources=inputs['sources'],final_target_objects={n:dict(path=rel(Path(v['final_fresh_prefix'])/(n+'.olean')),sha256=v['fresh_object_sha256'][n]) for n in v['fresh_modules']},fixed_inputs_before='hashes-before.json',fixed_inputs_after='hashes-after.json',source_manifest='source-sha256.json',all_private_generated_and_auditor_declarations=88,allowed_axioms=['propext','Classical.choice','Quot.sound'],mutable_root_process_outputs_excluded=sorted(excluded),zero_framing_proved=True,original_poincare_complete=False,recorded_utc=datetime.now(timezone.utc).isoformat())
save('FINAL_REVIEW_FREEZE.json',manifest)
assert all(sha(ROOT/n)==expected for n,expected in files.items())
assert all(sha(ROOT/n)==expected for n,expected in sources.items())
print('FINAL FROZEN',len(files),'owned artifacts; verification SHA256',sha(HERE/'verification.json'),'; final freeze SHA256',sha(HERE/'FINAL_REVIEW_FREEZE.json'))
