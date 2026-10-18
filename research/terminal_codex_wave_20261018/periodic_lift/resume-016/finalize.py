"""Freeze the passed fresh2 review; do not repeat the old selected-cache hash pass."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json
R=Path(__file__).resolve().parent;ROOT=R.parents[3]
A=ROOT/'research/parallel_codex/lashof_good_position_gluing';EV=R/'evidence'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
rel=lambda p:str(Path(p).relative_to(ROOT))
def save(n,d): (R/n).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
v=load(EV/'native-verification.json')
assert v['status']=='INDEPENDENT_NATIVE_PASS_REPORT_FINALIZATION_PENDING'
assert len(v['runs'])==5 and all(d['exit_code']==0 and d['warning_count']==0 for d in v['runs'])
assert load(EV/'hashes-before.json')==load(EV/'hashes-after.json')
before=load(EV/'hashes-before.json')
sf=load(R/'SOURCE_FREEZE.json');rows=load(EV/'compiled-declarations.json');owners=load(EV/'module-census.json')
assert len(rows)==len({d['name'] for d in rows})==sum(owners.values())==v['all_owned']
assert all(not any(d[n] for n in ['own_axiom','unsafe','partial','implemented_by']) for d in rows)
assert {a for d in rows for a in d['axioms']}=={'propext','Classical.choice','Quot.sound'}
assert any(d['name']=='ParameterHomeomorph.fiber.congr_simp' and d['module']=='RegularFamilyOperations' for d in rows)
fresh=load(EV/'fresh-object-identities.json')
assert len(fresh)==2 and len(list((R/'objects').glob('*.olean')))==2
for n,d in fresh.items():
    assert sha(ROOT/d['source'])==d['source_sha256']==sf['sources'][n]['sha256']
    assert sha(ROOT/d['object'])==d['sha256'] and not (ROOT/d['object']).is_symlink()
    assert (EV/(n+'.log')).read_bytes()==b''
for label,source,after in [('author','author-before.json','author-after.json'),
                          ('prior','prior-receipt-before.json','prior-receipt-after.json')]:
    fixed=load(R/source);assert fixed==load(R/after)
    assert all(sha(ROOT/n)==h for n,h in fixed.items()),(label,'changed')
assert sha(A/'FINAL_ARTIFACT_FREEZE.json')==sf['author_final_manifest_sha256']
assert sha(A/'evidence/verification.json')==sf['author_verification_sha256']
refs=load(R/'semantic-reference-lock.json')
assert all(sha(ROOT/n)==d['sha256'] for n,d in refs.items())
# Recheck the small controlling receipt files; old cache bytes were locked by the passed gate.
for name in load(EV/'accepted-receipts.json'):
    peer=ROOT/name;rec=load(peer/'root-acceptance.json')
    assert rec['status'].startswith('ROOT_ACCEPTED')
    for p in [peer/'root-acceptance.json',peer/'REPORT.md',peer/'verification.json',
              peer/'FINAL_REVIEW_FREEZE.json']:
        if p.is_file() and rel(p) in before:assert sha(p)==before[rel(p)]
headers=load(EV/'real-headers.json');actual=load(EV/'actual-loader.json');pairs=load(EV/'accepted-prerequisite-pairs.json')
assert set(headers)==set(actual) and len(actual)==len(pairs)+2
assert set(actual)-set(pairs)==set(sf['source_order'])
now=datetime.now(timezone.utc).isoformat();steering=R.parent/'STEERING.md'
save('steering-observation.json',dict(source=rel(steering),sha256=sha(steering),text=steering.read_text(),
    read_utc=now,interpretation='Latest explicit user instruction and resume-016/RESUME.md assign this bounded review; any older assignment in STEERING is stale. Prior files remain read-only.'))
v.update(status='INDEPENDENT_REVIEW_PASS_PENDING_ROOT_ACCEPTANCE',pass_result=True,
    independent_target_mathematical_review=True,complete_sources_read=sf['source_order'],whole_lines_read=243,
    source_defects=[],reviewer_authored_targets=[],prior_authorship=load(R/'prerequisite-authorship.json'),
    total_regularity_proved=True,independent_parameter_product_shuffle_checked=True,
    normalization_order='K_(p,t) after K_(p,0) inverse',whole_initial_face_checked=True,
    open_overlap_agreement_derived=True,open_cover_regularity_without_output_certificate=True,
    same_F_direct_V1_g_matching_checked=True,desired_F_or_regularity_assumption=False,
    actual_good_position_geometry_is_input=True,good_position_producer_proved=False,
    squeeze_subdivision_proved=False,theorem_B_proved=False,original_poincare_complete=False,
    reviewer_compiled_helpers=0,compiled_auditor_modules=0,reader_extra_modules=0,
    exact_author_files_preserved=len(load(R/'author-before.json')),
    prior_accepted_review_identities_preserved=len(load(R/'prior-receipt-before.json')),
    old_cache_hashes_reused_from_passed_before_after_gate=True,
    final_target_author_receipt_recheck=True,native_verification_sha256=sha(EV/'native-verification.json'),
    report='REPORT.md',handoff='HANDOFF.md',actual_signature='evidence/signature.log',
    root_acceptance_claimed=False,recorded_utc=now)
save('verification.json',v)
p=load(R/'progress.json');p.update(status=v['status'],complete=True,
    milestone='Independent fresh2/all29/std3/strict native safety and complete semantic review done. Total regularity, initial face, exact normalization/open-overlap/V1 matching checked; selected accepted source/object closure and31 author files preserved. Immutable envelope delivered; root acceptance separate.',
    report='REPORT.md',verification='verification.json',final_freeze='FINAL_REVIEW_FREEZE.json',
    root_acceptance_claimed=False,original_poincare_complete=False,updated_utc=now);save('progress.json',p)
sources={d['source']:d['sha256'] for d in sf['sources'].values()}
for p in R.rglob('*'):
    if p.is_file() and p.suffix in ['.py','.lean','.input']:sources[rel(p)]=sha(p)
save('source-sha256.json',sources)
excluded={'events.jsonl','process.json','previous-process.json','stderr.log','stdout.log','exit.json',
    'FINAL.txt','finalization.log','artifact-sha256.json','FINAL_REVIEW_FREEZE.json'}
artifacts={rel(p):sha(p) for p in sorted(R.rglob('*')) if p.is_file() and p.name not in excluded}
save('artifact-sha256.json',artifacts);artifacts[rel(R/'artifact-sha256.json')]=sha(R/'artifact-sha256.json')
save('FINAL_REVIEW_FREEZE.json',dict(status=v['status'],recorded_utc=now,
    model='gpt-6.1-sol',model_reasoning_effort='max',independent_nonauthor_target_review=True,
    sources=sources,artifacts=artifacts,verification_sha256=sha(R/'verification.json'),
    report_sha256=sha(R/'REPORT.md'),author_final_manifest_sha256=sf['author_final_manifest_sha256'],
    fresh_whole_sources=2,all_owned=len(rows),private_count=v['private_count'],internal_count=v['internal_count'],
    actual_loader=len(actual),accepted_pairs=len(pairs),fixed_selected_hashes=len(before),
    author_fixed_files=v['exact_author_files_preserved'],prior_review_identities=4,
    old_unselected_manifest_tree_rehashed=False,old_proof_rebuild=False,old_declaration_recensus=False,
    current_targets_edited=False,reviewer_compiled_helpers=0,excluded_live_or_self_files=sorted(excluded),
    actual_good_position_geometry_supplied=True,good_position_producer_or_B_proved=False,
    root_acceptance_claimed=False,original_poincare_complete=False))
f=load(R/'FINAL_REVIEW_FREEZE.json')
assert all(sha(ROOT/n)==h for n,h in f['sources'].items())
assert all(sha(ROOT/n)==h for n,h in f['artifacts'].items())
print('FINAL INDEPENDENT FRESH2 PASS',len(artifacts),'fixed artifacts;',len(sources),'source identities;',len(rows),'declarations')
