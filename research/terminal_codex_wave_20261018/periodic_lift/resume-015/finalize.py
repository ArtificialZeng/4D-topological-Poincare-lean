"""Final read-only recheck and immutable independent-review freeze. No Lean rerun."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json

R=Path(__file__).resolve().parent
ROOT=R.parents[3]
A=R.parent.parent/'parametric_compactification/resume-016'
EV=R/'evidence'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
rel=lambda p:str(Path(p).relative_to(ROOT))
def full(p):
    p=Path(p)
    return p if p.is_absolute() else ROOT/p
def save(name,data):
    (R/name).write_text(json.dumps(data,indent=2,ensure_ascii=False)+'\n')

v=read(EV/'native-verification.json')
assert v['status']=='INDEPENDENT_NATIVE_PASS_SEMANTIC_REPORT_FINALIZATION_PENDING'
assert all(r['exit_code']==0 and r['warning_count']==0 for r in v['runs'])
assert len(v['runs'])==4 and v['fresh_whole_sources']==1
assert (EV/'compile-UniformLocalTimeExtension.log').read_bytes()==b''
before=read(EV/'hashes-before.json')
assert before==read(EV/'hashes-after.json')
assert all(sha(full(n))==h for n,h in before.items())
for label in ['author','previous']:
    fixed=read(R/(label+'-before.json'))
    assert fixed==read(R/(label+'-after.json'))
    assert all(sha(full(n))==h for n,h in fixed.items())
frozen=read(R/'SOURCE_FREEZE.json')
assert sha(A/'FINAL_FREEZE.json')==frozen['author_final_manifest_sha256']
assert sha(A/'verification.json')==frozen['author_verification_sha256']
for d in frozen['preceding_acceptances'].values():
    assert sha(full(d['receipt']))==d['sha256']
    assert read(full(d['receipt']))['status']=='ROOT_ACCEPTED'
refs=read(R/'semantic-reference-lock.json')
assert all(sha(full(n))==d['sha256'] for n,d in refs.items())
module='UniformLocalTimeExtension'
obj=R/'objects'/f'{module}.olean'
assert obj.is_file() and not obj.is_symlink() and list((R/'objects').glob('*.olean'))==[obj]
assert sha(obj)==v['object_sha256']==read(A/'verification.json')['object_sha256']
assert sha(full(frozen['sources'][module]['source']))==v['source_sha256']
rows=read(EV/'compiled-declarations.json')
owners=read(EV/'compiled-owner-counts.json')
assert len(rows)==len({d['name'] for d in rows})==v['all_owned_count']==owners[module]
assert all(not any(d[k] for k in ['own_axiom','unsafe','partial','implemented_by']) for d in rows)
assert {x for d in rows for x in d['axioms']}=={'propext','Classical.choice','Quot.sound'}
assert v['private_count']==sum(d['private'] for d in rows)
assert v['internal_includes_private']==sum(d['internal'] for d in rows)

# Directly bind the near-inclusion subset's real sources as well as physical objects.
near=ROOT/'research/parallel_codex/edwards_kirby_local_ambient_extension/independent-review'
nh=read(near/'evidence/real-headers.json')
nl=read(near/'evidence/actual-loader.json')
nb={str(full(n).resolve()):h for n,h in read(near/'evidence/hashes-after.json').items()}
pairs=read(EV/'accepted-prerequisite-pairs.json')
headers=read(EV/'real-headers.json')
actual=read(EV/'actual-loader.json')
prior=read(EV/'prior-loader.json')
overlay=read(EV/'accepted-overlay.json')
overlay_modules={d['module'] for d in overlay.values()}
count=0
for n,d in pairs.items():
    if n in nh:
        src=full(nh[n]['source'] if isinstance(nh[n],dict) else nh[n]).resolve()
        assert src==full(d['source']).resolve() and sha(src)==nb[str(src)]==d['source_sha256']
        assert nl[n]['resolved_path']==d['accepted_loader']['resolved_path']
        assert nl[n]['sha256']==d['accepted_loader']['sha256']
        count+=1
    if n in overlay_modules:
        logical=R/'accepted-objects'/Path(*n.split('.')).with_suffix('.olean')
        assert prior[n]['selected_path']==str(logical) and logical.is_symlink()
        assert str(logical.resolve())==d['accepted_loader']['resolved_path']
    else:
        q=Path(prior[n]['selected_path'])
        assert q.is_relative_to(ROOT/'toolchains') or q.is_relative_to(ROOT/'stable435/formal/.lake/packages')
    assert prior[n]==actual[n]
assert set(actual)==set(headers) and set(prior)==set(pairs)
assert len(actual)==len(pairs)+1 and actual[module]['selected_path']==str(obj)
for n,d in overlay.items():
    p=full(n)
    assert p.is_symlink() and str(p.resolve())==d['target'] and sha(p)==d['sha256']
save('direct-near-inclusion-recheck.json',dict(source_object_pairs=count,all_exact=True,
    sparse_namespace_selected_path_policy_pass=True,canonical_author_or_unselected_research_fallback=False))
provenance={}
for n,d in actual.items():
    src=full(headers[n]['source'])
    provenance[n]=dict(**d,source=rel(src),source_sha256=sha(src),
        source_imports=headers[n]['imports'],fresh_target=n==module,
        accepted_prerequisite=n!=module)
(EV/'actual-loader-provenance.json').write_text(json.dumps(provenance,indent=2)+'\n')

now=datetime.now(timezone.utc).isoformat()
steering=R.parent/'STEERING.md'
save('steering-observation.json',dict(source=rel(steering),sha256=sha(steering),text=steering.read_text(),
    read_utc=now,interpretation='The latest explicit user instruction and resume-015/RESUME.md assign this review; root STEERING still names an earlier assignment if unchanged. No earlier file was edited.'))
v.update(status='INDEPENDENT_REVIEW_PASS_PENDING_ROOT_ACCEPTANCE',pass_result=True,
    independent_mathematical_review_finalized=True,independent_mathematical_review_pass=True,
    reviewer_authored_target=False,reviewer_authored_prior_canonical_proofs_disclosed=True,
    independence_scope='Current one-source target; accepted upstream proofs include earlier reviewer-authored E-K work.',
    source_defects=[],complete_source_lines_read=168,
    actual_terminal='LashofUniformLocalTime.exists_uniform_local_time_extension',
    exact_slice_extension_B_is_input=True,desired_uniform_R_not_input=True,
    compact_all_P_tube_common_V=True,arbitrary_compact_P_no_separation=True,
    literal_original_normalized_embeddings_and_near_inclusion_section=True,
    common_original_N_and_same_original_f_agreement=True,both_joint_continuities=True,
    compact_finite_union_support_in_original_Omega=True,exact_whole_slice_R_equals_B=True,
    full_optional_fixed_p0_time_identity=True,
    direct_near_inclusion_source_object_matches=count,explicit_namespace_selected_paths_verified=True,
    mathematical_loader_count=len(actual),reader_extra_modules=0,compiled_auditor_modules=0,
    reviewer_compiled_helpers=0,source_headers_and_mathematical_loader_equal=True,
    final_author_fixed_files_preserved=len(read(R/'author-before.json')),
    previous_fixed_artifacts_preserved=len(read(R/'previous-before.json')),
    final_read_only_hash_recheck=True,native_verification_sha256=sha(EV/'native-verification.json'),
    report='REPORT.md',handoff='HANDOFF.md',actual_signature='evidence/signature.log',
    root_acceptance_claimed=False,full_cube_induction_proved=False,TheoremC_proved=False,
    original_poincare_complete=False,recorded_utc=now)
save('verification.json',v)
p=read(R/'progress.json')
p.update(status='INDEPENDENT_REVIEW_PASS_PENDING_ROOT_ACCEPTANCE',complete=True,
    milestone='Independent one-source semantic review and fresh official435/std3/strict native safety gate complete. Sparse per-file accepted namespace loader validated; exact slice/common V,N/support/optional identity verified; all fixed evidence preserved. Root acceptance separate.',
    all_owned=v['all_owned_count'],actual_loader_count=len(actual),fresh_compile_started=True,
    verification='verification.json',report='REPORT.md',final_freeze='FINAL_REVIEW_FREEZE.json',
    source_defects=[],root_acceptance_claimed=False,original_poincare_complete=False,updated_utc=now)
save('progress.json',p)
sources={frozen['sources'][module]['source']:v['source_sha256']}
for p in R.rglob('*'):
    if p.is_file() and not p.is_symlink() and p.suffix in ['.py','.input','.lean']:
        sources[rel(p)]=sha(p)
save('source-sha256.json',sources)
excluded={'events.jsonl','process.json','previous-process.json','stderr.log','stdout.log',
    'FINAL.txt','exit.json','finalization.log','artifact-sha256.json','FINAL_REVIEW_FREEZE.json'}
artifacts={rel(p):sha(p) for p in sorted(R.rglob('*'))
    if p.is_file() and not p.is_symlink() and p.name not in excluded}
save('artifact-sha256.json',artifacts)
artifacts[rel(R/'artifact-sha256.json')]=sha(R/'artifact-sha256.json')
save('FINAL_REVIEW_FREEZE.json',dict(status=v['status'],recorded_utc=now,
    model='gpt-6.1-sol',model_reasoning_effort='max',nonauthor_target_review=True,
    prior_authorship=read(R/'prerequisite-authorship.json'),sources=sources,artifacts=artifacts,
    accepted_symlinks=overlay,symlink_count=len(overlay),no_cache_data_copied=True,
    source_body_edits=False,old_prerequisite_rebuilds=False,old_declaration_recensus=False,
    fresh_whole_sources=1,all_owned=v['all_owned_count'],private=v['private_count'],
    generated_nonprivate=v['generated_nonprivate_count'],actual_loader=len(actual),
    accepted_pairs=len(pairs),direct_near_inclusion_source_object_matches=count,
    fixed_gate_hashes=len(before),author_fixed_files=v['final_author_fixed_files_preserved'],
    previous_fixed_artifacts=v['previous_fixed_artifacts_preserved'],
    verification_sha256=sha(R/'verification.json'),report_sha256=sha(R/'REPORT.md'),
    author_final_manifest_sha256=frozen['author_final_manifest_sha256'],
    excluded_live_or_self_files=sorted(excluded),root_acceptance_claimed=False,
    full_cube_induction_or_TheoremC_proved=False,original_poincare_complete=False))
result=read(R/'FINAL_REVIEW_FREEZE.json')
assert all(sha(full(n))==h for n,h in result['artifacts'].items())
assert all(sha(full(n))==h for n,h in result['sources'].items())
print('FINAL INDEPENDENT PASS',len(artifacts),'regular artifacts;',len(overlay),'accepted symlinks;',len(before),'fixed hashes')
