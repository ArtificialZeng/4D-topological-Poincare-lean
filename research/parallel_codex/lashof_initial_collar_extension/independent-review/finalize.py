"""Freeze only this bounded nonauthor initial-collar two-source review."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json
W=Path(__file__).resolve().parent;ROOT=W.parents[3];A=W.parent
read=lambda p:json.loads(Path(p).read_text());sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
write=lambda n,v:(W/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
v=read(W/'evidence/verification.json');assert v['pass']and v['fresh_whole_sources']==2 and v['all_compiled_declarations']==2
sf=read(W/'SOURCE_FREEZE.json')
for d in sf['sources'].values():assert sha(ROOT/d['source'])==d['sha256']
b=read(W/'evidence/hashes-before.json');a=read(W/'evidence/hashes-after.json');assert b==a
for n,h in a.items():assert sha(ROOT/n)==h,('post-gate input drift',n)
fresh=read(W/'evidence/fresh-object-artifacts.json');assert len(fresh)==2
for n,h in fresh.items():assert sha(ROOT/n)==h
oldpath=read(W/'evidence/overlay-before.json');afterpath=read(W/'evidence/overlay-after.json');assert oldpath==afterpath
for n,p in afterpath.items():assert str((ROOT/n).resolve())==p
lock=read(W/'INPUT_LOCK.json');al=read(W/'AUTHOR_INPUT_LOCK.json');now=datetime.now(timezone.utc).isoformat()
report=f'''# Retained-witness whole-I initial family — independent FINAL PASS

The reviewer did not author either current target (proper_joint_review did). All127 mathematical lines were read in full: InitialTimeRescale34 and InitialCollarExtension93, with exact TARGET_AND_PRODUCERS/REPORT/HANDOFF/PROOF_NOTES/PROVENANCE and immutable source/artifact freezes. No source defect was found. Complete statement/proof review is in [SEMANTIC_REVIEW.md](SEMANTIC_REVIEW.md).

Official Lean4.35.0 independently fresh-compiles both WHOLE sources into an initially empty own object directory, with zero diagnostics and no author/development target fallback. Native ownership census finds exactly2 compiled/public declarations,0private/generated/internal; every actual owned constant is checked with exporting false. Recursive axioms are only propext/Classical.choice/Quot.sound. Own axioms, unsafe/partial declarations and implemented_by replacements are rejected. The entire original mathematical body is unchanged.

## Actual witnesses and same-family formulas

`exists_initial_time_rescale` does not take ε or a time-margin certificate. A genuine metric ball at0 inside the given open V⊂I yields d>0. It constructs ε=min(d/2,1), with0<ε≤1. For EVERY native t∈I,0≤εt≤ε<d, so the actual continuous r(t)=ε*t has its WHOLE image in V and r0=0. Multiplication is native unitInterval multiplication, with the corresponding real product after coercion; there is no later domain obligation or zero-rescale escape.

`exists_initial_collar_extension` takes only original h4/k/Ω/W/D₂/h/C data, actual compact closure(D₂)⊂W, original fiber injection/value hypotheses and h((0,0),x)=x. It does NOT take B, Nb, T, J, ε or a desired-overlap/family certificate. The already PROVED cubical_extension applies to the actual time-zero slice and WHOLE closure(D₂), producing B and an actual open Nb with closure(D₂)⊂Nb≤W and original h(q,0) agreement on WHOLE Nb. The accepted relative-support producer then constructs the same compact T⊂D₂, common N⊃C inside D₂, compact Ω-support S and local family L with actual joint inverse and L(q,0)=Bq. These are genuine constructed witnesses retained in the conclusion, not fields extracted from the older weak terminal.

The actual whole-I family is J(q,t)=L(q,r(t)); both joint continuities are real compositions. The SAME N gives J(q,t)(x)=h((q,ε*t),x) at the SAME original W point. This does not falsely assert h((q,t),x) on all original time. The SAME S fixes BOTH directions for all parameters. At time0, r0=0 and B0=id give J(0,0)=id, without a whole normalized-face assumption. Off the SAME T, J(q,t)(x)=Bq(x)=J(q,0)(x). On WHOLE actual Nb at time0, J(q,0)(x)=h((q,0),x); in particular every original closure(D₂) point lies in this exact front formula. No independent existential family or new spatial source/support is substituted.

## Actual verification/reuse scope

The loader has {v['actual_loader_count']:,} actual headers, exactly matching the recursive source graph:2fresh targets and{v['accepted_prerequisite_matches']:,} readonly reused modules, including{v['accepted_research_object_count']} accepted research objects. Every selected old source/main physical object pair matches the ROOT_ACCEPTED old J2 peer. The existing peer prefixes are reused IN PLACE: no old-library object is rebuilt, copied or newly symlinked. The targets load only from this review's fresh `evidence/objects/`.

The old J2 receipt and its{len(lock['frozen_artifacts'])} frozen regular artifacts are checked; the author's{al['author_artifact_count']} frozen regular artifacts are independently hash-checked. All{v['tracked_hash_count']:,} selected source/main-object, research companion, tool/configuration/control hashes remain fixed, with final read-only recheck and both fresh artifact checks. Existing selected-path physical destinations are unchanged. Older native companion digests remain bound by accepted manifests; this gate does not rehash an entire old native sidecar library or rerun old declarations. No default Lake, canonical integration or root-state mutation occurred. All independent stages passed without retry or mathematical repair.

Role disclosure: current targets are nonauthor-reviewed; some older helpers elsewhere in the prerequisite closure were authored by this reviewer. They are reused through separately ROOT_ACCEPTED nonauthor proof objects, and no independence of authorship of the entire upstream library is claimed. The original/accepted sources, old caches and author evidence were read-only.

## Deliberate remaining boundary

This constructs the retained-witness initial FAMILY on the whole unit interval. It is not a full initial collar PATCH or an open-cover regular-gluing proof. Stationarity off T means equality to J(q,0), not identity. Identity is supplied only outside the constructed compact S; S inside a preassigned U₁ is not proved. The separate vertical q is NOT assumed to fix Nb\\T. Actual protection bands, q compatibility and a real source open cover remain for a downstream consumer. There is no full squeeze/good-position, relative handle B, smoothing or original Poincare claim.

Evidence: `evidence/verification.json`, `evidence/all-compiled-declarations.json`, `evidence/actual-loader.json`, `INPUT_LOCK.json`, `AUTHOR_INPUT_LOCK.json` and final freeze. Root acceptance remains a separate action.

## Frozen target source hashes

'''
for m,d in sf['sources'].items():report+=f"- `{m}` ({d['lines']} lines): `{d['sha256']}`\n"
(W/'REPORT.md').write_text(report)
(W/'HANDOFF.md').write_text('''# Independent handoff

FINAL PASS: complete127-line semantic audit, official435 fresh2/all2, all source diagnostics empty, standard3/strict own safety, no author target fallback. `evidence/objects/` contains only the two independent fresh targets. Exact environment: `evidence/environment.json`.

`REPORT.md` and `SEMANTIC_REVIEW.md` state the actual retained T/Nb/N/S and positive whole-I εt construction. `verification.json` combines semantic and native results; `evidence/verification.json` is the exact native gate. `INPUT_LOCK.json` binds ROOT_ACCEPTED old J2 source/main-object provenance and old prefix identities, reused in place. `AUTHOR_INPUT_LOCK.json` and `FINAL_REVIEW_FREEZE.json` bind immutable input and output artifacts. No old library was rebuilt or globally reaudited.

The actual result is the initial family, NOT a full collar patch. No prescribed U1 support, q-fixed Nb\\T, regular open-cover gluing, squeeze/good-position/B/smoothing/Poincare claim. Current sources authored by proper_joint_review; reviewer authored some earlier helpers but not these targets. Root must separately accept this review. Stop after handoff.
''')
combined=dict(v,status='INDEPENDENT_REVIEW_PASS',complete_semantic_review=True,complete_source_lines_read=127,
 mathematical_author='proper_joint_review',reviewer_authored_targets=[],source_defects=[],source_body_edits=False,
 author_final_inputs_sha256=sha(W/'AUTHOR_INPUT_LOCK.json'),author_final_freeze_sha256=sha(A/'FINAL_FREEZE.json'),
 native_gate_verification_sha256=sha(W/'evidence/verification.json'),report_sha256=sha(W/'REPORT.md'),
 semantic_review_sha256=sha(W/'SEMANTIC_REVIEW.md'),no_B_J_epsilon_input=True,
 actual_same_T_Nb_N_S_retained=True,actual_whole_I_positive_rescale=True,
 actual_whole_Nb_initial_original_h_formula=True,actual_common_N_scaled_h_formula=True,
 q_fixed_Nb_minus_T_assumed=False,full_initial_collar_patch_proved=False,root_acceptance_performed=False)
write('verification.json',combined)
write('PROGRESS.json',dict(status='INDEPENDENT_FINAL_PASS_ROOT_ACCEPTANCE_PENDING',recorded_utc=now,
 fresh_sources=2,all_owned=2,public=2,internal=0,private=0,complete_semantic_reading=True,
 retained_initial_family_proved=True,whole_I_positive_epsilon=True,full_initial_collar_patch=False,
 prescribed_U1_support=False,q_fixed_Nb_minus_T_assumed=False,B_proved=False,source_body_edits=False,
 original_poincare_complete=False))
files={str(p.relative_to(W)):sha(p)for p in sorted(W.rglob('*'))if p.is_file()and not p.is_symlink()
 and p.name!='FINAL_REVIEW_FREEZE.json'and '__pycache__'not in p.parts}
write('FINAL_REVIEW_FREEZE.json',dict(status='FROZEN_INDEPENDENT_REVIEW_PASS_ROOT_ACCEPTANCE_PENDING',
 recorded_utc=now,mathematical_author='proper_joint_review',reviewer_authored_targets=[],prior_authorship_disclosed=True,
 sources=sf['sources'],whole_lines_read=127,fresh_whole_sources=2,all_owned=2,public=2,internal=0,private=0,
 actual_loader_count=v['actual_loader_count'],reused_old_modules=v['accepted_prerequisite_matches'],
 tracked_hash_count=v['tracked_hash_count'],all_hashes_unchanged_after_final_check=True,
 regular_artifact_count=len(files),files=files,fresh_compiler_artifacts=fresh,
 verification_sha256=sha(W/'verification.json'),gate_verification_sha256=sha(W/'evidence/verification.json'),
 report_sha256=sha(W/'REPORT.md'),author_final_freeze_sha256=sha(A/'FINAL_FREEZE.json'),
 actual_retained_initial_family=True,whole_I_positive_epsilon=True,full_initial_collar_patch=False,
 prescribed_U1_support=False,q_fixed_Nb_minus_T_assumed=False,B_proved=False,canonical_writes=False,
 old_closure_rebuilt=False,root_acceptance_performed=False,original_poincare_complete=False,self_hash_excluded=True))
print('FINAL',len(files),'regular artifacts',sha(W/'verification.json'),sha(W/'FINAL_REVIEW_FREEZE.json'),flush=True)
