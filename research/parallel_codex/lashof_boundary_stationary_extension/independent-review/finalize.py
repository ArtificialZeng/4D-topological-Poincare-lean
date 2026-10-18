"""Finalize the exact bounded nonauthor two-source review, after native PASS."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json
W=Path(__file__).resolve().parent;ROOT=W.parents[3]
read=lambda p:json.loads(Path(p).read_text())
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
write=lambda n,v:(W/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
v=read(W/'evidence/verification.json');assert v['pass']and v['fresh_whole_sources']==2 and v['all_compiled_declarations']==2
sf=read(W/'SOURCE_FREEZE.json')
for d in sf['sources'].values():assert sha(ROOT/d['source'])==d['sha256']
b=read(W/'evidence/hashes-before.json');a=read(W/'evidence/hashes-after.json');assert b==a
for n,h in a.items():assert sha(ROOT/n)==h,('post-gate input drift',n)
fresh=read(W/'evidence/fresh-object-artifacts.json')
for n,h in fresh.items():assert sha(ROOT/n)==h
ob=read(W/'evidence/overlay-before.json');oa=read(W/'evidence/overlay-after.json');assert ob==oa
for n,p in oa.items():assert str((ROOT/n).resolve())==p
now=datetime.now(timezone.utc).isoformat();lock=read(W/'INPUT_LOCK.json')
report=f'''# Boundary-stationary J producer — independent PASS

The nonauthor reviewer read both complete frozen sources,263 lines (177+86), all actual proof statements/bodies, PROOF_NOTES, the frozen168-line uniform template and the original printed316–317 scans. No mathematical blocker was found. Official Lean4.35.0 fresh-compiles both whole targets from an empty independent object directory with zero diagnostics. Native ownership census covers exactly2 compiled/public declarations,0private/generated/internal, with only `propext`, `Classical.choice`, `Quot.sound`, and rejects own axioms, unsafe/partial declarations or `implemented_by` replacements. Full semantic details are in [SEMANTIC_REVIEW.md](SEMANTIC_REVIEW.md).

The first theorem actually exposes compact T⊂N₀ from the accepted near-inclusion section construction. It normalizes by B_p⁻¹, applies that section, takes a uniform local-time neighborhood by the compact-P tube lemma, and restores R=B_p∘A. Since the REAL correction A is identity off REAL T, R=B_p there. Actual joint inverse, initial whole-homeomorphism equality, original-f agreement, compact support and optional full normalized-parameter identity remain proved.

The final theorem does NOT take B, a desired J or stationarity as a premise. It calls the PROVED cubical_extension on the original time-zero slice and compact closure(D₂)⊂W. This produces B agreeing with the SAME original h(q,0) on that WHOLE closure. Applying the first theorem with N₀=D₂ gives T⊂D₂, hence J(q,t)=B_q=J(q,0) pointwise on all Ω\\D₂. Openness puts every frontier point outside D₂; closure containment supplies its actual original source lift. Thus the exact original-h boundary formula is proved for EVERY physical frontier point and EVERY selected time. The initial normalization is J(0,0)=id only; an entire normalized parameter face is not silently assumed.

## Precise published scope

This is an actual boundary-stationary LOCAL J producer. Printed316 item1 additionally requires identity outside a preselected U₁. This terminal does not input U₁ or prove that its constructed common compact S lies in U₁. It proves time stationarity relative to B outside D₂, NOT identity there. Identity in both directions is proved outside its actual constructed S⊂Ω. The actual time domain is an open V⊂I containing0; a literal [0,ε] presentation is not separately returned. The WHOLE frontier pointwise original-h equality is genuine; it is not substituted for the missing prescribed-support condition.

Printed317's vertical squeeze, subsequent common-support arrangement, full putting-in-good-position, the relative handle B consumer, smoothing and original Poincare completion are NOT proved. Root explicitly agreed with this scope before the gate. No source was modified to hide or repair it.

## Exact verification/reuse scope

The loader has {v['actual_loader_count']:,} actual headers matching the complete recursive source graph:2fresh targets and{v['accepted_prerequisite_matches']:,} read-only reused modules, including{v['accepted_research_object_count']} accepted research objects. Every selected old source/main-object pair matches the exact ROOT_ACCEPTED fullC5 or uniform015 evidence. The target two modules are loaded only from this review's fresh object directory; no author/development target fallback exists. Actual namespace paths are supplied by a certified per-file union. All {v['tracked_hash_count']:,} tracked source/main-object, research companion, tool/configuration/control hashes and all fresh target artifacts remain fixed. The accepted-link physical destinations are unchanged. The original primary-scan files are also hash-locked.

Both accepted prerequisite receipts and their {len(lock['frozen_artifacts'])} unique frozen regular artifacts are checked, along with the author's final immutable artifacts. Old prerequisites are NOT rebuilt or newly all-declaration-audited. Old native companion digests are reused through accepted manifests, not globally rehashed again; actual selected source and main-object hashes and research companions ARE rechecked. No default Lake or canonical integration is performed.

A preserved metadata preflight failure occurred BEFORE any Lean call: the author-local `checkpoint.md` manifest key collided with a different project-root file under a naive exists-based resolver. `attempts/01-preflight-manifest-relativepath/` retains that exact script/log. Resolution now uses explicit author-relative names or explicit project-root prefixes, with every original frozen SHA still required. No source, proof object or acceptance requirement was changed.

Role disclosure: proper_joint_review authored these TWO targets; geometry_replacement did not. The reviewer authored some earlier prerequisites, including parameter pasting and cube/source adapters. Only their separately accepted nonauthor objects are reused. Upstream authorship independence is not claimed; this is a nonauthor review of the two current targets. The original mathematical sources, author freezes, old caches and root state files were read-only throughout.

Evidence: `evidence/verification.json`, `evidence/all-compiled-declarations.json`, `evidence/actual-loader.json`, `INPUT_LOCK.json`, `SOURCE_FREEZE.json` and the final regular-artifact manifest. Root acceptance is a separate action.

## Frozen target sources

'''
for m,d in sf['sources'].items():report+=f"- `{m}` ({d['lines']} lines): `{d['sha256']}`\n"
(W/'REPORT.md').write_text(report)
(W/'HANDOFF.md').write_text('''# Handoff

Independent semantic + fresh2/all2 review is FINAL PASS. New mathematical source is unchanged and only this review directory was written.

`REPORT.md` gives exact result, reuse/role scope and the missing prescribed-U1 support/squeeze boundary. `SEMANTIC_REVIEW.md` records full263-line proof reading and original scans. `verification.json` combines semantic and native evidence; `evidence/verification.json` is the fresh native gate. `evidence/objects/` holds only the two independent fresh targets. `INPUT_LOCK.json` binds exact accepted prerequisite and immutable author records. `FINAL_REVIEW_FREEZE.json` freezes all regular review files; readonly accepted-object symlinks are recorded separately and not counted as fresh.

This is a genuine J producer from original h and actual proved cubical extension. It is not full p316–317 good-position, prescribed support, relative handle B, smoothing or Poincare. Root must separately accept this review. No new work was started after this handoff.
''')
combined=dict(v,status='INDEPENDENT_REVIEW_PASS',complete_semantic_reading=True,complete_source_lines_read=263,
 source_defects=[],source_body_edits=False,source_hashes=sf['sources'],
 author_final_inputs_sha256=sha(W/'AUTHOR_INPUT_LOCK.json'),
 native_gate_verification_sha256=sha(W/'evidence/verification.json'),
 report_sha256=sha(W/'REPORT.md'),semantic_review_sha256=sha(W/'SEMANTIC_REVIEW.md'),
 exact_actual_J_producer_proved=True,prescribed_U1_support_proved=False,
 exterior_identity_claimed=False,whole_closure_time_zero_agreement=True,whole_frontier_all_time_agreement=True,
 root_acceptance_performed=False)
write('verification.json',combined)
write('PROGRESS.json',dict(status='INDEPENDENT_FINAL_PASS_ROOT_ACCEPTANCE_PENDING',recorded_utc=now,
 fresh_sources=2,all_owned=2,public=2,internal=0,private=0,complete_semantic_reading=True,
 actual_J_producer_proved=True,prescribed_U1_support=False,squeezing=False,good_position=False,
 preserved_mechanical_preflight_failures=1,
 B_input_proved=False,source_body_edits=False,original_poincare_complete=False))
files={str(p.relative_to(W)):sha(p)for p in sorted(W.rglob('*'))if p.is_file()and not p.is_symlink()
 and p.name!='FINAL_REVIEW_FREEZE.json'and '__pycache__'not in p.parts}
write('FINAL_REVIEW_FREEZE.json',dict(status='FROZEN_INDEPENDENT_REVIEW_PASS_ROOT_ACCEPTANCE_PENDING',
 recorded_utc=now,mathematical_author='proper_joint_review',reviewer_authored_targets=[],prior_authorship_disclosed=True,
 sources=sf['sources'],whole_lines_read=263,fresh_whole_sources=2,all_owned=2,public=2,internal=0,private=0,
 actual_loader_count=v['actual_loader_count'],reused_old_modules=v['accepted_prerequisite_matches'],
 tracked_hash_count=v['tracked_hash_count'],all_hashes_unchanged_after_final_check=True,
 regular_artifact_count=len(files),files=files,fresh_compiler_artifacts=fresh,
 verification_sha256=sha(W/'verification.json'),gate_verification_sha256=sha(W/'evidence/verification.json'),
 report_sha256=sha(W/'REPORT.md'),source_freeze_sha256=sha(W/'SOURCE_FREEZE.json'),
 actual_J_producer_proved=True,prescribed_U1_support_proved=False,squeezing_or_good_position=False,
 B_input_proved=False,canonical_writes=False,old_closure_rebuilt=False,
 root_acceptance_performed=False,original_poincare_complete=False,self_hash_excluded=True))
print('FINAL',len(files),'regular artifacts',sha(W/'verification.json'),sha(W/'FINAL_REVIEW_FREEZE.json'),flush=True)
