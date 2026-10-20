# DS087 exact continuation of actual DS086 CP2/CP3

Same exclusive existing scope /Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-086-protected-regular-end-transport/. DS086 process is confirmed terminal STEP_LIMIT, lease HANDED_OFF. Root preserved its entire draft in an explicit WIP Git commit, not a proof candidate. You own this exact continuation, no overlapping author. Root commits final host handoff. Do NOT create any new geometry, model, namespace, source scope, agents, Git or Engine operations.

## Actual state (not a survey)

The saved 479-line ProtectedRegularEndTransport.lean already contains all CP1-CP3 constructions. CP1 was actually compiled/audited14-owned, but after its valid checkpoint you appended CP2/CP3 at step40 without compiling; the old READY is now stale and rightly rejected. Root ran the current source once and saved exact diagnostics in build/ProtectedRegularEndTransport-006.txt. No compiler installation or dependency rebuild is needed. The missing slab dependency was an initial ROOT environment-preseed omission, not a mathematical failure; your earlier correction is preserved and current imports load successfully. Existing FAILED receipts must remain as history, but FINAL newest matching main/Audit receipts must pass.

The remaining diagnostics are TWO repetitive issues, not a new theorem:

1. At lines220,234,326,340 and corresponding structure field proof terms398/403/408/413: `by rw [hbottom]; exact x.property` has goal membership in `sublevel g a/b`, so rw cannot see g until unfolded. Explicitly `change g (bottom (U:Set P) x.val) <= a` (or b and y; top mirror), THEN `rw [hbottom]`; exact x.property. Same structure field terms. This only exposes the existing definitional membership; no hypothesis changes.

2. At lines246/258/352/364 and corresponding structure fixed fields420/422/424/426: equality between x:sublevel(a) and mapped point:sublevel(b) is ILL-TYPED because the two subtype types differ. The intended original task is physical point fixing, so state equality of UNDERLYING VALUES: `(originalBottomSublevelHomeomorph R hbottom x).val = x.val`, and inverse analogue, top mirror. In structure fixed fields also use `(bottomSublevel x).val=x.val`, etc. Remove `apply Subtype.ext` if the new goal is already the ambient point equality, then apply the proved CP1 *_fixed lemma. Do not introduce a false subtype equality or a new implication premise. This is the exact originally requested point-fixing meaning, not a weakened mathematical conclusion.

The final unknown-constant error in the producer is downstream of these declaration elaboration failures and should disappear after correcting them. No broad grep/API hunt is needed.

## Finish, do not expand again

- Read only current saved source and latest006 diagnostic file.
- Repair the two patterns in place in this sole authorized scope.
- `python3 compile.py ProtectedRegularEndTransport` until actual zero-warning exit0; reserve most budget for saved-source gate rather than more statements.
- `python3 make_audit.py ProtectedRegularEndTransport` (root cached moduleNames header outside the constants loop without reducing any owned/private/generated/axiom/unsafe/partial/implementedBy check).
- `python3 compile.py Audit`.
- `python3 finalize.py --main ProtectedRegularEndTransport --next-step 'CP1-CP3 actual compiled: both original end ambient and literal end-sublevel maps from one internally selected protected transport, with all forward/inverse/fixed point formulas' --inherited b004164606fdcbe00408339d129d2bac5c8da6fb d30747b0a6ddd843ef820221bf7f6e24a464273e`
- Confirm READY_FOR_COMMIT.json hashes match the CURRENT two saved Lean files. Only then write short REPORT; regenerate finalize once more after REPORT so it is included. No extra Lean edits after final gate/READY. Do not append an uncompiled next stage at the last tool step again.

Final producer `exists_protected_regular_end_transport` must still invoke the original protected regular transport supplier ONCE from U/g/f0/f1/hg/hsub/baselines/d<a<b and all-three-strata regularity. No desired R/maps/field/flow/trace premise. Both original ends and U empty stay covered. No cancellation/Whitney/DET/product/Poincare claim.

Current fixed task is bounded40 steps/1200s under existing provider/model/daily cap; no counter reset or paid fallback. Target finish well before step25. Root owns next consumer, do not start another goal or wait for ordinary review after valid handoff.

Preserved draft WIP SHA: 4211f5a3787f71c2fb4c3122783670bf7a807ee9
