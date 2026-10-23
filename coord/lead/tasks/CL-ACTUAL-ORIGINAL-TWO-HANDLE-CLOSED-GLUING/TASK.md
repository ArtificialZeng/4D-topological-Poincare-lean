# CL-ACTUAL-ORIGINAL-TWO-HANDLE-CLOSED-GLUING

Status: FROZEN SPECIFICATION; not a proved successor. Claude owns its implementation.

## Exact goal and original consumer

Prove `Poincare4D.ActualTwoHandleClosedGluingNext.originalTwoHandleClosedGluingTarget`, frozen in `source/OriginalTwoHandleClosedGluingTarget.lean`, and consume it with `exactOriginalTwoHandleClosedGluingRaw` in `source/OriginalTwoHandleClosedGluingRaw.lean`.

This preserves the complete original Morse/handle telescope, explicit N5 singleton premise, and every existing witness/output of `originalTwoHandleOverlapTarget`. Inside the SAME `Dtwo` existential it adds `closedWholeCellFaceConclusion actualCell Dtwo.actualCellEquiv a₂ a₃ Q`: a compact closed-union homeomorphism from the entire original two-cell plus the entire incoming three-face to the fixed model `StandardPair.H2 ∪ referenceMarkedFaces`. Its restrictions are pointwise SAME `Dtwo.actualCellEquiv` and SAME `Q`, including all original marked faces. It does not reselect the handles, transport, normalizations, or `Q`.

## Scope and pinned supplier

Assigned exclusive author scope: `research/git_claude/actual_original_two_handle_closed_gluing/` in the existing Claude-Q worktree. This scope is assigned now under current user authority. Do not edit suppliers or other writers.

Pinned supplier proof: `5ae5ce1db9cfa2aa9e9c474e8b82ed04de790582`; supplier scope `research/git_claude/actual_original_two_handle_incidence/`.
Terminal: `Poincare4D.ActualOriginalTwoHandleOverlapProof.originalTwoHandleOverlapTarget_holds`.
The frozen spec import already uses that original implementation.

## Producer leaves in dependency order

1. Prove `compactClosedGluingLeafTarget`. Reuse `Poincare4D.ActualReferenceFaceUnionProof.exists_union_homeomorph` in `actual_reference_marked_face_union/source/FaceUnion.lean:70`. Take compact source types `range actualCell` and `range a₂ ∪ range a₃`; seam type `{p : range actualCell × (range a₂ ∪ range a₃) | p.1.val = p.2.val}`. Actual maps are inclusions; model maps are the values of SAME `D` and `Q`. The supplied closed equality iff supplies precisely the two quotient fiber relations. Simplify source range union using `range a₂ ⊆ range actualCell`; target ranges simplify using `D.surjective` and `Q.surjective`. Prove compactness from continuous actualCell on compact K and continuous a₃ on its compact standard face. No new general topology infrastructure is needed.

2. Derive the leaf's **closed compatibility** from existing original outputs. For an a₃ point this is already the exact consequence in `GateTwoHandleOverlap.lean:247–255`: `Dtwo.every_original_cell_point`, `hQ3`, and `hInc`. For an a₂ point use original `law2`, `Dtwo.outgoing_formula`, `Dtwo.every_original_cell_point`, and `hQ2`; injectivity of SAME D then gives the reverse. Original law2 also gives `range a₂ ⊆ range actualCell`. These compatibility facts are intermediate conclusions, not new premises on the original theorem.

3. Destructure ONE call of `originalTwoHandleOverlapTarget_holds`, retain all witnesses, apply the leaf to SAME actualCell/Dtwo/a₂/a₃/Q, and append its result inside SAME Dtwo existential. Do not replay N3 or choose a different whole-cell parameterization. Compactness/continuity of the original cell and `cellCopy` come from the same existing supplier vocabulary; `TwoHandleLower.lean` already constructs this actualCell map continuously.

4. Prove the exact expanded raw consumer using the producer; preserve the old original target by projection in the gate. Run bounded official Lean 4.35 source-bound receipts, all-owned declarations std3/safety, exact raw consumer, and record proof SHA/handoff.

## Mathematical source and boundary

This is the compact Hausdorff adjunction/closed pasting step in the actual relative handle-cancellation assembly (Freedman 1982 §10), using the project's existing closed-quotient gluing theorem. It is not an assertion that Freedman's text directly contains this precise Lean formulation.

The fixed reference model cancellation is `ReferencePair.cp3Target` (`reference_23_pair_model/source/ReferencePairModelTarget.lean:73`): its domain includes the lower slab AND BOTH complete handles. This new task only supplies the complete two-handle plus incoming three-face chart needed before that eventual relative comparison. It does NOT supply a whole three-handle/global lower comparison, vertical/corner compatibility, support extension, or actual cancellation. No equality of two maps on any open overlap is assumed or claimed. The existing explicit N5 premise is retained and NOT discharged.

## Acceptance and exclusions

Required deliverable is the FULL original target and its exact raw consumer, not only the intermediate leaf. No sorry/admit/new mathematical axiom, no hidden successful gluing/extension input, no stronger original hypothesis, no alternate space. Preserve all source witnesses and existing outputs. Author gate is required; this spec's own successful compilation is only statement validation and is not evidence that its new conclusion has been proved.


## Dispatch pins

Specification and scoped review: `06fc2753c966d89deb9f71699214fa7443f57bcd` in codex-desk/research/git_codex/actual_two_handle_closed_gluing_next/. Reuse its environment and bounded builder with your own objects first. The previous author handoff is `415f7e977`. Do not re-read the whole project. ACK this exact new task, preserve frozen bytes, prove the full target, compile the raw and all-owned gates, commit and hand off. No model/account/payment/security changes or push.
