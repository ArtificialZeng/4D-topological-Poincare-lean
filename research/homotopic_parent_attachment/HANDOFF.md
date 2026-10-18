# Homotopic parent attachment — unfinished research handoff

Status: **work in progress; does not compile; not integrated into canonical308**. Work stopped immediately for the requested Claude ZIP handoff. No frozen or canonical source was edited.

## Files

- `JointRetracing.lean`: draft joint homotopy cancellation. It retains arbitrary parameter space A and uses explicit quarter-time, folded-loop-time, and scaled-time functions. No local compactness or pointwise choice of path homotopies is intended.
- `check.py`: official Lean 4.35 single-source check helper.
- `JointRetracing-check.log`: latest actual check, **exit code 1**. No author axiom gate or independent review has passed.
- `handoff-status.json`: exact draft source hash and status.

## Remaining immediate errors

The latest check reports: `if_pos` used against a dependent conditional; an incorrect `unitInterval.coe_one` identifier; two consequent real coercion arithmetic goals; and a missing simplification `scaleTime u 0 = 0` in the endpoint-relative proof. Deprecated conditional lemma spellings and unused simp warnings also remain. The draft is not a verified result.

## Intended actual theorem, not yet implemented

For arbitrary continuous maps `i : C(A,B)`, `f0 f1 : C(A,P)` and actual joint homotopy `H : f0.Homotopy f1`, construct `DoubleCylinderHomotopyEquiv.Span i f0 ≃ₕ Span i f1`, with both directions exactly identity on the original B and P branches. No attaching-map homotopy equivalence or cofibration is assumed.

Forward cylinder follows the target cylinder then `lower ∘ H.symm`; backward uses H.symm. The composite cylinder family is `((C.trans K).trans K.symm)`. The drafted cancellation first contracts the K-return loop jointly in A, then removes the stationary tail, fixing both cylinder endpoints at every time. Still required: finish this generic cancellation, implement interval-parametric adjunction descent twice, construct the two actual span maps and inverse homotopies, prove whole-B/whole-P formulas, and run complete official-source/public-axiom/closure-hash author and independent gates.

## Compatible independently developed work

`research/parent_sdr_attachment/ParentSDRAttachment.lean` belongs to the supported agent and handles the separate seam-fixed parent SDR replacement. Its author reported freeze SHA `1ffdda41fc3d324825342af0a588f057b707271638e52b979f872afd5141af5d` (25 declarations), pending the root's independent review. This handoff does not certify that other module.

The earlier four finite-child collar/absorption research sources were completed, independently reviewed, and integrated into canonical302; main canonical308 was reported uniformly passing by the root. This unfinished draft is an additional research artifact only. It proves no Casson-handle standardness, framing result, or final 4D identification.
