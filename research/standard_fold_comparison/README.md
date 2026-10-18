# Actual parent → explicit standard full-foot quotient

This batch constructs an independent explicit standard foot-identification quotient and a homeomorphism from the actual original one-kink parent to that quotient. All three proof sources are frozen in `source-freeze.json`. Their source order and public counts are 22 + 19 + 9 = 50.

## The independently defined target

In namespace `Poincare4D.StandardFoldComparison`, for a real `δ>0`:

- `Ball4` is the ordinary closed Euclidean four-ball and `FootParameters δ=I×closedBall(0:ℂ)δ`.
- `standardFoot hδ b q` is the boundary point given by `lowerHemisphere 2 (Lδ (F_b q))`, where `Lδ=CocoreCylinderCoordinates.longCylinderBall hδ` and `F_b=StandardJoiningCylinder.feetMap`. Thus the explicit long coordinates are `F_false(s,w)=(s,w)` and `F_true(s,w)=(3-s,w)`.
- `standardTube hδ (t,w)` is `lowerHemisphere 2 (Lδ (1+t,w))`, in the boundary of the same four-ball.
- `foldRelation hδ x y` means exactly that some common entire foot parameter q gives `x=standardFoot false q`, `y=standardFoot true q`. `Space hδ` is `Quot` of this generating relation, with the actual quotient topology. No geometric recognition field is included.
- `modelTube` is the standard tube after quotienting. Its two endpoint disks agree pointwise; `modelCircleTube` is the genuinely jointly continuous period-one version, with positive cut time t as its circle parameter.

These definitions use only the explicit standard sphere/long-cylinder maps. In particular, the target space or tube is not defined as an image under the desired comparison.

## Proof and actual terminal

`StandardFoldComparison.lean` first proves the generic consumer for a genuine sphere homeomorphism H whose full original ball parameterization satisfies `H(sphereBall negative d)=lowerHemisphere 2 d` for every d. `ballExtension H` is the proved Alexander extension, not an additional supplied map. Its boundary values retain all actual foot and tube parameters. The same actual homeomorphism `CocoreStandardAttachment.normalized negative` is used for both complete feet.

The descended map from the standard quotient to the actual parent is induced by `ballFold ∘ (ballExtension H).symm`. Its injectivity uses all cases of `CutParentBall.ballFold_eq_iff`, including the common original co-core parameter. Its quotient-map property is derived from the actual ball-fold quotient map and the actual Alexander homeomorphism. These facts produce a genuine homeomorphism, with no separation or standardness hypothesis on the new quotient.

`ActualStandardFold.lean` supplies H and its entire pointwise formula using canonical `DumbbellAmbientStraightening.ambientHomeomorph` and `ambientHomeomorph_ball`. Its terminal

`actualHomeomorph negative : GlobalSelfPlumbing.Space negative ≃ₜ ActualModel negative`

has **no additional H, matching, quotient-equivalence, or framing hypothesis**. The actual radius is the same public `ExplicitPeriodicTube.radius negative` used by the original tube and its full transverse disk.

Important pointwise interfaces:

- `actualBallExtension_feet` and `actualBallExtension_tube`: the entire original two feet and cut tube are carried to the explicit standard feet/tube.
- `actualHomeomorph_ballFold`: the full ball representative formula.
- `actualHomeomorph_cocore`: the entire original co-core parameter is preserved via the same normalized q.
- `actualHomeomorph_tube`: for every t∈I and every whole closed normal-disk parameter w, the original actual circle angle is `3/4+t`.
- `actualHomeomorph_periodicTube`: for every original circle angle θ and every such w, the resulting standard angle is exactly `θ−3/4`. There is no normal conjugation, omitted edge, center-only restriction, or uncalibrated orientation assertion.

## Validation and exact scope

Official Lean 4.35.0 fresh author validation is recorded in `evidence/verification.json`, with all public declarations and complete recursive import/configuration hashes. All three sources use canonical515 imports plus their own ordered source dependencies; no raw proof dependency, canonical overlay, or controlled-reference edit is used. Independent peer review is separately owned by `cell_stretching`.

This result identifies the actual parent with an explicit standard **full-foot identification quotient** and preserves its entire actual generator tube. It does not yet identify that independent quotient with a standard dotted-slice complement, identify the whole `outerMark` with an independent signed Whitehead attaching torus, or prove a preferred/Kirby zero framing. The independently defined dotted complement and its exact full-tube comparison remain a separate branch.
