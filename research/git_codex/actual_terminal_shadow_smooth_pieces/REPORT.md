# CX-ACTUAL-TERMINAL-SHADOW-SMOOTH-PIECES

AUTHOR_VERIFIED; frozen Target/Raw `58163ac60` unchanged. This is an original geometric producer for the p.389 arc/annulus general-position application, not the application or Casson standardness.

## Proved on the same original data

Namespace `Poincare4D.ActualTerminalShadowSmoothPieces`; import `TerminalShadowSmoothMain`.

- `localPieces`: for each original kink sign, 18 compact closed subsets cover the entire parameter square. Each has a globally smooth physical representative agreeing with the ORIGINAL local plumbing ray on the whole subset, including its edges.
- `outsideExtension_contDiff` and `outsideExtension_agrees`: the original translated outside ray has a globally smooth physical extension for every actual port.
- `original_halves`: both full original half-circle parameters match the same finite plumbing homotopy, at every time.
- `original_stage_ray`: exact pointwise identification of the original Stage ray and the terminal block homotopy, for every original tree, stage and terminal port.
- `original_shadow_halves`: the actual complete annular shadow, with its original convex-combination clock and both endpoints, is realized by these local/outside rays.
- `terminalShadowSmoothTarget_holds` and `exact_consumer`: discharge the complete frozen conjunction with no supplied smoothness, replacement annulus or success package.

## Argument and provenance

The original `LocalPlumbingInwardCollar.homotopy_boundary_formula` gives physical radii `t*r + (2-t)*max sigma 0` and `t*r + (2-t)*max (-sigma) 0`. Restricting the already proved 18 closed periodic-boundary cells to the longitudinal parameter supplies each globally smooth branch. The outside contraction is the original translated base curve with normal coefficient `t*r`. The circle and Stage identifications use the canonical original half-circle coordinate equations and the terminal branch of `actualRay_local`.

Reuse: root periodic-boundary decomposition `c76c08247`, terminal annuli `1ea969c9a`, and canonical LocalPlumbingInwardCollar/FiniteTubeCoreCoordinates. No reconstruction of generic general position or isotopy. Mathematical source: Freedman 1982 printed p.389, the original terminal-circle shadows preceding the arc-avoidance application.

## Validation

Official Lean 4.35.0, six final receipts listed in VERIFICATION.json, exit 0 and zero warnings. All 44 owned declarations (16 generated) and their 82,532-declaration union closure: only `propext`, `Classical.choice`, `Quot.sound`; unsafe/partial/implementedBy/axiom safety gate and exact raw consumer passed. Initial unsuccessful compilation receipts are preserved; their recovery expressions are not accepted results. No whole-library recompilation.

## Honest remaining inputs

Physical representatives are not yet finitely many compact pieces in the canonical INTERIOR charts. That requires actual block-boundary exclusion, affine readouts at seams, and compact parameter refinement. The older Stage retained-boundary law is relevant but must not be conflated with the finite block physical boundary.

Changed-C_j Casson-move arcs, original localization and multi-chart composition, whole glued Stage PS compatibility, prescribed framing and generator disks, six-stage reembedding/control/design, infinite Casson standardness/shrinking, embedded Whitney disks/DET, unconditional actual 2/3 cancellation and same-W product, smoothing, and the full original theorem remain open in this library. No immersion or injection at time zero is asserted. No global completion percentage inferred.
