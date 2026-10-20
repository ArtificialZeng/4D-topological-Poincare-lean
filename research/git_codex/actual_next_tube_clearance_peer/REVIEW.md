# Independent semantics review: PASS for the stated conditional clearance

Reviewer: internal Codex arc_api_hint, 2026-10-20.

Reviewed frozen sources in
`research/parallel_codex/common_level_next_20261020/`:

- `ActualCircleNormalValue.lean`: SHA-256
  `9e3390043df6a6437be1624be4943daff23d5e08d5d2d63ff9546d866a60ee1d`.
- `ActualNextAttachingTubeClearance.lean`: SHA-256
  `371c11adc983adbe184c56df8beeff2aa9837ced4daa9d4d6c19e8a349061323`.

Both current hashes match the supplied frozen hashes and the successful
source-stable build receipts. I inspected the source, REPORT, verification
JSON, receipt JSONs and the all-owned audit log, plus directly required source
signatures. No new compilation or library rebuild was needed. The recorded
audit lists 19 owned declarations with only propext, Classical.choice and
Quot.sound. This review is independent source-semantic assessment, not a new
compiler receipt or a certification of all transitive source history.

## What is actually established

1. The source circle is literally `CellBoundary 2`, equipped by the existing
   `ActualIndexTwoAttachingTube` API with the E1 = EuclideanSpace R (Fin 1)
   model. `ActualCircleNormalValue` preserves that model. Its finrank argument
   proves nonsurjectivity of the actual tangent map into E2, using 1 < 2;
   it does not substitute a ChartedSpace R instance.
2. The small normal parameter is produced internally. The normal reading is
   the first coordinate of the inverse of the actual tube diffeomorphism.
   The compact core identity is proved with that actual inverse. The compact
   closed product supplies compactness of the core through compactness of Y
   and Hausdorffness of X. Sard supplies a measure-zero bad image, and a
   positive-measure ball produces a value outside it. Every possible meeting
   of the chosen slice with the whole circle is shown to lie in that bad
   image. No desired avoidance, derivative-rank condition, Sard value or
   compact core is assumed.
3. The consumer retains the SAME `Dq : MorseChart 5 2 ... cQ fiveModel g` and
   the SAME literal level `cQ - handleHeight Dq`. The earlier belt is
   transported from `c2 + (handleRadius D2)^2 / 2` by the supplied `B.maps`,
   and `movedBeltAtNext` is the actual full-level ambient endpoint applied to
   every old transported belt point. The endpoint theorem identifies that
   whole map with the selected normal slice, pointwise for every u.
4. K is exactly the range of that moved whole S2 map. Its compactness follows
   internally from continuity of the actual ambient diffeomorphism composed
   with the actual smooth transported belt and compactness of CellBoundary 3.
   It is not a caller-selected compact obstacle.
5. The uniform-radius producer is applied to the original attachingTubeMap
   of the SAME Dq, with compact circle parameter CellBoundary 2. Its output
   controls every normal vector of norm <= the produced radius and every
   circle point. Halving the positive radius gives the advertised independent
   `0 < rho < handleRadius Dq`. The conclusion explicitly covers the CLOSED
   normal subball, including its boundary, not only the zero section or one
   normal direction. Since rho is strictly below handleRadius, every vector
   in that closed subball belongs to the original open tube domain.
6. The restricted target and homeomorphism are the existing restrictions
   defined by Dq's original inverse-chart positive coordinate. The zero
   section equality is retained for every original circle parameter. The
   final open-target avoidance follows from surjectivity of that same
   restricted product and the closed-subball avoidance.

## Residual assumptions and scope

- P is a Hausdorff smooth manifold modeled on Euclidean4, U is open, and g
  on the original CappedCylinder is smooth in its native five-dimensional
  model.
- BOTH original index-two charts D2 and Dq are supplied. This theorem does
  not obtain them from a selected critical-point family or prove an ordering
  or adjacency relation between their critical values. “Earlier” and “next”
  describe their intended application, not extra output.
- `RegularBand U g a b` is supplied. Its native field excludes all native
  critical points over the ENTIRE closed band; its bottom and top fields
  require noncriticality of the literal physical-end restrictions throughout
  that window. Membership of both exact energies in that band is supplied.
- `SmoothTransportFamily U g hg a b R` is supplied. Its actual type includes
  a `SmoothRegularFlow`, the smooth level diffeomorphisms, the flow and inverse
  formulas, end-membership equivalences and cocycle/self laws. Thus this is
  an actual existing transport-family consumer, not a new flow producer.
- Epsilon is positive. Positivity of both handle radii, circle smoothness,
  the small parameter, whole moved image compactness and the smaller normal
  radius are derived internally.
- The theorem does not assert pointwise preservation of both physical ends
  by the new ambient move. That requires the appropriate original tube
  interior/JointFamily supplier if needed downstream. It also gives no
  transport across the critical value cQ, no complement crossing equivalence,
  no common-level placement of every handle, and no finite-family iteration.
- No Whitney disk or move, dual system, cancellation, DET, product structure,
  simple connectivity of a FullLevel, or original Poincare conclusion is
  certified by this result or this review.

## Reporting note

The REPORT correctly makes the regular band and supplied smooth transport
explicit. Its sentence “No ... flow ... is an input” should be read with that
qualification: B itself contains dynamics : SmoothRegularFlow. Rewording it
as “no additional flow is requested beyond the supplied actual B” would make
the literal interface clearer. This is a scope-wording issue, not a defect
in the Lean theorem or the clearance proof.

No author source, task state, integration file, shared index or Git commit was
modified by this review.
