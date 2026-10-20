# Actual same-tube compact ambient isotopy — author result

Task `CX-ACTUAL-TUBE-PARALLEL-AMBIENT-ISOTOPY`.
Status **AUTHOR_KERNEL_AND_ALL_OWNED_PASS**. Independent semantic acceptance
is separate. Namespace `Poincare4D.ActualTubeParallelAmbientIsotopy`.

## Actual mathematical outcome

Given the genuinely existing original smooth whole tube
`T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂4⟯ O`, with `0<r`,
`actualTubeAmbientDiffeomorph O T hr a t` is a GENUINE ambient diffeomorphism
of the SAME original four-dimensional halfspace manifold X, for every real
time. It is constructed internally, not supplied as a desired map or flow.

The same real compact set
`K = wholeTube O T '' normalClosedProduct (3*r/4)` works for all times.
The time map is pointwise identity outside K, time zero is identity on ALL X,
negative time is the actual inverse, and the map on X times real time is
jointly C∞, including across the edge of the original open tube.

If `norm a < r/4`, every original sphere point follows the exact path
`Ψ_t(T(0,u))=T(t*a,u)` for ALL t in [0,1] and ALL old S2 points u.
In particular time one takes the ENTIRE OLD zero sphere to the NEW parallel
slice. The new slice is never silently equated with the old sphere.
A real protected set disjoint from K is fixed pointwise at every time.

`exists_actual_ambient_finite_transverse_parallel_slice` internally consumes
external DeepSeek DS092's finite-family Sard producer at radius
`min(user_epsilon,r/4)`. It chooses ONE actual arbitrary-small a for the whole
finite original family, realizes that same a by the actual ambient isotopy,
and obtains actual transversality and finite parameter and point meetings.
No desired regular value, transverse map, rank, finite-set certificate or
ambient map is an input. The source f_i maps and their previously existing
actual normal frames remain explicit genuine original geometry.

## Real original-D/B consumer and boundary precision

`actualBandAmbientBeltDiffeomorph D₂ h₂ B t ht a τ` uses the OLD index-two
Morse tube and SAME existing produced smooth regular-band family B. It acts
on the literal `FullLevel U g t` in its actual canonical halfspace C∞ atlas.
`actualBandAmbientBelt_endpoint` proves that its actual time-one map takes
EVERY point of the OLD `bandBeltSphere` to the proved NEW
`actualBandParallelBeltSphere`. Joint smoothness is also proved on the whole
original level times time.

`exists_actual_band_ambient_transverse_belt` chooses a internally and gives
the actual ambient realization against the unchanged original index-three
attaching sphere, plus genuine transverse finite meetings. Original D₂/D₃,
regular-band membership, and B remain explicit. No new global ordered middle
level or common band for arbitrary original handles is asserted here.

An ARBITRARY input Morse chart D is not silently assumed to have its whole
tube in native interior. The intermediate boundary-protection theorem
`actualBandAmbientBelt_fixes_ends` explicitly requires that genuine old tube
interior geometry. For an ACTUAL `JointFamily F`,
`actualJointBandAmbientBelt_fixes_ends` DISCHARGES this geometry internally:
`indexTwoChart(F.interior.D p) hindex` is only real reindexing along hindex=2,
`jointBeltTube_native_interior F p` comes from `F.interior.interior`, SAME B
preserves physical-end membership, and `CappedBoundary.boundary_eq_ends`
then proves the compact core misses BOTH original physical ends. Consequently
ALL real ambient time maps fix BOTH original physical ends POINTWISE. This
is the exact same D, same B, and same ambient map, not a second replacement
chart or separately chosen support. No desired support/fixing input remains
in this actual-family boundary consumer.

## Proof bodies

1. `NormalPlaneCutoff`: actual smooth bump β=1 on radius r/2, zero beyond
   3r/4; genuine plane field V(x)=β(x)*a; actual compact support.
2. `CompactNormalPlaneFlow`: at every field zero, true ODE uniqueness gives
   a constant maximal curve. Restarting a trajectory at an exterior point
   shows its only possible exterior point is its initial point. Therefore
   every maximal curve is confined to `insert x K`, a real compact set.
   The existing proved escape theorem yields ALL-TIME existence. Actual
   smooth dependence and the true autonomous flow law produce actual C∞
   diffeomorphisms with negative-time inverses. No complete-flow certificate
   is assumed.
3. `NormalPlaneDynamics`: actual compact field instance, plane stationarity,
   all-time old-ball invariance, and exact 0-to-t*a via genuine plateau and
   integral-curve uniqueness on a neighborhood of [0,1].
4. `NormalProductDynamics`: restrict to the genuinely invariant OLD normal
   ball; take the product with the ENTIRE unchanged old S2; actual inverse,
   product joint smoothness and exact zero-section track.
5. `CompactIdentityExtension`: a genuine open diffeomorphism identity off
   K extends to the SAME ambient X. Its inverse is proved by the actual open
   inverse. Smoothness uses the actual open domain near O and identity on
   X minus closed K. Joint smoothness uses the true open product preimage;
   no boundarylessness of X is introduced.
6. `SameTubeCompactDynamics`: conjugate the same product dynamics by SAME
   original T; prove real compact core, original-O containment, stationarity,
   joint smoothness and exact whole-zero-section track.
7. `ActualTubeAmbientDynamics`: all original geometry supplies the previous
   extension certificates internally, producing the true ambient family.
8. `AmbientTransverseParallelSlices`: exact ambient endpoint identity and
   real finite-family Sard consumer, with external DS092 attribution.
9. `ActualBandAmbientBelt`: SAME original D/B concrete ambient consumer.
10. `ActualBandAmbientEnds`: original native-interior and real physical-end
    membership proofs, and actual JointFamily discharge described above.

## Compiler, axioms and provenance

Ten mathematical sources plus Audit: actual official Lean 4.35.0 exit 0,
zero warnings. All **120 new Codex-owned declarations**, including generated
and private declarations, pass standard-three-axiom and unsafe/partial/
implementedBy/owned-axiom gates. Exact final source SHA256s and selected
matching-source success receipts are in `verification.json`.

The **three external DeepSeek DS092 declarations**, in its TWO mathematical
sources, are separately counted and audited; proof commit
`dc97edbe98c82878e4eb90918ad1611ce33effb6`. Their source bytes were checked
against that immutable Git commit. They are not new Codex mathematics.
The old parallel-transversality chain is dependency
`9f59128356590a590069fdde5be546b8472739ff`, not new progress counted here.

The eleven precisely needed reference ODE modules were compiled from ORIGINAL
UNCHANGED source, zero warnings, no compatibility patch. Their 133 declarations
were separately audited standard-three-axiom and safety gates, and are REUSED
reference mathematics, not new authored progress. A private local namespace union now uses physical directories and read-only
leaf aliases for unchanged reused reference objects. Every one of the eleven
new build targets has its own independent physical file. An initial directory
alias caused three previously absent required ODE object caches (EuclideanCk,
EuclideanLocalCk, LocalIntegralCurve) to also be added in an older cache; no
pre-existing object or mathematical source was overwritten. These cache
additions are preserved and explicitly recorded, not erased. The corrected
builder enforces physical output directories. Only the precisely needed
reference source modules were built, not the whole library.

## Scope limits

No global Boundaryless X or W. Only genuine E2 is used as boundaryless ODE
source. No full-family protection under successive independent moves,
attachment-invariance theorem, trajectory-system general position, native
critical-value swap, geometric duality, oriented algebraic intersections,
Whitney boundary-framing extension/disk/move, Casson/DET, 2/3 cancellation,
proper product, or original Poincare conclusion. In particular this actual
sphere ambient isotopy alone does not prove original handle-attachment data
may be replaced without further compatibility proof.
