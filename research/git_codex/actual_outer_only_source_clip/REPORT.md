# Outer-only source clip and actual invariant open caller

Author-verified exact generic supplier. Independent major semantic review and
root whole-U cell compatibility, framing, regular-neighborhood and full original
Freedman4D obligations remain separate. This result does not claim those later
geometric conclusions.

## Exact raw and literal family

Raw freeze `72e98c216`, before producers. Raw source SHA256
`79b982f2318764ec5add654ff3ae0a6e26ad24ac0fdade663eea394277c6be4a`. Namespace
`Poincare4D.ActualOuterOnlySourceClip`.

```
outerOnlyClip r z = (r / max r ‖z‖) • z
outerOnlyHomotopy r (t,z) = (1-t) • z + t • outerOnlyClip r z
```

`outerOnlyClipTarget_holds : outerOnlyClipTarget` supplies, for every r > 0,
`OuterOnlyClipData r`: continuity of the clip, joint continuity of the literal
homotopy, identity at time zero, clip at time one, clip range in closedBall(0,r),
EVERY point of that closed disk fixed by both clip and homotopy, the latter for
ALL real times, clip constant along forward orbits, and the exact semigroup

```
H(s,H(t,z)) = H(s+t-s*t,z).
```

The semigroup is required on s,t in [0,1]; the proved helper actually allows any
real outer s when the inner t lies in [0,1]. `composed_time_mem` verifies the
composition time remains in [0,1] for both interval inputs.

## Actual radial proof

The max denominator is at least positive r, so the clip is continuous. Inside
the whole closed disk, the ratio equals one and every point is fixed; no
residual/hole information is consulted. Outside the disk, at time t in [0,1],
the literal homotopy is k times z with
`k = 1-t+t*r/‖z‖ > 0`. Its norm remains at least r, and direct cancellation in
the literal clip formula proves `clip(H(t,z)) = clip(z)`. Expanding the same
literal affine expression proves the semigroup. No inner hole projection or
residual-hole SDR is used or imported.

Thus all original inner foot-collar zero points lying in the original closed
disk remain fixed, even if absent from a chosen residual R. This is the needed
difference from a hole-removing residual retraction.

## Arbitrary caller, including holey and EMPTY cases

`outerOnlyInvariantRoomTarget_holds : outerOnlyInvariantRoomTarget` accepts any
compact R contained in closedBall(0,r) and any OPEN O containing R. It constructs
`OuterOnlyInvariantRoom r R O`, exposing geometry and the EXACT room

```
U = forwardCaller r O
  = {z | ∀ t ∈ Icc (0:ℝ) 1, outerOnlyHomotopy r (t,z) ∈ O}.
```

For each z in this actual set, the compact time set [0,1] times the singleton z
lies in the open preimage of O under the jointly continuous H. The true
`generalized_tube_lemma` supplies an open spatial neighborhood whose whole time
orbit remains in O. Hence U is OPEN; it is not a successful-room premise.

Time zero gives U ⊆ O. Because the whole disk is pointwise fixed,
`disk_caller_in_forward` proves the stronger statement
`O ∩ closedBall(0,r) ⊆ U`. In particular R ⊆ U without requiring any inner foot
collar to belong to R. The semigroup and actual time-composition bound prove
`MapsTo H(t) U U` for every t in [0,1]. Time one and clip range then give
`clip(U) ⊆ U ∩ closedBall(0,r)`.

No R or O nonemptiness, contractibility, connectedness, or full-disk-in-O premise
is present. Holey/disconnected and EMPTY callers are included. The argument in
fact does not require R compact; the contract keeps that original input, while
compactness used by the proof is the true compact TIME interval. The endpoint
lands in U intersect the original disk, rather than claiming a retraction onto
an arbitrary holey residual R.

## Source-bound verification and API

Environment/build wrapper copied from the validated root
`actual_original_full_foot_product_isotopy`, with only this unique objects/
prefix and no provider/alias reordering. Mathematical source imports only
Mathlib modules; it imports no old project residual/hole retraction. Official
Lean 4.35.0, autoImplicit=false, source snapshots and bounded RSS/time.
Exact final receipts, hashes and gate counts are in `VERIFICATION.json`: four
final clean source-bound builds, ALL 64 owned/private 0/generated 6, combined
proof closure 16,055, STD3, 24 required suppliers, three old-hole map exclusions,
and two unchanged literal frozen target types.

The audit checks every owned/generated declaration, both exact unchanged raw
producer types, only propext/Classical.choice/Quot.sound, no owned axiom/unsafe/
partial/implementedBy, no unsafe constant in the combined actual proof closure,
and actual literal-clip/radial/semigroup/compact-time tube/forward-caller
suppliers. It explicitly excludes old holeProjection/radialRetraction/
radialRetractionV2 constants. Final source-bound builds have no errors or
warnings; failed development attempts are retained without being counted as
final proofs.

Import `OuterOnlyInvariantRoomMain`; obtain G via
`outerOnlyInvariantRoomTarget_holds r R O hr hRcompact hRdisk hO hRO`.
Use G.geometry, G.U/G.U_formula/G.U_open/G.residual_in/G.caller_in,
G.invariant and G.endpoint_in. The basic geometry is independently available
through `outerOnlyClipTarget_holds`.

Only this assigned new scope was written. Prior suppliers, root parent work,
other authors, shared integration state, synced sources and external
models/sessions/UI were untouched.
