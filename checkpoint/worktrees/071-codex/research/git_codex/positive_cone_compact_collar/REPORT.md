# Compactly supported positive-cone rectangle/ellipsoid isotopy

CX-POSITIVE-CONE-COMPACT-COLLAR; Codex author verified.

## Exact proved producer

`Poincare4D.PositiveConeCompactCollar.Config` has only numerical data r₀,h,r₁,L,
the three required positivity proofs, sqrt(r₀²+2h)<L and r₁<L. There is no
homeomorphism, comparison, continuity, normal form or support assumption.
A concrete kernel-checked Config witness is supplied (1,1,1,4).

On the ORIGINAL positive cone `EucFin m × NNReal`, including m=0, define
ρ=sqrt(‖v‖²+2t), B=max(‖v‖/r₀,sqrt(t/h)), and a=ρ/B off the origin.
The original rectangular boundary radius a is positive and below L. The
already proved one-dimensional compact collar with parameters (a,r₁,L) acts
on ρ; its ratio to ρ scales v and its squared ratio scales original physical t.
The origin is fixed. This explicitly constructs `compactHomeomorph C s`.

The following all hold without further mathematical inputs:

* `continuous_compactForward` and `continuous_compactBackward`: joint continuity
  on the whole closed time interval times the whole cone, including the origin;
* `compactHomeomorph_zero`: time-zero is the identity;
* `compactForward_eq_raw_on_rectangle`: at EVERY time the WHOLE original
  rectangle ‖v‖≤r₀, t≤h has exactly the original raw radial formula;
* `compactHomeomorph_one_image`: time-one maps that rectangle exactly onto
  ‖v‖²+2t≤r₁²;
* `compactForward_fixed` / `compactBackward_fixed`: both maps are exactly the
  identity whenever original energy≥L², uniformly in time;
* `compactForward_boundary_iff`: t=0 iff t after mapping is zero;
* `compactForward_on_ray`: every point stays on its original positive
  anisotropic ray;
* `compactForward_outer_mem_iff`: the SAME outer energy ball is invariant;
* `displacement_tsupport_subset` / `displacement_hasCompactSupport`: actual
  displacement in the original ambient `EucFin m × real-time` has compact
  support inside that SAME compact energy ball for every time.

Compactification is not claimed to commute with arbitrary global dilations;
that would contradict having a fixed physical outer radius. Ray membership is
preserved, and the direction parameter a is invariant under positive dilations.

## Why continuity at the origin is valid

The direction parameter a itself is not asserted continuous at zero. Off zero
all formulas follow from continuous radius, the proved direction parameter and
the joint one-dimensional collar theorem. Near zero the original gauge is<1,
so forward agrees exactly with the already continuous raw family. For the
inverse, the raw inverse sends a neighborhood of zero into the original
rectangle; the proved two-sided inverse identities then identify compact and
raw inverses on that neighborhood. No missing limit hypothesis is introduced.

## Dependencies and real consumer

This uses the frozen raw cone proof c4e2d93a, its actual ray-radius producer
7c3b4dbe, and the other Codex worker's actual one-dimensional compact collar
1ba21659. Its affine pieces, inverse and moving-seam continuity are reused,
not re-proved here.

The actual end-lower-normal-collar worker can now replace only its unrestricted
lower radial family by this compact family. `compactForward_eq_raw_on_rectangle`
retains the already proved original cap map on the entire attaching face, so
its original CutData/cap-range/zero-end and quotient-gluing proofs need not be
repeated. Lower-depth cutoffs, original negative coordinates, physical ceiling,
native-chart transfer and finite ambient patching remain that consumer's work.
This does not prove a full end crossing, cancellation, DET or Poincaré theorem.

## Reproduction and verification

`python3 compile.py CompactConeFormula CompactConeAlgebra CompactConeInnerAgreement CompactConeContinuity CompactConeHomeomorph CompactConeSupport Audit`

Every accepted source has a matching actual official Lean4.35.0 build receipt,
exit0, zero warnings. All 97 owned declarations, including generated/private
ones, pass the transitive standard-three axiom allowlist; the audit rejects
unsafe, partial, implementedBy and owned/custom mathematical axioms. Full exact
output is in all-owned-axioms.txt and source hashes/receipts in verification.json.
No unchanged dependency library was rebuilt. Earlier failed build receipts,
including the fixed elaboration timeout, are preserved. Independent semantic
review is not claimed by this author receipt.
