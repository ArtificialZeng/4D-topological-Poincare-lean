# CX-RESUME-C3-CREASE-RANK — actual arbitrary-scalar differential rank

Task authority: integration `fb4516f82`, exact shared TASK.md. Author: Codex-3,
branch `agent/codex-3`. Scope is only `actual_c3_smooth_crease_rank/`.
Target frozen and compiled before Core at `acff6552f`.

## What is proved

Namespace `Poincare4D.ActualC3SmoothCreaseRank`; import `CreaseRankMain`.
For arbitrary `B : ℝ × ℝ → ℝ`, the literal map is

```
u = Circle.exp (3*pi/2 + q - B(a,q))
F_B(a,q) = (a • u, (a + (2-8*a)*B(a,q)) • u).
```

`creaseMap_differentiableAt` proves differentiability from only `DifferentiableAt ℝ B y`.
`creaseMap_derivative_injective` proves injectivity of the derivative from that hypothesis,
`y.1 ≠ 0`, and `2-8*y.1 ≠ 0`. No positivity, derivative bound, injectivity, immersion,
chart containment or success-shaped geometric premise is imposed on B.
`creaseMap_contDiff` additionally transports `ContDiff ℝ ∞ B`.

`actualAffine x = ((1-x.1)/8,x.2-1/8)` is the SAME original time/radius coordinate change.
`actualAffine_derivative` computes its derivative as `v ↦ (-v.1/8,v.2)`;
`actualAffine_derivative_injective` proves its injectivity for EVERY x.
`actualCrease_differentiable_injective ht0 ht1 hB` proves differentiability and injective
fderiv of `creaseMap B ∘ actualAffine`, assuming only `1/16<x.1<3/16` and B differentiable
at `actualAffine x`. There is no r restriction in this rank result.

`creaseRankTarget_holds` discharges the exact frozen conjunction.
`creaseRank_raw` repeats the literal universal contract and consumes the producer.
`primitive_nonempty_witness` and `center_rank_witness` instantiate the primitive premises
and actual rank conclusion at `x=(1/8,1/8)`, B identically zero.

## Calculation and provenance

For a tangent `(A,Q)`, put eta = DB(A,Q). Removing the nonzero unit phase, the derivative
coordinates are

```
A + i*a*(Q-eta)
(1-8*B)*A + (2-8*a)*eta + i*(a+(2-8*a)*B)*(Q-eta).
```

The first real part gives A=0; the first imaginary part gives Q=eta;
the second real part then gives eta=0. This is proved in Lean by real/imaginary projection,
not by a numerical determinant test.

The direct reusable analytic supplier is the already compiled
`Poincare4D.ActualThirdCoreTrack.phase_derivative_general` in `ThirdCoreNativeCoordinates`.
The expression is the exact smooth replacement formula singled out from Claude's original
negative C3 producer `93279dcb0` and root native readout `156b155e9`, in the finite-stage
Freedman pp.385/388 context. This package proves the explicit analytic lemma, not a new
claim that those pages alone supply the remaining relative geometry.

## Validation

Final successful source-bound receipts:

- `build/CreaseRankTarget-001.json`
- `build/CreaseRankCore-008.json`
- `build/CreaseRankMain-001.json`
- `build/AuditCreaseRank-002.json`

All final modules: official Lean 4.35, exit 0, zero warnings. Earlier compiler attempts
are retained as history. The exact final source bytes match the successful receipts.
All 24 owned declarations (including 5 generated, 0 private) pass the standard-three-axiom
and safety gate. No owned axiom, unsafe, partial or implementedBy declaration.
The producer closure contains 28,294 constants and no unsafe constants; 5 existing core
implementedBy annotations are counted explicitly. `#print axioms` on the producer, raw
consumer and center witness yields only propext, Classical.choice, Quot.sound.
No independent semantic acceptance of this author's proof is claimed.

## Consumer and honest remaining scope

Root may immediately import the objects and use the results with Claude's scalar
`smoothCrease`. This author did not import mutable/uncompiled Claude source or independently
prove the exact `creaseMap` identity to Claude's chosen scalar definition. Root owns that
literal identification and native-chart assembly.

Native containment and off-spine membership are separate geometric obligations. Root reports
these have now compiled in its own rounding scope; they are not assumptions smuggled into
this proof and are not independently audited here. Pointwise agreement with the original
`truncC3Map` outside the radial strip must be supplied by the scalar/native producer.

Relative time seams, compatible source atlas on the whole original glued disk, global C3
immersion, prescribed framing, Whitney disks, Casson/DET and actual handle cancellation are
NOT proved by this package. A smooth cutoff of the amplitude of `max` retains a crease where
the cutoff is not 1. Variable smoothing width approaching a seam requires its own smooth
compatibility proof. The original theorem is still not fully formalized.
