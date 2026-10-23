# Stationary boundary chart on actual smooth source domains

Task `CX-ACTUAL-SOURCE-LOCAL-STATIONARY-DIFFEOMORPH`.
Initial contract `940d31c22`; corrected actual-domain contract `2776fd51b`.
Author Codex `/root/local_stationary_chart`, exclusive assigned scope only.

## Proved interface

`Poincare4D.ActualSourceLocalStationaryDiffeomorph.actual_source_local_stationary_boundary_chart`
is the literal expanded form of `sourceDomainStationaryDiffeomorphTarget_holds`.
The inputs are the actual representatives δ and S, open sets Uδ and US,
ContDiffOn ℝ ∞ on those sets, containment of the entire upper-circle closed arc
in Uδ and entire real closed arc in US, injectivity of the actual stationary
arc, and independence of the actual three boundary columns at every closed t.
There is no global smoothness premise and no supplied local diffeomorphism.

The output is one genuine smooth PartialDiffeomorph on FourSpace whose global
representative is exactly the original `stationaryBoundaryMap δ S`. It contains
a single positive-width closed coordinate box above every t in [-1,1]. Both
original zero and sheet formulas remain exact: the original algebraic formula
is preserved everywhere, with its existing shared-axis condition for the sheet.
No affine replacement, smooth extension or changed representative is used.

## Local differential proof

`SourceLocalStationaryDifferential.lean` proves from genuine ContDiffAt data:

- local polynomial smoothness of the determinant-defined volume complement;
- local smoothness of the actual fourthDirection, using ContDiffAt.fderiv_right;
- local smoothness of movingBoundaryMap, including an arbitrary-point lemma
  requiring smoothness at precisely its four actual coordinate reads;
- the unchanged movingBoundaryDerivative at the actual central axis;
- local smoothness and the actual composed derivative of stationaryBoundaryMap.

The final chart construction uses a single actual open set, not a conversion
from pointwise C∞ to neighborhood C∞. Set B = radial preimage Uδ. The moving
coordinate neighborhood is the intersection of the four inverse images:
first coordinate in B, sheetRead in US, baseRealRead in B, baseRealRead in US.
Its inverse image under swapBoundary is open and contains the full compact axis.
At every point of that open set the local differential lemma gives C∞, hence
ContDiffOn C∞ there. The original clean columns make the actual derivative
invertible; the existing inverse function and compact-injective local-chart
gluing results then provide the genuine PartialDiffeomorph. Compactness supplies
the one positive uniform width. The existing algebraic zero/sheet lemmas apply
to the exact representative.

## Specification correction and preserved history

The initial pointwise target is retained in SourceLocalStationaryTarget.lean
with its successful specification compilation and INITIAL_TARGET_FREEZE.json.
It is a withdrawn/unsupported specification: no theorem proves it and no formal
counterexample or impossibility result is claimed.

The reason for revising the contract is the precise Mathlib distinction:
Analysis/Calculus/ContDiff/Defs.lean:1013 requires `m = ∞ → n = ω` to extract
a ContDiffOn neighborhood; Geometry/Manifold/ContMDiff/Defs.lean:831 explains
that for C∞ at a point, the neighborhood can depend on each finite order.
Root explicitly revised the contract in 2776fd51b to actual open domains.
The corrected Target compiled and was frozen before construction Core was
written. Supporting local differential lemmas had already been started, and
that timing is explicitly recorded in TARGET_FREEZE.json.

Differential-001 failed because of an unnecessarily polymorphic local finite
product helper and unresolved definitional equalities for the private supplier
coordinate reads. Differential-002 fixes the helper universe and closes the
read equalities by definitional reduction. The failed source/log/receipt are
retained. No successful statement was weakened by that repair.

## Real original consumer and remaining assembly

The root supplies Uδ and US from the actual domains of Φ.symm composed with the
original disk map and original stationary source chart. Root also supplies the
actual stationary arc injection and clean three-column theorem. This is the
Euclidean adapted chart constructor to be composed with the original ambient
chart, followed by source-local native cleaning from a0429d551.

Those actual-domain and clean-column premises are still explicit in this helper;
this result does not add them as new hypotheses to the original Poincaré theorem
or claim to have supplied them. Native ambient composition, source restriction,
and the later moving/stationary corner compatibility remain the consuming
assembly's obligations. The output here uses the self model on FourSpace, exactly
as the original StationaryBoundaryChart theorem did.

The original topological Poincaré formalization remains incomplete and
unsubmitted. No embedded Whitney/DET/infinite Casson/actual cancellation/same-W
product completion follows from this helper.

## Verification

Use environment/build.py with the corrected Target, differential module, Core,
Raw and Audit. The inherited official Lean 4.35.0 wrapper retains its 240-second,
5-GiB watchdog, source-bound receipts and existing dependency objects. No bank
is rebuilt. The all-owned gate includes the withdrawn specification definition,
all generated/private declarations, exact corrected Target/Main/raw equality,
transitive standard-three axioms and safety checks. See VERIFICATION.json for
the final result. Independent semantic acceptance is separate.

Final result: ALL17, including 2 generated declarations and 0 private; standard
three axioms/safety PASS, corrected Target/Main/raw equality PASS, zero final
warnings. The count includes the retained withdrawn specification definition;
it is not an additional proved chart theorem. Author verification is complete.
