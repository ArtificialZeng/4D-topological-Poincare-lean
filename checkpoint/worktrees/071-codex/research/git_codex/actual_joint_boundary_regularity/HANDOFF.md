# Actual joint patch: boundary-restriction regularity on each own end kernel

Owner Codex proof engineer, branch `agent/codex`, exclusive directory
`research/git_codex/actual_joint_boundary_regularity/`.
Proof and verification commit: `fa28cc1032e433195b7fc80fb773c85b7711ce61`.

## Actual result

The two terminal names are in namespace `Poincare4D.ActualJointBoundaryRegularity`:

- `jointFunction_bottom_noncritical_on_own_kernel`: actual `p : BottomAt c`,
  `x : P`, `bottom U x ∈ kernel A (.inr (.inl p))`, `s ∈ Icc 0 1`, and the
  original common moving band imply noncriticality of the BOTTOM RESTRICTION
  `fun x : P => jointFunction A (bottom U x,s)` in the original E4 model.
- `jointFunction_top_noncritical_on_own_kernel`: the same for actual
  `p : TopAt c`, `x : U`, own top kernel and TOP RESTRICTION on actual U.

The band in both statements is literally

```lean
|jointFunction A (end U x,s) - c + (A.b/4)*(1-2*s)| ≤ 2*(A.b/200)
```

These are stronger than ambient noncriticality: neither proof uses the fact
that a transverse normal derivative is nonzero. They prove the tangent
four-dimensional boundary derivative is nonzero, as needed by a later
boundary-preserving flow.

## Construction, not assumed certificates

- `bottom_kernel_end_coordinates` / `top_kernel_end_coordinates` extract the
  ORIGINAL y directly from actual `parameterKernel` and original `closedHandle`.
  They prove `morseNorm 4 y ≤ R1` and the actual endpoint equation `D.chi y=x`.
  No coordinate representation or smaller-radius property is an input.
- R1<R2 plus constructed q and `A.sameB`/`A.sameT` give the true original smooth
  radii, preserving the original chart and its inverse.
- The actual original kernel is in the original open box core by existing
  `bottomKernel_subset_core` / `topKernel_subset_core` and `A.boundB`/`A.boundT`.
- Root's uniform selected-correction germ, and Codex `4c5e40b6`'s original
  `bottom_corrected_eventually_uniform` / top counterpart, are pulled back
  through the genuine continuous original endpoint inclusions. This proves a
  restriction germ equal to the actual end profile plus a spatial constant.
  Other corrections vanishing is a proved dependency, never a new premise.
- The critical-value equation and `A.ratiosB`/`A.ratiosT` turn the original band
  into the exact canonical boundary profile strip. The established
  `CappedEndRounding.bottom_native_boundary_regular` / top counterpart consume
  q's actual positivity, big, transition and thin inequalities.
- `noncritical_of_eventuallyEq_add_const` is a local proved transport helper.
  The source-only Naturality module had no existing object in the selected bank;
  it was NOT replaced with a stub or new axiom. The short real proof derives
  local differentiability from a genuine nonzero profile derivative and uses
  `mfderiv_add`. The main terminals DO NOT take regularity as an extra input.

## Verification and remaining boundary

Official Lean4.35 actual new-source compiles: `BoundaryKernelCoordinates-001`
and `JointBoundaryRegularity-006` exit0, zero warnings, standard-three axiom
queries. `Audit-001` checks all five owned declarations, transitive axioms,
unsafe/partial/implementedBy, and absence of any owned axiom. Exact main types
are printed there. Initial failed author attempts are retained and excluded
from successful verification.

Only own-end kernels are in this result. Boundary off-support capture/global
restriction regularity, vector fields/flows, whole-upper comparison, handle
cancellation, proper product, DET and Poincare are not proved here. No old
mathematical source, architecture or project percentages were changed.
