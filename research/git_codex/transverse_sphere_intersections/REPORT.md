# CX-TRANSVERSE-SPHERE-INTERSECTIONS — author proof report

Status: AUTHOR_KERNEL_AND_ALL_OWNED_PASS. Independent mathematical semantic
acceptance is a separate milestone, not asserted by this author report.

## Actual result

Namespace `Poincare4D.TransverseSphereIntersections`.

`finite_transverse_parameter_meetings` proves, for actual original
`CellBoundary 3` sources with their canonical E2 smooth atlas and a target
`X` with the actual four-dimensional halfspace C∞ atlas:

```lean
(e f : CellBoundary 3 → X)
(he : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ e)
(hf : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ f)
(heClosed : IsClosedEmbedding e)
(Ce : ContinuousNormalFrame e) (Cf : ContinuousNormalFrame f)
(ht : ∀u v (h : e u = f v), MeetTransverseAt e f u v h)
⊢ {q : CellBoundary 3 × CellBoundary 3 | e q.1 = f q.2}.Finite
```

The geometric transversality definition uses the true derivative ranges in
the actual common tangent fiber:

```lean
IsCompl (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) e u).range
  (((equalTangentFiber (𝓡∂ 4) h.symm).toContinuousLinearMap).comp
    (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) f v)).range
```

The second tangent fiber is transported only using the actual point equality.
`finite_transverse_sphere_intersection` additionally proves that the literal
point set `range e ∩ range f` is finite.

`finite_transverse_interior_sphere_meetings` gives the initially requested
contract with BOTH closed embeddings and all meetings explicitly interior.
The actual forward-target-coordinate proof is stronger: it does not require
the interior assumption, and one closed embedding suffices for compactness.
The unused original premises are named explicitly `_hfClosed`, `_hInterior`;
they are not disguised as used geometry. No Boundaryless X instance is used.

## Genuine proof, not an isolatedness assumption

1. `chartTangentEquiv` is built from the actual derivative of each actual
   preferred chart. Its comparison to the canonical tangent model is proved
   at the SAME point. Cross-point tangent transport is equality-certified.
2. `represented_derivative_eq_written` proves the exact coordinate derivative
   formula. `transverse_written_derivatives` genuinely transfers immersion
   injectivity and actual range complementarity to the true two ordinary
   coordinate derivatives.
3. **External DeepSeek DS089** supplies the actual finite-dimensional linear
   difference equivalence `(x,y) ↦ A x - B y`, deriving injectivity and
   surjectivity from the actual source injectivities and complementary ranges.
   Frozen dependency commit `7fb2b826ff79831b53944af93b6492a691d6ab56`.
4. `meetingDifference_derivative_invertible` uses the actual chain rule and
   that actual DS089 equivalence. `locally_injective_of_actual_derivative`
   uses Mathlib's genuine C∞ inverse function theorem. It gives a true source
   neighborhood of injectivity, not an assumed local inverse.
5. `local_unique_meeting_of_written_difference` pulls the IFT neighborhood
   back through the two true source charts. At a meeting the target chart
   centers agree by the literal equality. Every nearby parameter meeting
   therefore maps to the same zero, and source-chart injectivity forces the
   original parameters to equal the original meeting.
6. `compact_parameter_meetings` proves actual compactness without assuming
   ambient Hausdorffness: the first closed embedding and compact second source
   give a closed compact inverse-image domain and a continuous genuine graph
   parameterization of all meetings. `finite_compact_of_local_unique` then
   gives actual finiteness of this compact discrete set.

The terminal has no finite-set, isolatedness, paired-rank, desired equivalence,
local inverse, local uniqueness or Boundaryless target input.

## Direct real existing consumer

`ActualBandSphereMeetings.actual_band_belt_attaching_meetings_finite`
(namespace remains `Poincare4D.TransverseSphereIntersections`) consumes the
SAME produced `SmoothTransportFamily B`, original index-two belt chart D₂,
original index-three attaching chart D₃, their actual energy levels in a
common genuinely regular band, and the SAME literal target `FullLevel U g t`.
It proves finite meetings of exactly:

```lean
bandBeltSphere D₂ h₂ B t ht
bandAttachingSphere D₃ h₃ B t ht
```

True smoothness, closed embedding, both derivative injectivities and both
normal frames are constructed internally by the already verified actual
tube/flow results. The only remaining geometric premise is their explicitly
stated actual `MeetTransverseAt` at every literal meeting. No substitute
sphere or independently chosen target frame is introduced.

## Verification and ownership

Nine Codex mathematical modules plus Audit actually compiled with official
Lean 4.35.0, exit 0 and zero warnings. All **34 newly owned declarations**,
including private/generated declarations, pass standard-three-axiom and
unsafe/partial/implementedBy/owned-axiom checks. The imported **13 external
DeepSeek DS089 declarations** separately pass the same gate and are NOT
counted as Codex-owned mathematics. Full final matching-source receipts and
source hashes are in `verification.json`.

An abandoned uncompiled Codex sketch of the delegated DS089 block was
preserved locally as `PairedDerivative.uncompiled-delegated-draft.txt`; it is
not imported, not a Lean production source, not staged as a result, and not
counted. The production source imports the real DS089 frozen module.

## Exact remaining boundary

- A global transverse-position producer for the actual native common middle
  level is not proved here. Actual suitable band/chart inputs are explicit.
- No ordered 2/3 middle-layer construction or fundamental-group conclusion.
- No orientation/intersection signs, algebraic intersection cancellation,
  Whitney circles/disks/moves, geometric dual spheres or boundary framing
  extension is proved here.
- No Casson/DET, 2/3 handle cancellation, proper product or Poincaré claim.

References are the actual frozen sphere/tube/frame modules (a386f6f2,
266ea225), DS089 above, and Mathlib's actual ContMDiff/MFDeriv chart and
ContDiff inverse-function-theorem APIs. This module is a precise prerequisite
for a subsequent intersection/Whitney formalization, not a substitute for it.
