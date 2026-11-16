# B2S funded programme — dependency DAG and bounded worker candidates

Claude leads. No dispatch is made here. Original theorem INCOMPLETE.
Freeze: STATEMENT_FREEZE.sha256. Current statements are in B2SData,
B2SLocalStatements and B2SStatements. All names below have prefix
`Poincare4D.B2S`. The eight producer obligations remain OPEN.

## Input and output boundaries

- `BoundaryData Z` is on the actual native `W U` and actual `RelTriad U`.
  It explicitly supplies a globally smooth reference height, an open fixed
  neighbourhood N of all faces, prescribed lower/upper/side values, and a smooth
  reference field with interior-side tangency and strict descent on that collar.
  **Producing BoundaryData from A3's actual chunk/collars is not proved here.**
  This is an exposed seed prerequisite, not part of a completed B2S1 theorem.
- `Pi1Data Z` includes the two actual pi1 isomorphisms and component-to-face paths.
  **The adapter from B1's frozen facts to this record is not proved here.**
- `MorseState D` includes the actual smooth native function and field, finite
  nondegenerate interior critical locus, normal charts/model-field equations,
  collar equality and joint compact support off N. `Changes` controls BOTH height
  and field outside one compact interior support. No step may silently move N.
- `RelativeMorse23 D` is the B2 Morse output. `Consumer Q` uses the literal
  `PresentationExportR21 Q` and `ChunkMorse C.canonical`, hence actual `OneTriad51`.
  B3's `PresentationBridge D Q` is an explicit, OPEN extra premise.

```mermaid
flowchart TD
  A[A3 smooth collar seed: BoundaryData] --> S1[B2S1 Morse seed and field]
  B[B1 component and pi1 adapter] --> S3[B2S3 remove 0/1]
  S1 --> S2[B2S2 side-relative ordering]
  S2 --> S3
  S4[B2S4 local birth] --> S6[B2S6 1-to-3 trading]
  S5a[B2S5Disk radial generic disk] --> S5b[B2S5Extend ambient extension]
  S5b --> S6
  S7[B2S7 side-relative first cancellation] --> S3
  S7 --> S6
  S3 --> S6
  S6 --> S8[B2S8 reverse and remove high indices]
  S8 --> S2f[B2S2 final ordering]
  S2f --> R[RelativeMorse23]
  R --> BR[OPEN B3 PresentationBridge]
  BR --> C[Literal ChunkMorse consumer]
```

## Per-leaf budget, ancestors, exact handoffs

Paths C, Q, DG have the absolute expansions in INVENTORY.md. Estimates are
remaining engineering scale, not checked proof lengths. No cost has been silently
removed because of the elementary core results below.

| Producer | Size / original new-line estimate | Dependencies | Existing ancestor / actual scope | Exact next-step output |
|---|---|---|---|---|
| B2S1 | L / 800–1600 | supplied BoundaryData; seed adapter OPEN | `DifferentialGeometry.Morse.exists_relative_morse_perturbation_on_isCompact`, DG/Morse/RelativeApproximation.lean:101; native field production in C/native_relative_critical_swap/NativeRelativeGradientStrip.lean:208 | Nonempty MorseState D, including field and joint support |
| B2S2 | L / 500–1000 | MorseState D | `NativeRelativeCriticalSwap.exists_original_native_relative_swap`, C/native_relative_critical_swap/OriginalNativeRelativeSwap.lean:28; boundaryless finite ordering at DG/Morse/Rearrangement/Swap.lean:376 | ordered state, same critical points and indices, Changes |
| B2S3 | L / 700–1400 | B2S7, Pi1Data, ordered state | `NativeRelativeCriticalSwap.BridgeProducer.exists_nativeGoodPair_of_original`, Q/native_bridge_producer/NativeBridgeProducer.lean:53 | no index 0, counts at indices >=2 unchanged, Changes |
| B2S4 | L / 700–1400 | coordinate calculus/cutoff | B2SBirthCore, Derivative, Hessian, Index and Patch here; Mathlib exists_contDiff_tsupport_subset | LocalBirth V: compact support, explicit blend, exactly two nondegenerate points of indices 2/3, unique model orbit and middle tangent complement |
| B2S5Disk | XL / shared 1800–3500 | smooth circle with smooth disk filling, explicit curve obstacle cover | GPLRegular/GPLSupported at C/lead_row4_general_position/source; source-inspected, not on frozen path; B2SDiskCore here | smooth immersion fixing boundary, disk avoids obstacle, all concentric circles injective |
| B2S5Extend | same shared XL budget | RadialDisk, smooth 4-manifold L | Q/actual_finite_chart_isotopy/source/ChartIsotopy.lean:46 only extends supplied chart homeomorphisms on a plumbing; NOT this manifold diffeomorphism theorem | supported smooth ambient isotopy, smooth inverse, standard chart circle sent pointwise to boundary |
| B2S6 | XL / 1400–2800 | B2S4, both B2S5 producers, B2S7, Pi1Data, ordered state | existing boundaryless cancellation DG/Morse/Cancellation/FirstCancellation.lean:12; native level geometry must still be supplied | no 0/1, new count at index3 = old count3 + old count1, other >=2 counts preserved, Changes |
| B2S7 | L / 800–1600 | actual NativePair and OneCrossing | generic first cancellation as above, NOT the affected Q cancellation assembly | deletes precisely p,q, exact surviving indices, joint compact support off N |
| B2S8Reverse | L / shared 400–800 | BoundaryData | selected dual 5/4 cancellation C/native_high_pair_cancel/source/NativeHighPairCancel.lean:65 | same carrier/side, swapped faces, same N, base height 1-base |
| B2S8Eliminate | same shared L budget | complete low pipeline, opposite-face pi1/component facts | same dual machinery | Allowed {2,3}, Changes; final ordering separately B2S2 |

B2S4 is genuinely local in the standard 5-chart whose initial height is x0;
translation by a regular-level value and chart transport belong to B2S6's use of
it. No arbitrary bump is asserted to preserve the critical set.

B2S5 uses the lead's disk/radius route. `DiskInput.boundary_immersion` asks only
injectivity on the tangent line to the circle. The generic perturbation fixes
boundary VALUES, not an annulus of the original arbitrary filling: an arbitrary
smooth filling can have deficient rank on such an annulus. Requiring unchanged
annular derivatives would make the desired immersion claim false for that input.
This is why no unprovided immersion of the original filling is assumed.
`CurveObstacle` is a concrete, stronger-than-dimension-tag hypothesis: on V the
closed obstacle is covered by countably many smooth one-parameter images. It is
intended for smooth curves/graphs, and does not cover every abstract set of
Hausdorff dimension <=1. The generic disk must first avoid this obstacle.
A generic immersed disk has isolated double points; arrange their source points
at unequal radii by a boundary-fixed source perturbation, then extend the circle
isotopy. This is the recorded proof idea, not a proved generic-disk theorem.

## Bounded helper candidates for a weaker prover

The following are the currently identified 40–70-line Mathlib-level candidates.
Their exact compiled Prop statements are in `source/B2SWorkerTargets.lean`.
These are candidate proof budgets, not measured successful proofs. No geometric
producer has been made small merely by wrapping its conclusion in a Prop.

```lean
WFlatCutoff : Prop :=
  ∀ V : Set E5, IsOpen V → (0:E5) ∈ V →
  ∃ (χ : E5 → ℝ) (O K : Set E5), ContDiff ℝ ∞ χ ∧ IsOpen O ∧ (0:E5) ∈ O ∧
    IsCompact K ∧ K ⊆ V ∧ EqOn χ 1 O ∧ EqOn χ 0 Kᶜ
```

B2S1/B2S4 helper; ~50–70 lines. Use
`exists_contDiff_tsupport_subset`, then compose the bump b with
`Real.smoothTransition (4*b-2)`. Take O={b>3/4}. Compact support stays in the
original bump support. This alone supplies NO transition derivative bound.
The failed Annulus attempt already contains much of this argument; extract and
finish as a standalone helper without importing that failed module.

```lean
WBirthNondegenerate : Prop := ∀ r : ℝ, 0 < r →
  IsNondegenerateCriticalPointAt 𝓘(ℝ,E5) (birth (3*r^2)) (axis r) ∧
  IsNondegenerateCriticalPointAt 𝓘(ℝ,E5) (birth (3*r^2)) (axis (-r))
```

B2S4 helper; ~40–60 lines. Use `birth_critical_exact` and `birth_second`, then
`isNondegenerateCriticalPointAt_model_iff`. Evaluate a Hessian-map equality on
`Pi.single i 1`. Coefficients are 6r,-2,-2,2,2, all nonzero (and -6r at the other
point). Do not infer nondegeneracy merely from the already computed index.

```lean
WBirthOrbit : Prop := ∀ r : ℝ, 0 < r → ∃ gamma : ℝ → E5,
  (∀ t, HasDerivAt gamma (birthVector (3*r^2) (gamma t)) t) ∧
  Tendsto gamma atBot (nhds (axis (-r))) ∧ Tendsto gamma atTop (nhds (axis r))
```

B2S4 helper; ~50–70 lines if the required hyperbolic derivative/limit modules
are available. Candidate gamma(t)=axis(r*tanh(3*r*t)). Differentiate coordinate
by coordinate, use tanh'=1-tanh² and its limits. Availability of the additional
hyperbolic object imports has not been tested. Orbit UNIQUENESS is a separate,
more substantial ODE task; this target deliberately does not claim it.

```lean
WFiniteRadialGap : Prop := ∀ (n : ℕ) (p q : Fin n → ℂ),
  (∀ i, ‖p i‖ ≠ ‖q i‖) → ∃ ε : ℝ, 0 < ε ∧
    ∀ (u v : Fin n → ℂ), (∀ i, dist (u i) (p i) < ε) →
      (∀ i, dist (v i) (q i) < ε) → ∀ i, ‖u i‖ ≠ ‖v i‖
```

B2S5 helper; ~40–60 lines. Take a positive uniform fraction of the finitely many
norm gaps; handle n=0 separately. Reverse triangle inequality gives stability.
This only PRESERVES separated radii; it does not create separation or control
new double points during a generic perturbation.

```lean
WChangesTrans (D : BoundaryData Z) : Prop := ∀ S T R : MorseState D,
  Changes S T → Changes T R → Changes S R
```

B2S2/3/6/7/8 helper; ~40–60 lines. Use the union of the two compact supports,
retain inclusion in interior(carrier) minus N, compose exterior function
identities and exterior field identities. These fields are explicit in Changes.

Other already proved small helpers include `allowed_of_reorder`, the zero-critical
sanity results, `birth_critical_exact`, `birth_hessian`, `birth_index_two/three`,
`blend_axis_derivative` and `rings_injective_of_radial_separation`. They need no
redispatch. No additional trusted 40–70-line decomposition of the deep circle
perturbation, ambient extension, handle trade or relative cancellation is known
from this run. Their real geometric costs remain L/XL.

## Exact current proof stop

B2SBirthAnnulus has three official failures and no object. Attempt 1 only had a
bump equal to 1 at the origin. Attempt 2 introduced a flat core (with a remaining
continuity elaboration issue). Attempt 3 corrected that issue, proves the core
and exterior derivative cases inside the attempt, and stops at the sufficient
annular slope condition for x in tsupport(b) minus O:

```
1 + φ x*(3*x 0^2-3*r^2-1)
  + (birth (3*r^2) x-x 0)*(fderiv ℝ φ x) (Pi.single 0 1) ≠ 0
```

This condition has NOT been derived from the chosen arbitrary bump. It may be
necessary to choose an anisotropic controlled bump or use other gradient
components in that annulus; the displayed scalar condition is sufficient, not
asserted necessary. B2S4 also still needs nondegeneracy and the unique transverse
orbit package after gluing. No failed module is imported by successful code.
B2SDiskCore only establishes the exact radial-separation implication and the
standard planar-disk sanity case. It does not prove B2S5Disk.
