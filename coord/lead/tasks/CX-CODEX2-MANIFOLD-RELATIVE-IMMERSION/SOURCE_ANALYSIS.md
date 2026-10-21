# Next faithful Whitney immersion producer — bounded source-to-Lean analysis

Scope: engineering specification, not a new proof or completion claim. No Lean/Git/model run; no mathematical source edit. Current Codex4 `smooth_signed_whitney_boundaries` is active and was read only at its frozen Target. Parent supplies commits C3 signed fillings `a3d709a5f`, C4 smooth disjoint arcs `bc2efac516`; no Git history was reread. Original Poincare goal and architecture are unchanged.

Path aliases: **C3**=`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/`; **C4**=`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/`; **I**=`/Users/zeng/Lean4D-worktrees/integration/research/`; **R**=`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/`.

## Verdict / next actual work

**Do not start another graph-disk or framing-extension wrapper. The first missing geometric producer is a WHOLE immersed Whitney boundary collar on a two-corner source, glued from the actual smooth sheet arcs and the existing actual corner patches. The first missing analytic primitive is target-manifold-valued relative smoothing/immersion on a compact disk covered by several charts.** They are independent enough for two authors; their consumer is one same-component generically immersed filling with literal boundary and actual Whitney section. Existing Euclidean relative general position can be reused inside each chart; a single chart containing the whole null-disk cannot be assumed.

## Current exact contracts and what they genuinely supply

| Existing source / qualified name | Supplies | Still absent for this producer |
|---|---|---|
| C3 `signed_whitney_fillings/source/SignedWhitneyFillingsTarget.lean:20`, `Poincare4D.SignedWhitneyFillings.SignedFamilyGeometry`; `SimultaneousSignedWhitneyFillings` | Actual matching, original clean arcs, continuous disks `D : C(ClosedDisk,V)` with exact `circleMap A` boundary; simultaneous boundary disjointness. | Smooth or immersed disk interior, whole smooth collar, actual framing. The signs are still an input function, not already compared to oriented geometric signs. |
| C4 `smooth_disjoint_sphere_arcs/source/SmoothSheetsTarget.lean:22`, `Poincare4D.SmoothDisjointSphereArcs.SmoothCleanArcPair` | Both original arcs have C-infinity real-line extensions, actual injective derivatives on `[0,1]`, agreement on the whole interval, cleanliness and boundary disjointness. | It does NOT say the closed boundary map is a smooth immersed round circle. |
| C4 active `smooth_signed_whitney_boundaries/source/SmoothSignedBoundaryTarget.lean`, `LiftedSmoothPair`, `CornerVelocitiesAt`, `SphereMeetTransverseAt`, `transverseSmoothSignedBoundaryTarget` | The target retains source lifts of the SAME smooth extensions, asks for same-arc continuous fillings, and derives intended independent actual endpoint velocities from tangent-range complementarity in dimension four. | At read time this scope contained the Target only: not a completed new producer. Neither field supplies a 2D collar or actual Whitney section. Do not duplicate this author. |
| C3 `actual_prescribed_corner_immersion/ActualTwoTubeCornerImmersion.lean:31`, `Poincare4D.PrescribedCornerImmersion.exists_actual_two_tube_immersed_prescribed_corner_patch` | For the actual two normal tubes, actual transverse meeting and prescribed regular curves, returns SAME chart/radius/patch with injective manifold derivative on its whole open square. | Local at one corner, not a collar around the entire boundary and not a disk. Requires the actual two tubes, not merely abstract labels. |
| C3 `actual_prescribed_corner_normal_frame/ActualPatchNormalFrame.lean:26,414`, `ContinuousNormalFrameOn`, `actualPrescribedCornerNormalFrame` | Actual continuously varying ambient tangent lifts whose normal-quotient classes form a basis on the SAME corner patch. | Docstring explicitly excludes prescribed Whitney boundary framing. An arbitrary quotient basis is not the Whitney section. |
| I `core_reembedding/ContinuousWhitneyFilling.lean:21,47,83`, namespace `Poincare4D.CoreReembedding.ContinuousWhitneyFilling` | Actual relative smoothing, immersion and finite transverse external intersections of `δ : ℂ→Ambient`, `Ambient=ℂ×ℂ`; compact support and protected germs preserved. | Needs a Euclidean-chart filling ALREADY smooth and immersed on the protected collar. Arbitrary original component-valued D supplies neither. |
| I `core_reembedding/SimultaneousWhitneyPosition.lean:111`, `Poincare4D.CoreReembedding.SimultaneousWhitneyPosition.exists_relative_simultaneous_filling` | Same Euclidean situation, finite transverse self-pairs and finite transverse external intersections; may be singular globally. | Not arbitrary manifold relative general position. No embedded or disjoint disk conclusion. |

C3 `det_lane_plan/PLAN.md` T/G accurately lists this collar/multi-chart gap; I `audit_whitney_20261020/sections/DISKS_DET.md` already distinguishes these real Euclidean producers from general DET. Its older clean-arc/SC-input status is superseded by current actual-label and smooth-network packets.

## Corner specification: an actual obstruction to the wrong target

Do **not** demand `ContMDiff` and rank two up to the boundary for a map from the ordinary smooth round disk whose restriction is the exact old `circleMap A`. That map switches sheets at two corners; with old `circleTime(z)=(re z+1)/2`, the time derivative along the round circle vanishes at the endpoints. A smooth immersive disk restricts to a regular boundary curve, so this is not the right smooth source.

Use the existing reference half-disk `DifferentialGeometry.Topology.whitneyHalf = {y : Fin 2→ℝ | y 0^2+y 1^2≤1 ∧ 0≤y 1}` (reference `MiddleWhitney.lean:1325`), or a faithful two-corner lens. Parametrize its two edges by

```lean
-- Source coordinates in R²; these are specification formulas, not new declarations.
diam (t : ℝ) := ![2*t-1, 0]
upper (t : ℝ) := ![-Real.cos (Real.pi*t), Real.sin (Real.pi*t)]
```

Both are regular at both corners, with independent source tangents. Prescribe `H (diam t)=A.leftExtension t` and `H (upper t)=A.rightExtension t` for `t∈[0,1]`. Reusing the horizontal time on the curved edge would instead kill its endpoint velocity and invalidate the desired corner immersion. A topological source homeomorphism transports the old disk/nullhomotopy to this boundary parametrization; this comparison is an actual lemma to prove, not an unexplained replacement of the boundary map.

The whole-collar producer should output an open N containing `frontier whitneyHalf`, `H : R²→X`, `ContMDiffOn I2 J ∞ H N`, rank-two derivative on N, the two edge equations above, exact agreed corner germs from the two-tube supplier, and the actual sheet incidence/transverse inward-direction equations. It must produce these from the actual tubes/smooth arcs and tangent complementarity; an input `HasSuccessfulWhitneyCollar` would merely rename the missing result.

## Concrete raw analytic target (recommended implementation primitive)

This is an **uncompiled exact-form specification using existing vocabulary**, to freeze/elaborate in its own task. Let `R2=ℝ×ℝ`, `I2=𝓘(ℝ,R2)`, `J=𝓡∂4`. The scope is the original four-dimensional component, not global Boundaryless W:

```lean
∀ (X : Type) [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
  (δ : R2→X), Continuous δ →
∀ (S N U : Set R2), IsCompact S → IsCompact N → IsOpen U →
  N⊆U → U⊆S →
  (∀ z, z∉N → ContMDiffAt I2 (𝓡∂ 4) ∞ δ z) →
  (∀ z∈S, z∉U → Injective (mfderiv I2 (𝓡∂ 4) δ z)) →
  (∀ z∈S, (𝓡∂ 4).IsInteriorPoint (δ z)) →
∃ d : R2→X, ContMDiff I2 (𝓡∂ 4) ∞ d ∧
  (∀ z∈S, Injective (mfderiv I2 (𝓡∂ 4) d z)) ∧
  ∃ C : Set R2, IsCompact C ∧ C⊆U ∧
    (∀ z, z∉C → d =ᶠ[𝓝 z] δ) ∧
    ∃ H : C(unitInterval×R2,X),
      (∀ z, H (0,z)=δ z ∧ H (1,z)=d z) ∧
      ∀ t z, z∉U → H (t,z)=δ z
```

Why it is useful: after the corner/edge collar and continuous source-transfer are constructed, choose S the compact half-disk plus a small collar, U strictly inside it and N covering the unsmoothed core. It supplies an actual immersed replacement homotopic rel the old collar. It does not assume a desired immersion or frame. The interior-image premise is honest: prove it from actual original normal tubes/placement or push the initial disk into the proved interior relative to its collar. Current smooth-signed target alone does **not** state whole-sheet interior membership. Never infer it from ambient SC or declare all W Boundaryless.

Implementation splits: (1) a chart-supported M-valued relative smooth replacement, (2) finite compact chart-cover induction, (3) rank-two affine perturbations per chart preserving earlier compact regular loci by C1-smallness. Use actual `δ ⁻¹' chart.source` and nested compact supports, no assumed single chart for δ(S). Existing `RelativeWhitneyImmersion.exists_small_preserving_compact` supplies the local preservation estimate; chart inverse/domain and seam equalities must be proved. This is several substantive lemmas, not a new DET proof or an entirely missing theory.

## Available Mathlib primitives and remaining infrastructure

Bounded name search in R `formal/.lake/packages/mathlib/Mathlib/{Geometry/Manifold,Analysis/Calculus}` found:

- `Geometry/Manifold/SmoothApprox.lean:79`, `Continuous.exists_contMDiff_approx_and_eqOn`: smooth **manifold source → normed vector-space target F**. Its codomain is not arbitrary X; direct use on the original filling is a type mismatch. Use it on chart coordinates with proved support/range control.
- `ImmersionDiff.lean:65`, `IsDiffImmersionAt`, and `IsDiffImmersionAt.of_injective_of_finiteDimensional`, `.comp`: split/injective differential vocabulary and transport. The file explicitly cautions that equivalence with chart immersion needs care at boundaries. Work in proved actual interior charts and prove the local normal-form bridge where needed; do not label derivative injectivity alone as generic normal-crossing data.
- `WhitneyEmbedding.lean:110`, `SmoothBumpCovering.exists_immersion_euclidean`: immersion into some Euclidean space, not fixed X and not relative disk approximation. Not a shortcut.
- No ready arbitrary-manifold relative disk-immersion/jet-transversality producer was found in this bounded search. The project has genuine Euclidean affine relative-position proofs above; transferring them chartwise is the concrete reuse path.

No generic `ImmersedDisk`/`FramedImmersedWhitneyDisk` definition was found in the searched current DET scopes (this is a bounded search result, not a global nonexistence claim). The reference `MiddleWhitney.lean:6443` has `WhitneyDisc`, but its `inj : InjOn ψ W` demands an embedded whole neighborhood and exact Morse-level sheet equations. It is **too strong** as the first immersed output and uses the high-dimensional consumer elsewhere; do not instantiate n=5 through its h6 route. Prefer raw map/derivative/finite-normal-crossing data first and retain source/ambient realization.

## Framing: actual geometry, not an input certificate

`ActualWhitneyCircle.BoundaryFrameExtends γ` (`WhitneyCircleTarget.lean:32`) is a legitimate topological extension predicate. Its iff-nullhomotopy theorem does not assert that the **actual** Whitney section has zero obstruction, or even define its comparison to a chosen normal trivialization. The existing local quotient frames are real but do not supply this comparison. The inspected definitions are candid; the error would be treating them as a finished framing producer.

After immersion, define the normal quotient at each source point `T_(H z)X / range(dH_z)` and its actual Whitney boundary section: along one edge tangent to its sheet but normal modulo disk tangent, along the other normal to its sheet, with corner compatibility from the actual sheet geometry. Compare it to a produced global disk-normal trivialization and obtain the concrete `γ : C(Circle,Circle)`; then compute/correct the obstruction. Geometric opposite signs/orientations must be connected to this section, not replaced by the arbitrary integer sign function in current algebraic packets.

A framed result cannot promise equality on an arbitrary preassigned **whole collar germ** while also automatically extending any prescribed boundary frame. Boundary twists preserve the boundary circle but change inward derivatives and create interior intersections; allow that change in the framing-correction target. Continuous nullhomotopy or disk contractibility alone never proves the actual Whitney section extends. The existing identity-frame nonextension theorem already detects this mistake.

## Source basis and dependency/circularity checks

Local I `sources/freedman1982.txt:1062–1065,1108–1131` (printed pp.381–383) assumes smooth generic immersions and starts with an immersed Whitney disk; its weak Casson move permits self-intersections and a nonextending Whitney section. Thus this passage supports the **singular weak** consumer, not an automatic framed/embedded-disk input.

[Powell–Ray–Teichner 2025, §3 and §6](https://link.springer.com/article/10.1007/s00029-025-01069-y) explicitly distinguishes generic immersed disks, the Whitney section's extension obstruction and local twisting. Its Remark 6.1 warns that the full **topological** generic-immersion theorem relies on smooth-input DET-related results. Therefore use the already smooth original working-level route for this analytic task; importing the entire topological theorem here could create a dependency cycle.

[Powell–Ray, *The Disc Embedding Theorem*, Chapter 15](https://academic.oup.com/book/43693/chapter-abstract/367035259), DOI `10.1093/oso/9780198841319.003.0015`, is the precise next geometric source for boundary twisting and immersed Whitney moves. The publisher synopsis confirms those operations; no uninspected detailed proof is claimed. The full ETH PDF could not be opened through the browser tool, so no page-specific proof claim is invented.

Immersed output permits self-intersections and intersections with sheets; genericity requires isolated transverse double points with actual derivative/chart tests. A **framed** immersed disk additionally extends the actual Whitney section. A disjoint locally flat embedded disk, geometric duals and π1-negligible complement are later DET outputs, not consequences of this lemma. Original working dimension is four (middle level in five-dimensional W); no fundamental-group goodness input is needed for smooth relative immersion alone. DET goodness, algebraic/geometric duals, W11 and final product remain separate.

## Snapshot source pins (read-only evidence; active scopes may subsequently advance)
- `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/signed_whitney_fillings/source/SignedWhitneyFillingsTarget.lean` — `d8b6e7d4a97e4dfb1a4afe076ae9dcb9372cdd64ed10af5f06ec609164cff302`.
- `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/smooth_disjoint_sphere_arcs/source/SmoothSheetsTarget.lean` — `f1b9f46cfca56b82a2363156fabc2c85643e86152f4ad42abed0a25a1d0bb2d5`.
- `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/smooth_signed_whitney_boundaries/source/SmoothSignedBoundaryTarget.lean` — `764190216b631cbff233b9a7fccdb860c391dcccd193e857020e1387c433a95f`.
- `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/actual_prescribed_corner_immersion/ActualTwoTubeCornerImmersion.lean` — `587b35e400c1e36119c5548e5602a83ee981be28680327608177f03e421a9d4b`.
- `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/actual_prescribed_corner_normal_frame/ActualPatchNormalFrame.lean` — `7ca974670e2bb7320c4e6006030bce5f9c5373729dc5bfcf54232ab2372997b6`.
- `/Users/zeng/Lean4D-worktrees/integration/research/core_reembedding/ContinuousWhitneyFilling.lean` — `fc1ab3df99bb2b56ca9a7ae6f5c02940c44c10f7edb52c357538df0975e04f56`.
- `/Users/zeng/Lean4D-worktrees/integration/research/core_reembedding/SimultaneousWhitneyPosition.lean` — `f628e799c7827f1a04369b8a2b08a3a2a99f9aec4e1e49ca83b3cbbe1c802ea9`.
- `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib/Mathlib/Geometry/Manifold/SmoothApprox.lean` — `ac40327b951531d5689774a600c4c5f69be2e0af8a389d48d141f807c7b8ab5e`.

Outcome: freeze the two-corner collar contract and implement chart-supported manifold-relative smoothing/immersion; then actual Whitney-section/boundary-twist correction. This is the next faithful core producer, not a general embedded disk theorem and not a closed final dependency.
