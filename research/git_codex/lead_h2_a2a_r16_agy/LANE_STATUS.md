# LEAD-R16-AGY-H2-A2A — Lane Status & Proof Plan

Scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_h2_a2a_r16_agy` (module prefix `A2G`).
Base environment: `lead_h2_frame_r16/r2/environment/environment.json` + `lead_h2_frame_r16/r2/objects`.

## 1. Exact Frozen Statement (A2a)

In the H2 R2 frame inventory (`lead_h2_frame_r16/LANE_STATUS.md:33`, `WAVE.md:10`), leaf **A2a** is the frozen structure `BoundaryCollar U` defined in `H2R5TargetR21.lean:81–85` (imported into `H2FStatementsR2.lean` via `H2FCollarsR2 → H2FFrame → H2FExport → H2FStatements → H2FMorseData → H2FData → H2R5LemmasR21 → H2R5TargetR21`):

```lean
structure Poincare4D.H2R5.BoundaryCollar {P : Type} [TopologicalSpace P] (U : Opens P) : Type where
  map : C((P ⊕ U) × Set.Icc (0:ℝ) 2, W U)
  embedding : IsEmbedding map
  base_bottom : ∀ p : P, map (Sum.inl p, ⟨0, by norm_num⟩) = bottom (U : Set P) p
  base_top : ∀ u : U, map (Sum.inr u, ⟨0, by norm_num⟩) = top (U : Set P) u
```

where:
- `W U := ProperCobordism.CappedCylinder (U : Set P) = {z : P × unitInterval | z.2 < 1 ∨ z.1 ∈ U}` (`Section10Geometry.lean:26`, `StandardCappedCylinder.lean:20`),
- `bottom (U : Set P) p = ⟨(p, 0), Or.inl ...⟩`, `top (U : Set P) u = ⟨(u.val, 1), Or.inr u.property⟩` (`StandardCappedCylinder.lean:24–31`),
- `CappedBoundary.cappedChartedSpace U` / `CappedBoundary.isManifold_capped U` equip `W U` with its inherited open-subspace smooth manifold-with-boundary atlas modeled on `nativeModel = 𝓘(ℝ, Euclidean4).prod (𝓡∂ 1)` (`CappedBoundary.lean:20–35`), with `boundary_eq_ends : nativeModel.boundary (W U) = range (bottom U) ∪ range (top U)` (`CappedBoundary.lean:39–54`).

Downstream consumers in `H2FData.lean`, `H2FCollarsR2.lean`, `H2FStatementsR2.lean`, and `H2R5TargetR21.lean`:
- `SlabPair (K : BoundaryCollar U)` (`H2FData.lean:94`), `SlabLayout.collar : BoundaryCollar U` (`H2FData.lean:104`),
- `CarvedSlab (K : BoundaryCollar U) (Z : RelTriad U)` (`H2R5TargetR21.lean:90`), `SlabConventionR21.collar` (`H2R5TargetR21.lean:214`),
- `SlabPushR2` (`H2FCollarsR2.lean:22–29`, using `range S.collar.map` in `fixed`),
- `A2TargetR2` (`H2FStatementsR2.lean:34–47`).

## 2. Inputs and Non-Vacuity (Who Inhabits Them)

1. **Unconditional topological input** (`{P : Type} [TopologicalSpace P] (U : Opens P)`):
   No extra hypotheses are required to inhabit `BoundaryCollar U`.
2. **Smooth manifold and actual realization input** (`[T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ, Euclidean4) ∞ P]`, `U : Opens P`, `R : OriginalRealization U`, and `anchoredOriginalRealization seed`):
   - **Producer 1 (puncture smoothing + Morse realization)**:
     `Poincare4D.OriginalCountableMorseDecomposition.exists_original_countable_morse_decomposition` (`OriginalCountableMorseDecomposition.lean:83`) produces `c`, `hc`, `U : Opens ({p}ᶜ : Set M)`, and `Nonempty (OriginalRealization U)` for any homotopy 4-sphere `h : M ≃ₕ Sphere4` and point `p : M`.
   - **Producer 2 (anchored realization at H1–H6 chain entry)**:
     `Poincare4D.H1.Handle.H1F.exists_anchored_original_countable_morse_decomposition` (`H1FAnchoredRealization.lean:168`) produces `c`, `hc`, `U`, and `R' : OriginalRealization U` satisfying `InitialExhaustionMeetsSides R' ∧ stagesMeetFrontier R'`, matching `anchoredOriginalRealization seed` (which preserves `function`, `bottom_function`, `top_function`, `data` definitionally).
   - **Concrete zero-hypothesis inhabitant**: `M := Sphere4` with `ContinuousMap.HomotopyEquiv.refl` and a basepoint on `Sphere4` inhabits the inputs unconditionally.

## 3. Crucial Geometric Observation (Why Constant-Width Collar Is Not Enough for A2b)

The naive constant-width collar `(p, a) ↦ (p, a/8)` and `(u, a) ↦ (u.val, 1 - a/8)` satisfies the bare `BoundaryCollar U` record (and is smooth with disjoint face images), **but**:
1. Its top image `U × [3/4, 1]` is **not closed** in `W U` when `frontier U ≠ ∅` (as in `OriginalRealization.cap_disk`), because sequences `(u_n, 3/4)` with `u_n → p ∈ frontier U` converge to `(p, 3/4) ∈ W U \ range map`. Thus `frontier (range map)` includes side points at arbitrary collar heights `a ∈ (0, 2]`, obstructing pasting an ambient collar push with the identity off `range map`.
2. It does **not** stay inside `R.data.bottom_neighborhood` and `R.data.top_neighborhood`, so `R.function` need not take its exact boundary normal form `f₀ p + t` / `f₁ u + (1 - t)` across the width-two collar.

Using `R.data.bottom_proper`, `R.data.top_proper`, `R.function_bounded_below`, `R.data.bottom_form`, and `R.data.top_form`, we construct smooth positive widths `δ₀(p) = ψ₀(f₀ p)` and `δ₁(u) = ψ₁(f₁ u)` (with `0 < δ₀, δ₁ ≤ 1/12` and `δ₁ → 0` at infinity in `U`) so that:
- `K_R.map` is a **closed embedding** (`IsClosedEmbedding K_R.map`) of width 2, extending smoothly to width 3,
- `interior (range K_R.map) = K_R.map '' (univ ×ˢ Ico 0 2)` and `frontier (range K_R.map) = K_R.map '' (univ ×ˢ {2})`,
- Both face branches are `ContMDiff nativeModel nativeModel ∞` with injective `mfderiv` everywhere (smooth codimension-0 embeddings compatible with `CappedBoundary.cappedChartedSpace`), with disjoint images separated by `t < 1/2` and `t > 1/2`,
- Inside `range K_R.map`, `R.function` is noncritical and strictly affine along collar lines: `R.function (K_R.map (inl p, a)) = f₀ p + a * δ₀ p` and `R.function (K_R.map (inr u, a)) = f₁ u + a * δ₁ u`.

## 4. Module Architecture & Library Lemmas (Implemented)

All modules use prefix `A2G`, strictly ≤ 300 lines each, probed before official build:

1. **`A2GTransition.lean`** (200 lines):
   1D smooth positive shrinking function `shrinkFn (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) : ℝ → ℝ` via locally finite telescoping sums of `Real.smoothTransition` (`Real.smoothTransition.contDiff`, `.zero_of_nonpos`, `.one_of_one_le`, `.nonneg`, `.le_one`). No `tsum` needed.
2. **`A2GSimpleCollar.lean`** (299 lines):
   Unconditional `cappedBoundaryCollar (U : Opens P) : BoundaryCollar U` (no hypotheses beyond `[TopologicalSpace P]`) and general `variableBoundaryCollar` (`collarBottom`, `collarTop`, `collarFun`, `collarCMap`, `isEmbedding_collarFun`, `collarBottom_top_disjoint`).
3. **`A2GCollarTopology.lean`** (270 lines):
   Exact interior `interior_range_collarFun`, closedness `isClosed_range_collarFun`, closed embedding `isClosedEmbedding_collarFun`, and exact frontier `frontier_range_collarFun` (`{a = w}`) when `[T2Space P]` and `δ₁` vanishes at infinity on `U`.
4. **`A2GCollarSmooth.lean`** (248 lines):
   `contMDiff_collarBottom`, `contMDiff_collarTop` (`ContMDiff nativeModel nativeModel ∞`), and `mfderiv_collarBottom_injective`, `mfderiv_collarTop_injective` with respect to `CappedBoundary.cappedChartedSpace`, using `Mathlib.Geometry.Manifold.Instances.Icc` and `DifferentialGeometry.Topology.Manifold.OpenSubtype`.
5. **`A2GRealizationTubes.lean`** (220 lines):
   Compact sublevels from `R.data.bottom_proper`, `R.data.top_proper`, `R.function_bounded_below`, tube widths via `generalized_tube_lemma`, and smooth positive slopes `realizationBottomWidth R`, `realizationTopWidth R` bounded by `1/12` with `realizationTopWidth_vanish`.
6. **`A2GRealizationCollar.lean`** (211 lines):
   `realizationBoundaryCollar (R : OriginalRealization U) : BoundaryCollar U` and width-three extension `realizationWidthThreeMap R`, proving closed embedding, disjoint faces, exact interior/frontier, smooth codimension-0 face embeddings, exact affine `R.function` compatibility, and noncriticality.
7. **`A2GInterface.lean`** (166 lines):
   T2: `A2bCollarInterface R`, `A2bFromCollarTarget`, `realizationA2bInterface R`, `anchoredA2bInterface seed`, and non-vacuity theorems `exists_anchored_a2a_collar` (via `exists_anchored_original_countable_morse_decomposition`) and `nonvacuous_euclidean4_unitCap_collar`.
8. **`A2GAudit.lean`** (119 lines):
   Throwing audit checking exact frozen types, declaration origins (`H2R5TargetR21`, `H2FData`, `H2FCollarsR2`, `H2FStatementsR2`, `H1FAnchoredRealization`), zero hypotheses on `cappedBoundaryCollar`, and no `sorry`/`unsafe`/`partial`/`implemented_by`/extra axioms across all `A2G*` modules.
