# LEAD-R16-AGY-H2-A2A Handoff

Scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_h2_a2a_r16_agy` (module prefix `A2G`).
Base environment: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h2_frame_r16/r2/environment/environment.json` + `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h2_frame_r16/r2/objects`.

## 1. Exact Results

- **T1 (Frozen A2a leaf `Poincare4D.H2R5.BoundaryCollar U`) — DONE (NO extra hypotheses, plus full realization-adapted smooth closed collar)**:
  1. **Unconditional frozen collar** (`source/A2GSimpleCollar.lean`):
     - `Poincare4D.A2G.cappedBoundaryCollar {P : Type} [TopologicalSpace P] (U : Opens P) : BoundaryCollar U`
     - `Poincare4D.A2G.exists_cappedBoundaryCollar {P : Type} [TopologicalSpace P] (U : Opens P) : Nonempty (BoundaryCollar U)`
     Constructed on the literal capped cylinder `W U = (P × [0,1)) ∪ (U × {1})` with width 2, disjoint face images (`t < 1/2` vs `t > 1/2`), exact `bottom` / `top` values at parameter `0`, and smooth codimension-0 embeddings (`A2GCollarSmooth`) whenever `P` is a smooth 4-manifold.
  2. **Actual realization-adapted smooth closed collar** (`source/A2GRealizationCollar.lean`):
     - `Poincare4D.A2G.realizationBoundaryCollar (R : OriginalRealization U) : BoundaryCollar U`
     Uses smooth positive shrinking slopes `δ₀(p) = shrinkFn (ε₀ R) (R.bottom_function p)` and `δ₁(u) = shrinkFn (ε₁ R) (R.top_function u)` (constructed from `R.data.bottom_proper`, `R.data.top_proper`, `R.function_bounded_below`, `generalized_tube_lemma`, and locally finite sums of `Real.smoothTransition` in `A2GTransition` and `A2GRealizationTubes`). Proves:
     - **Closed embedding**: `realizationBoundaryCollar_isClosedEmbedding : IsClosedEmbedding (realizationBoundaryCollar R).map` (preventing frontier leakage onto `frontier U × (0, 1)` where a constant-width top collar fails to be closed),
     - **Disjoint face images**: `realizationBoundaryCollar_disjoint_faces`,
     - **Exact interior and frontier**: `realizationBoundaryCollar_interior` (`univ ×ˢ [0, 2)`) and `realizationBoundaryCollar_frontier` (`univ ×ˢ {2}`),
     - **Smoothness and chart compatibility** with `CappedBoundary.cappedChartedSpace` / `nativeModel`: `realizationBoundaryCollar_bottom_smooth`, `realizationBoundaryCollar_top_smooth`, `realizationBoundaryCollar_bottom_immersion`, `realizationBoundaryCollar_top_immersion` (injective `mfderiv` at every point, including boundary points `a = 0, 2`),
     - **Width-three smooth closed extension**: `realizationWidthThreeMap R`, `realizationWidthThree_extends`, `realizationWidthThree_isClosedEmbedding`, `realizationWidthThree_bottom_smooth`, `realizationWidthThree_top_smooth`,
     - **Exact level-function compatibility and noncriticality**:
       - `realizationBoundaryCollar_level_bottom`: `R.function (K (inl p, a)) = R.bottom_function p + a * δ₀ p`,
       - `realizationBoundaryCollar_level_top`: `R.function (K (inr u, a)) = R.top_function u + a * δ₁ u`,
       - `realizationBoundaryCollar_noncritical`: `¬ IsCriticalPointAt nativeModel R.function z` on `range K.map`.

- **T2 (A2b / `SlabPushR2` interface, verification, and non-vacuity) — DONE**:
  - `Poincare4D.A2G.A2bCollarInterface (R : OriginalRealization U)` (`source/A2GInterface.lean`) states the exact interface A2b / `SlabPushR2` / `A2TargetR2` / `CarvedSlab` / A3–A4 require from the fixed collar: `BoundaryCollar U`, `IsClosedEmbedding`, disjoint face collars, exact interior `[0, 2)` covering `bottomFace U ∪ topFace U` (`A2bCollarInterface.boundary_subset_interior`), exact frontier `{a = 2}` (enabling pasting any collar push fixing `a = 2` with the identity off `range collar.map` for `SlabPushR2.fixed`), smooth codimension-0 embeddings on both faces, exact affine `R.function` compatibility + noncriticality, and width-three smooth closed extension.
  - `Poincare4D.A2G.A2bFromCollarTarget` states (without proving A2b) the exact downstream A2b/A2 obligation consuming `A2bCollarInterface (anchoredOriginalRealization seed)`.
  - `Poincare4D.A2G.realizationA2bInterface` and `Poincare4D.A2G.anchoredA2bInterface` prove our theorem provides every field of `A2bCollarInterface`.
  - **Non-vacuity**: `Poincare4D.A2G.exists_anchored_a2a_collar` inhabits `(c, hc, U, R', InitialExhaustionMeetsSides R', stagesMeetFrontier R', A2bCollarInterface R', BoundaryCollar U)` directly from `H1.Handle.H1F.exists_anchored_original_countable_morse_decomposition` for any homotopy 4-sphere `h : M ≃ₕ Sphere4` and puncture `p : M`; `nonvacuous_euclidean4_unitCap_collar` gives a zero-hypothesis concrete inhabitant on the Euclidean unit cap.

## 2. Official Verification Receipts

Every module was probed first, strictly ≤ 300 lines, and officially built with exit code 0:

| Module | Lines | Final receipt | Exit | Source SHA-256 (prefix) | Peak RSS (MiB) |
|---|---:|---|---:|---|---:|
| `A2GTransition` | 199 | `build/A2GTransition-002.json` | 0 | `947010abaf81` | 2209 |
| `A2GSimpleCollar` | 299 | `build/A2GSimpleCollar-001.json` | 0 | `5c2078e1fc5c` | 3921 |
| `A2GCollarTopology` | 270 | `build/A2GCollarTopology-001.json` | 0 | `4cfc7808457c` | 4174 |
| `A2GCollarSmooth` | 248 | `build/A2GCollarSmooth-001.json` | 0 | `81c180b1e71a` | 4161 |
| `A2GRealizationTubes` | 220 | `build/A2GRealizationTubes-002.json` | 0 | `3bb8846ea6e6` | 4043 |
| `A2GRealizationCollar` | 211 | `build/A2GRealizationCollar-002.json` | 0 | `cb251bce4143` | 4191 |
| `A2GInterface` | 166 | `build/A2GInterface-002.json` | 0 | `5598af80c93b` | 4734 |
| `A2GAudit` | 120 | `build/A2GAudit-001.json` | 0 | `943e3cfbf570` | 4981 |

Throwing audit output (`build/A2GAudit-001.log`):
`A2G AUDIT PASS: 182 owned declarations, 92262 resolved constants, axioms [Quot.sound, propext, Classical.choice]`

## 3. Notes for Downstream A2b / Lead

- No frozen statement was weakened or edited; all origins (`H2R5TargetR21`, `H2FData`, `H2FCollarsR2`, `H2FStatementsR2`, `H1FAnchoredRealization`) were verified in `A2GAudit`.
- Recommendation for A2b: consume `anchoredA2bInterface seed` (specifically `realizationBoundaryCollar (anchoredOriginalRealization seed)`) rather than the constant-width `cappedBoundaryCollar U`, because `realizationBoundaryCollar` is a closed embedding with exact frontier `{a = 2}`, so collar pushes fixing `{a = 2}` paste continuously with the identity off `range collar.map` without needing compact cutoff support away from `frontier U`, and collar lines stay strictly transverse to `R.function` inside `bottom_neighborhood` / `top_neighborhood`.
- Note on `SlabPushR2.fixed`: since `fixed` fixes everything outside `range S.collar.map` (`a ≥ 2`), slabs pushed off by `SlabPushR2` must have collar height `hi < 2` (e.g. `[0, 1]`) so the interval `[0, 2]` has room `[hi, 2]` to taper back to the identity at `a = 2`.
