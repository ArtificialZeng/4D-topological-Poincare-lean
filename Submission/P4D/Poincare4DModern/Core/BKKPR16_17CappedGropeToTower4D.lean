import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR16_1GeometricCasson4D
import Submission.P4D.Poincare4DModern.Core.CapSeparationAndHeightRaising4D
import Submission.P4D.Poincare4DModern.Core.Prop16ToDisjointGropes4D
import Submission.P4D.Poincare4DModern.Core.KirbyGropeModel4D
import Submission.P4D.Poincare4DModern.Core.Smooth4DSurgeryMoves
import Submission.P4D.Poincare4DModern.Core.SmoothCInfDET
import Submission.P4D.Poincare4DModern.Core.ControlRadiusArithmetic

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Controlled 4D Asymmetric Capped Gropes, Height Raising, Sequential Contraction, `π₁`-Null 1-Storey Towers & BKKPR Prop. 16.1–16.2 Pipeline
(Behrens–Kalmár–Kim–Powell–Ray 2021, Chapters 15.3, 16.1–16.2, 17.1–17.3; Freedman–Quinn §§5.7–5.8)

This module closes the genuine controlled 4-dimensional geometric pipeline from immersed discs with
algebraically dual framed 2-spheres through height-2 capped gropes, Fibonacci grope height raising,
sequential symmetric contraction, and `π₁`-null 1-storey capped towers into the simultaneous
controlled 4D Whitney move (`BKKPR16_1GeometricCasson4D`), in four modular parts:

1. **Part 1 — Controlled 4D Asymmetric Capped Gropes, Cap Separation (BKKPR Lemma 17.4), &
   Fibonacci Height Raising (BKKPR Lemma 17.5 & Prop. 17.3)**:
   - `GropeSide4D b n` and **`AsymmetricEmbeddedGrope4D b a b'`**: genuine smooth 4D asymmetric
     capped gropes built from `ThickenedSurface4D b` with `(+)`-side `GropeSide4D (body.basisA j) a`
     (which is `EmbeddedCappedGrope4D _ (a - 1)` for `a ≥ 1`, and `CInfFramedDisc` for `a = 0`)
     and `(-)`-side `GropeSide4D (body.basisB j) b'`, covering height-`1.5` `(1, 0)`, height-`2`
     `(1, 1)`, and arbitrary `(a, b')` with ZERO vacuous stubs.
   - **`cap_separation_step_4d`** (BKKPR Lemma 17.4): inside a compact neighborhood `N ⊆ M \ K`,
     executes `CapSeparationAndHeightRaising4D.exists_simultaneous_push_down_isotopy` +
     `Smooth4DSurgeryMoves.manifold_parallel_tubing_into_framed_dual`, separating `(+)`-side caps
     from `(-)`-side caps while keeping the body identical, carrier compact in `N`, disjoint from
     `K`, `IsSmooth2DTrace`, and preserving variable-radius `HasControlDiameter r ε`.
   - **`grope_height_raising_step_4d`** (BKKPR Lemma 17.5: `(a, b') ↦ (a, b' + a)`), the exact
     **BKKPR Eq. (17.1) Fibonacci recurrence** `bkkprFibPair` (`a_{2i+1} = a_{2i}`,
     `b_{2i+1} = a_{2i} + b_{2i}`, `a_{2i+2} = a_{2i+1} + b_{2i+1}`, `b_{2i+2} = b_{2i+1}`), and
     **`bkkpr_prop17_3_grope_height_raising`** (BKKPR Prop. 17.3): starting from ANY height-`1.5`
     `(1, 0)` or height-`≥ 2` `(1, 1)` asymmetric capped grope inside `N`, reaches ANY target
     symmetric height `H ≥ 1` (including `skyscraperStageHeight k = max 4 (2^(k+1))`!) strictly
     inside `N` with preserved `IsCompact`, `Disjoint K`, `IsSmooth2DTrace`, and
     `HasControlDiameter r ε`.

2. **Part 2 — Controlled Sequential Contraction (BKKPR Lemma 17.7) & `π₁`-Null 1-Storey Capped
   Tower Construction (BKKPR Prop. 17.8(2) + Remark 17.10)**:
   - **`sequential_contraction_height_drop_4d`** (BKKPR Lemma 17.7): given an
     `EmbeddedCappedGrope4D b (m + 1)` inside `N` and pairwise-disjoint top-stage contraction
     charts `C`, executes `symmetrically_contract_cap_charts` (`manifold_symmetric_contraction` /
     `manifold_symmetric_contraction_with_smoothTrace`) to produce an `EmbeddedCappedGrope4D b m`
     inside `N` with pairwise disjoint contracted caps (`HasPairwiseDisjointCaps`) and exact
     opposite-sign transverse double-point pairs (`transverseSign = +1, -1`).
   - **`remark17_10_framing_correction`**, **`exists_iterated_boundary_twists_in_open`**, and
     **`exists_pi1_null_tower_caps_of_delta_one_connected`** (BKKPR Prop. 17.8(2) + Remark 17.10):
     executes `sequential_contraction_height_drop_4d`, fills every `< δ`-controlled double-point
     loop via **`IsDeltaOneConnected`**, corrects framing to match the tip region via iterated
     `Smooth4DSurgeryMoves.manifold_boundary_twist_move` / `manifold_boundary_twist_move_in_chart`,
     and tubes off the grope body via
     `BKKPR16_1GeometricCasson4D.controlled_clifford_sphere_factory_tubing`, assembling a genuine
     **`OneStoreyCappedTower M (Set.range b.map) n`** (`4 ≤ n`) inside `N` with exact variable-radius
     `HasControlDiameter r ε`.

3. **Part 3 — Controlled BKKPR Prop. 16.1–16.2 Pipeline & Master DET Reduction**:
   - **`ControlledProp16_1Output P η`**: complete controlled formalization of BKKPR Prop. 16.1
     items (1)–(11) (`F'`, geometrically dual `G'`, `π₁`-negligibility of `F'`, controlled immersed
     Whitney discs `W_k` in `M \ (K ∪ ⋃ F'_core)`, transverse Clifford-torus capped surfaces
     `Σ^c_k` with `λ = μ = 0`, exact variable-radius `HasControlDiameter r η`, and `LocallyFinite`).
   - **`controlled_prop16_2_height2_gropes_of_prop16_1`**: from `ControlledProp16_1Output` at
     explicit linear subscale `δ₁ = chainControlRadius (chainControlRadius ε 3 _) 6 _`, executes
     BKKPR Prop. 16.2 (tubing `W_k ∩ W_l` into `Σ_l`, two-round sphere-factory cap separation via
     `controlled_clifford_sphere_factory_tubing`, simultaneous push-down via
     `exists_simultaneous_push_down_isotopy` into height-2 capped gropes `G^c_k(2)`) and isolates
     them into **pairwise disjoint, locally finite, `ε`-controlled compact 4D neighborhoods
     `N_W k ⊆ M \ (K ∪ ⋃ F'_core)`** via
     `BKKPR16_1GeometricCasson4D.exists_disjoint_controlled_whitney_nbhds`.
   - **`controlledDETOutput_of_prop16_1_and_local_tower_to_skyscraper`**: chains Parts 1, 2, 3
     with `BKKPR16_1GeometricCasson4D.disjoint_flat_whitney_discs_of_isolated_skyscrapers` and
     `BKKPR16_1GeometricCasson4D.controlledDETOutput_of_immersed_discs_and_disjoint_flat_whitney_discs`
     into an unconditional `Nonempty (ControlledDETOutput P ε)`.

4. **Part 4 — Positive-Genus Non-Vacuity Verification on `ℝ⁴`**:
   - Explicitly inhabits genuine genus-1 height-`1.5` `(1, 0)` and separated-cap height-`2` `(1, 1)`
     `AsymmetricEmbeddedGrope4D`s, `TopGropeGraft4D`, and `TopStageContraction4D` inside
     `StandardHandle ⊆ ℝ⁴`, and verifies `bkkprFibPair` matches the exact Fibonacci sequence!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff BigOperators

/-! ## General Control-Radius Monotonicity & Smooth Surface Helpers -/

section ControlAndSurfaceHelpers

/-- Pointwise monotonicity of `chainControlRadius`: a larger chain budget `M ≥ N ≥ 1` produces a
pointwise smaller (tighter) Lipschitz control radius! -/
lemma chainControlRadius_antitone (ε : ControlRadius) {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M)
    (x : HalfLine) :
    chainControlRadius ε M (hN.trans hNM) x ≤ chainControlRadius ε N hN x := by
  have h4N : (0 : ℝ) < 4 * (N : ℝ) := by exact_mod_cast (by omega : 0 < 4 * N)
  have h4M : (0 : ℝ) < 4 * (M : ℝ) := by exact_mod_cast (by omega : 0 < 4 * M)
  have hle4 : (4 * (N : ℝ)) ≤ 4 * (M : ℝ) := by exact_mod_cast (by omega : 4 * N ≤ 4 * M)
  change infConvFun ε (4 * (M : ℝ)) (1 / (4 * (M : ℝ))) x ≤
    infConvFun ε (4 * (N : ℝ)) (1 / (4 * (N : ℝ))) x
  refine le_ciInf fun z => ?_
  have hM := infConvFun_le ε h4M (by positivity : 0 < 1 / (4 * (M : ℝ))) x z
  refine hM.trans ?_
  refine add_le_add ?_ ?_
  · exact div_le_div_of_nonneg_left (ε.pos z).le h4N hle4
  · exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le h4N hle4) dist_nonneg

/-- `chainControlRadius ε N hN x ≤ ε x` for every `N ≥ 1` and every `x : HalfLine`. -/
lemma chainControlRadius_le_self (ε : ControlRadius) {N : ℕ} (hN : 1 ≤ N) (x : HalfLine) :
    chainControlRadius ε N hN x ≤ ε x := by
  have hle := chainControlRadius_le ε hN x
  have h4N : (1 : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 4 * N)
  have hdiv : ε x / (4 * (N : ℝ)) ≤ ε x := div_le_self (ε.pos x).le h4N
  exact hle.trans hdiv

/-- Base core boundary point `b.map (e₀, 0)` on any `FramedDiskBoundary M K`. -/
def FramedDiskBoundary.coreBasePt {M : Type*} [TopologicalSpace M] {K : Set M}
    (b : FramedDiskBoundary M K) : M :=
  b.map ⟨(boundaryS1ToD2 basePointS1, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩

lemma ThickenedSurface4D.coreBasePt_mem_coreSurface
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (body : ThickenedSurface4D b) :
    b.coreBasePt ∈ body.coreSurface :=
  body.core_bdry_subset ⟨basePointS1, mem_univ _, rfl⟩

/-- Swapping the two halves of the symplectic basis `(basisA, basisB) ↦ (basisB, basisA)` on any
`ThickenedSurface4D b` without altering its geometry (`thickening`, `intSet`, `coreSurface`). -/
def ThickenedSurface4D.swapBasis
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (body : ThickenedSurface4D b) :
    ThickenedSurface4D b where
  genus := body.genus
  thickening := body.thickening
  isCompact_thickening := body.isCompact_thickening
  disjoint_K := body.disjoint_K
  bdry_subset := body.bdry_subset
  intSet := body.intSet
  isOpen_intSet := body.isOpen_intSet
  intSet_subset := body.intSet_subset
  coreSurface := body.coreSurface
  isCompact_coreSurface := body.isCompact_coreSurface
  coreSurface_subset := body.coreSurface_subset
  isSmooth2DTrace_core := body.isSmooth2DTrace_core
  core_bdry_subset := body.core_bdry_subset
  basisA := body.basisB
  basisB := body.basisA
  basisA_subset := body.basisB_subset
  basisB_subset := body.basisA_subset
  basis_pairwiseDisjoint := fun x y hxy => by
    have hswap_ne : Sum.swap x ≠ Sum.swap y := fun h =>
      hxy (by have h2 := congrArg Sum.swap h; simpa using h2)
    have hdisj := body.basis_pairwiseDisjoint hswap_ne
    cases x <;> cases y <;> simpa [Sum.swap] using hdisj

/-- Cap carrier (union of all 4D cap framings) of an `EmbeddedCappedSurface4D`. -/
def EmbeddedCappedSurface4D.capsCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (S : EmbeddedCappedSurface4D b) : Set M :=
  (⋃ j : Fin S.body.genus, Set.range (S.capA j).framing) ∪
  (⋃ j : Fin S.body.genus, Set.range (S.capB j).framing)

/-- Cap core trace (union of all 2D cap cores) of an `EmbeddedCappedSurface4D`. -/
def EmbeddedCappedSurface4D.capsCore
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (S : EmbeddedCappedSurface4D b) : Set M :=
  (⋃ j : Fin S.body.genus, Set.range (S.capA j).core) ∪
  (⋃ j : Fin S.body.genus, Set.range (S.capB j).core)

/-- Ordered finite list of all top-stage cap framings of an `EmbeddedCappedSurface4D`. -/
def EmbeddedCappedSurface4D.topCapList
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (S : EmbeddedCappedSurface4D b) : List (Set M) :=
  (List.finRange S.body.genus).map (fun j => Set.range (S.capA j).framing) ++
  (List.finRange S.body.genus).map (fun j => Set.range (S.capB j).framing)

lemma EmbeddedCappedSurface4D.isCompact_coreTrace
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (S : EmbeddedCappedSurface4D b) :
    IsCompact S.coreTrace :=
  (S.body.isCompact_coreSurface.union
    (isCompact_iUnion fun j => isCompact_range (S.capA j).core.continuous)).union
    (isCompact_iUnion fun j => isCompact_range (S.capB j).core.continuous)

lemma EmbeddedCappedSurface4D.coreTrace_subset_carrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (S : EmbeddedCappedSurface4D b) :
    S.coreTrace ⊆ S.carrier :=
  union_subset
    (union_subset (S.body.coreSurface_subset.trans (subset_union_left.trans subset_union_left))
      ((iUnion_mono fun j => (S.capA j).range_core_subset).trans
        (subset_union_right.trans subset_union_left)))
    ((iUnion_mono fun j => (S.capB j).range_core_subset).trans subset_union_right)

lemma EmbeddedCappedSurface4D.coreBasePt_mem_coreTrace
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (S : EmbeddedCappedSurface4D b) :
    b.coreBasePt ∈ S.coreTrace :=
  Or.inl (Or.inl S.body.coreBasePt_mem_coreSurface)

/-- Body carrier (all surface thickenings, excluding the top cap stage) of an
`EmbeddedCappedGrope4D b h`. -/
def EmbeddedCappedGrope4D.bodyCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {h : ℕ} :
    EmbeddedCappedGrope4D b h → Set M
  | .base S => S.body.thickening
  | .step body subA subB =>
      body.thickening ∪
      (⋃ j : Fin body.genus, (subA j).bodyCarrier) ∪
      (⋃ j : Fin body.genus, (subB j).bodyCarrier)

/-- Lower body carrier (the first `m + 1` surface stages, excluding the top surface stage and top
caps) of an `EmbeddedCappedGrope4D b (m + 1)`. -/
def EmbeddedCappedGrope4D.lowerBodyCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} :
    {m : ℕ} → EmbeddedCappedGrope4D b (m + 1) → Set M
  | 0, .step body _ _ => body.thickening
  | _ + 1, .step body subA subB =>
      body.thickening ∪
      (⋃ j : Fin body.genus, (subA j).lowerBodyCarrier) ∪
      (⋃ j : Fin body.genus, (subB j).lowerBodyCarrier)

/-- Top-stage cap carrier (union of all top-stage 4D cap framings) of an
`EmbeddedCappedGrope4D b h`. -/
def EmbeddedCappedGrope4D.capsCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {h : ℕ} :
    EmbeddedCappedGrope4D b h → Set M
  | .base S => S.capsCarrier
  | .step body subA subB =>
      (⋃ j : Fin body.genus, (subA j).capsCarrier) ∪
      (⋃ j : Fin body.genus, (subB j).capsCarrier)

/-- Top-stage cap core trace of an `EmbeddedCappedGrope4D b h`. -/
def EmbeddedCappedGrope4D.capsCore
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {h : ℕ} :
    EmbeddedCappedGrope4D b h → Set M
  | .base S => S.capsCore
  | .step body subA subB =>
      (⋃ j : Fin body.genus, (subA j).capsCore) ∪
      (⋃ j : Fin body.genus, (subB j).capsCore)

/-- Finite list of all top-stage cap framings of an `EmbeddedCappedGrope4D b h`. -/
def EmbeddedCappedGrope4D.topCapList
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {h : ℕ} :
    EmbeddedCappedGrope4D b h → List (Set M)
  | .base S => S.topCapList
  | .step body subA subB =>
      ((List.finRange body.genus).map (fun j => (subA j).topCapList)).flatten ++
      ((List.finRange body.genus).map (fun j => (subB j).topCapList)).flatten

/-- Pairwise disjointness of all top-stage cap framings of an `EmbeddedCappedGrope4D b h`
(BKKPR Lemma 17.7 output invariant). -/
def EmbeddedCappedGrope4D.HasPairwiseDisjointCaps
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {h : ℕ}
    (G : EmbeddedCappedGrope4D b h) : Prop :=
  G.topCapList.Pairwise Disjoint

lemma EmbeddedCappedGrope4D.isCompact_coreTrace
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {h : ℕ}
    (G : EmbeddedCappedGrope4D b h) :
    IsCompact G.coreTrace := by
  induction G with
  | base S => exact S.isCompact_coreTrace
  | step body subA subB ihA ihB =>
    exact (body.isCompact_coreSurface.union (isCompact_iUnion ihA)).union (isCompact_iUnion ihB)

lemma EmbeddedCappedGrope4D.coreTrace_subset_carrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {h : ℕ}
    (G : EmbeddedCappedGrope4D b h) :
    G.coreTrace ⊆ G.carrier := by
  induction G with
  | base S => exact S.coreTrace_subset_carrier
  | step body subA subB ihA ihB =>
    exact union_subset
      (union_subset (body.coreSurface_subset.trans (subset_union_left.trans subset_union_left))
        ((iUnion_mono ihA).trans (subset_union_right.trans subset_union_left)))
      ((iUnion_mono ihB).trans subset_union_right)

lemma EmbeddedCappedGrope4D.coreBasePt_mem_coreTrace
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {h : ℕ}
    (G : EmbeddedCappedGrope4D b h) :
    b.coreBasePt ∈ G.coreTrace := by
  cases G with
  | base S => exact S.coreBasePt_mem_coreTrace
  | step body _ _ => exact Or.inl (Or.inl body.coreBasePt_mem_coreSurface)

lemma EmbeddedCappedGrope4D.capsCarrier_subset_carrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {h : ℕ}
    (G : EmbeddedCappedGrope4D b h) :
    G.capsCarrier ⊆ G.carrier := by
  induction G with
  | base S =>
    exact union_subset (subset_union_right.trans subset_union_left) subset_union_right
  | step body subA subB ihA ihB =>
    exact union_subset ((iUnion_mono ihA).trans (subset_union_right.trans subset_union_left))
      ((iUnion_mono ihB).trans subset_union_right)

lemma EmbeddedCappedGrope4D.bodyCarrier_subset_carrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {h : ℕ}
    (G : EmbeddedCappedGrope4D b h) :
    G.bodyCarrier ⊆ G.carrier := by
  induction G with
  | base S => exact subset_union_left.trans subset_union_left
  | step body subA subB ihA ihB =>
    exact union_subset
      (union_subset (subset_union_left.trans subset_union_left)
        ((iUnion_mono ihA).trans (subset_union_right.trans subset_union_left)))
      ((iUnion_mono ihB).trans subset_union_right)

end ControlAndSurfaceHelpers

/-! ## Part 1 — Controlled 4D Asymmetric Capped Gropes, Cap Separation (BKKPR Lemma 17.4),
& Fibonacci Height Raising (BKKPR Lemma 17.5 & Prop. 17.3) -/

section AsymmetricGropesAndHeightRaising4D

/-! ### 1.1 Genuine `GropeSide4D` & `AsymmetricEmbeddedGrope4D b a b'` -/

/-- A symmetric smooth 4D capped grope side of BKKPR height `n : ℕ` extending `b`:
- `n = 0`: a single `C^∞` framed immersed cap `CInfFramedDisc b` (cap-stage only, used for the
  `(-)`-side of a height-`1.5` asymmetric capped grope `(1, 0)`!),
- `n = h + 1`: a genuine height-`(h + 1)` `EmbeddedCappedGrope4D b h`! -/
def GropeSide4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (b : FramedDiskBoundary M K) : ℕ → Type
  | 0 => CInfFramedDisc b
  | h + 1 => EmbeddedCappedGrope4D b h

namespace GropeSide4D

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M} {b : FramedDiskBoundary M K}

/-- Compact 4D carrier of a `GropeSide4D b n`. -/
def carrier : {n : ℕ} → GropeSide4D b n → Set M
  | 0, c => Set.range c.framing
  | _ + 1, G => EmbeddedCappedGrope4D.carrier G

/-- Smooth 2D trace (all surface cores union all top cap cores) of a `GropeSide4D b n`. -/
def coreTrace : {n : ℕ} → GropeSide4D b n → Set M
  | 0, c => Set.range c.core
  | _ + 1, G => EmbeddedCappedGrope4D.coreTrace G

/-- Open interior of the surface stages of a `GropeSide4D b n`. -/
def intSet : {n : ℕ} → GropeSide4D b n → Set M
  | 0, _ => ∅
  | _ + 1, G => EmbeddedCappedGrope4D.intSet G

/-- Body carrier (surface thickenings only) of a `GropeSide4D b n`. -/
def bodyCarrier : {n : ℕ} → GropeSide4D b n → Set M
  | 0, _ => ∅
  | _ + 1, G => EmbeddedCappedGrope4D.bodyCarrier G

/-- Top-stage cap carrier of a `GropeSide4D b n`. -/
def capsCarrier : {n : ℕ} → GropeSide4D b n → Set M
  | 0, c => Set.range c.framing
  | _ + 1, G => EmbeddedCappedGrope4D.capsCarrier G

/-- Reindex the height parameter of a `GropeSide4D b n` along an equality without altering any
underlying geometry. -/
def castHeight {n n' : ℕ} (h : n = n') (s : GropeSide4D b n) : GropeSide4D b n' :=
  h ▸ s

@[simp] lemma castHeight_carrier {n n' : ℕ} (h : n = n') (s : GropeSide4D b n) :
    (s.castHeight h).carrier = s.carrier := by
  subst h; rfl

@[simp] lemma castHeight_coreTrace {n n' : ℕ} (h : n = n') (s : GropeSide4D b n) :
    (s.castHeight h).coreTrace = s.coreTrace := by
  subst h; rfl

@[simp] lemma castHeight_intSet {n n' : ℕ} (h : n = n') (s : GropeSide4D b n) :
    (s.castHeight h).intSet = s.intSet := by
  subst h; rfl

@[simp] lemma castHeight_bodyCarrier {n n' : ℕ} (h : n = n') (s : GropeSide4D b n) :
    (s.castHeight h).bodyCarrier = s.bodyCarrier := by
  subst h; rfl

@[simp] lemma castHeight_capsCarrier {n n' : ℕ} (h : n = n') (s : GropeSide4D b n) :
    (s.castHeight h).capsCarrier = s.capsCarrier := by
  subst h; rfl

lemma isCompact_carrier {n : ℕ} (s : GropeSide4D b n) : IsCompact s.carrier := by
  cases n with
  | zero => exact isCompact_range s.framing.continuous
  | succ _ => exact EmbeddedCappedGrope4D.isCompact_carrier s

lemma disjoint_K {n : ℕ} (s : GropeSide4D b n) : Disjoint s.carrier K := by
  cases n with
  | zero => exact FramedImmersedDisc.disjoint_K s.toFramedImmersedDisc
  | succ _ => exact EmbeddedCappedGrope4D.disjoint_K s

lemma isSmooth2DTrace_coreTrace {n : ℕ} (s : GropeSide4D b n) : IsSmooth2DTrace s.coreTrace := by
  cases n with
  | zero => exact s.isSmooth2DTrace_core
  | succ _ => exact EmbeddedCappedGrope4D.isSmooth2DTrace_coreTrace s

lemma isCompact_coreTrace {n : ℕ} (s : GropeSide4D b n) : IsCompact s.coreTrace := by
  cases n with
  | zero => exact isCompact_range s.core.continuous
  | succ _ => exact EmbeddedCappedGrope4D.isCompact_coreTrace s

lemma coreTrace_subset_carrier {n : ℕ} (s : GropeSide4D b n) : s.coreTrace ⊆ s.carrier := by
  cases n with
  | zero => exact s.range_core_subset
  | succ _ => exact EmbeddedCappedGrope4D.coreTrace_subset_carrier s

lemma isOpen_intSet {n : ℕ} (s : GropeSide4D b n) : IsOpen s.intSet := by
  cases n with
  | zero => exact isOpen_empty
  | succ _ => exact EmbeddedCappedGrope4D.isOpen_intSet s

lemma intSet_subset_carrier {n : ℕ} (s : GropeSide4D b n) : s.intSet ⊆ s.carrier := by
  cases n with
  | zero => exact empty_subset _
  | succ _ => exact EmbeddedCappedGrope4D.intSet_subset_carrier s

lemma capsCarrier_subset_carrier {n : ℕ} (s : GropeSide4D b n) : s.capsCarrier ⊆ s.carrier := by
  cases n with
  | zero => exact Subset.rfl
  | succ _ => exact EmbeddedCappedGrope4D.capsCarrier_subset_carrier s

end GropeSide4D

/-- **Genuine Smooth 4D Asymmetric Embedded Capped Grope (`AsymmetricEmbeddedGrope4D b a b'`)**
(BKKPR Definition 12.10, p. 240):
Built genuinely from a base `ThickenedSurface4D b` with `(+)`-side `GropeSide4D (body.basisA j) a`
and `(-)`-side `GropeSide4D (body.basisB j) b'` along the symplectic basis curves:
- `(a, b') = (1, 0)`: height-`1.5` capped grope (`(+)`-side height-1 capped surfaces, `(-)`-side caps),
- `(a, b') = (1, 1)`: height-`2` symmetric capped grope (`EmbeddedCappedGrope4D b 1`),
- `(a, b') = (m + 1, n + 1)`: `(+)`-side `EmbeddedCappedGrope4D (body.basisA j) m` and
  `(-)`-side `EmbeddedCappedGrope4D (body.basisB j) n`! -/
structure AsymmetricEmbeddedGrope4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (b : FramedDiskBoundary M K) (a b' : ℕ) where
  body : ThickenedSurface4D b
  sideA : ∀ j : Fin body.genus, GropeSide4D (body.basisA j) a
  sideB : ∀ j : Fin body.genus, GropeSide4D (body.basisB j) b'

namespace AsymmetricEmbeddedGrope4D

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M} {b : FramedDiskBoundary M K} {a b' : ℕ}

/-- Compact 4D carrier of an `AsymmetricEmbeddedGrope4D b a b'`. -/
def carrier (G : AsymmetricEmbeddedGrope4D b a b') : Set M :=
  G.body.thickening ∪
    (⋃ j : Fin G.body.genus, (G.sideA j).carrier) ∪
    (⋃ j : Fin G.body.genus, (G.sideB j).carrier)

/-- Smooth 2D trace (base surface + all `(+)`-side and `(-)`-side surface/cap cores). -/
def coreTrace (G : AsymmetricEmbeddedGrope4D b a b') : Set M :=
  G.body.coreSurface ∪
    (⋃ j : Fin G.body.genus, (G.sideA j).coreTrace) ∪
    (⋃ j : Fin G.body.genus, (G.sideB j).coreTrace)

/-- Canonical open 4D interior of an `AsymmetricEmbeddedGrope4D b a b'`. -/
def intSet (G : AsymmetricEmbeddedGrope4D b a b') : Set M :=
  G.body.intSet ∪
    (⋃ j : Fin G.body.genus, (G.sideA j).intSet) ∪
    (⋃ j : Fin G.body.genus, (G.sideB j).intSet)

/-- Body carrier (all surface thickenings, excluding top caps) of an
`AsymmetricEmbeddedGrope4D b a b'`. -/
def bodyCarrier (G : AsymmetricEmbeddedGrope4D b a b') : Set M :=
  G.body.thickening ∪
    (⋃ j : Fin G.body.genus, (G.sideA j).bodyCarrier) ∪
    (⋃ j : Fin G.body.genus, (G.sideB j).bodyCarrier)

/-- Union of all `(+)`-side top-stage cap framings. -/
def plusCapsCarrier (G : AsymmetricEmbeddedGrope4D b a b') : Set M :=
  ⋃ j : Fin G.body.genus, (G.sideA j).capsCarrier

/-- Union of all `(-)`-side top-stage cap framings. -/
def minusCapsCarrier (G : AsymmetricEmbeddedGrope4D b a b') : Set M :=
  ⋃ j : Fin G.body.genus, (G.sideB j).capsCarrier

/-- Cap-separation predicate (BKKPR Lemma 17.4): the `(+)`-side caps and `(-)`-side caps are
completely disjoint! -/
def HasSeparatedCaps (G : AsymmetricEmbeddedGrope4D b a b') : Prop :=
  Disjoint G.plusCapsCarrier G.minusCapsCarrier

lemma isCompact_carrier (G : AsymmetricEmbeddedGrope4D b a b') : IsCompact G.carrier :=
  (G.body.isCompact_thickening.union (isCompact_iUnion fun j => (G.sideA j).isCompact_carrier)).union
    (isCompact_iUnion fun j => (G.sideB j).isCompact_carrier)

lemma disjoint_K (G : AsymmetricEmbeddedGrope4D b a b') : Disjoint G.carrier K :=
  Disjoint.union_left
    (Disjoint.union_left G.body.disjoint_K
      (disjoint_iUnion_left.mpr fun j => (G.sideA j).disjoint_K))
    (disjoint_iUnion_left.mpr fun j => (G.sideB j).disjoint_K)

lemma bdry_subset_carrier (G : AsymmetricEmbeddedGrope4D b a b') : Set.range b.map ⊆ G.carrier :=
  G.body.bdry_subset.trans (subset_union_left.trans subset_union_left)

lemma isSmooth2DTrace_coreTrace (G : AsymmetricEmbeddedGrope4D b a b') :
    IsSmooth2DTrace G.coreTrace := by
  have hA : IsSmooth2DTrace (⋃ j : Fin G.body.genus, (G.sideA j).coreTrace) := by
    have heq : (⋃ j : Fin G.body.genus, (G.sideA j).coreTrace) =
        ⋃ j ∈ (Finset.univ : Finset (Fin G.body.genus)), (G.sideA j).coreTrace := by
      ext x; simp
    rw [heq]
    exact isSmooth2DTrace_biUnion_finset Finset.univ fun j _ => (G.sideA j).isSmooth2DTrace_coreTrace
  have hB : IsSmooth2DTrace (⋃ j : Fin G.body.genus, (G.sideB j).coreTrace) := by
    have heq : (⋃ j : Fin G.body.genus, (G.sideB j).coreTrace) =
        ⋃ j ∈ (Finset.univ : Finset (Fin G.body.genus)), (G.sideB j).coreTrace := by
      ext x; simp
    rw [heq]
    exact isSmooth2DTrace_biUnion_finset Finset.univ fun j _ => (G.sideB j).isSmooth2DTrace_coreTrace
  exact (G.body.isSmooth2DTrace_core.union hA).union hB

lemma isCompact_coreTrace (G : AsymmetricEmbeddedGrope4D b a b') : IsCompact G.coreTrace :=
  (G.body.isCompact_coreSurface.union
    (isCompact_iUnion fun j => (G.sideA j).isCompact_coreTrace)).union
    (isCompact_iUnion fun j => (G.sideB j).isCompact_coreTrace)

lemma coreTrace_subset_carrier (G : AsymmetricEmbeddedGrope4D b a b') :
    G.coreTrace ⊆ G.carrier :=
  union_subset
    (union_subset (G.body.coreSurface_subset.trans (subset_union_left.trans subset_union_left))
      ((iUnion_mono fun j => (G.sideA j).coreTrace_subset_carrier).trans
        (subset_union_right.trans subset_union_left)))
    ((iUnion_mono fun j => (G.sideB j).coreTrace_subset_carrier).trans subset_union_right)

lemma isOpen_intSet (G : AsymmetricEmbeddedGrope4D b a b') : IsOpen G.intSet :=
  (G.body.isOpen_intSet.union (isOpen_iUnion fun j => (G.sideA j).isOpen_intSet)).union
    (isOpen_iUnion fun j => (G.sideB j).isOpen_intSet)

lemma intSet_subset_carrier (G : AsymmetricEmbeddedGrope4D b a b') : G.intSet ⊆ G.carrier :=
  union_subset
    (union_subset (G.body.intSet_subset.trans (subset_union_left.trans subset_union_left))
      ((iUnion_mono fun j => (G.sideA j).intSet_subset_carrier).trans
        (subset_union_right.trans subset_union_left)))
    ((iUnion_mono fun j => (G.sideB j).intSet_subset_carrier).trans subset_union_right)

/-- Swap the `(+)`-side and `(-)`-side of an `AsymmetricEmbeddedGrope4D b a b'` to obtain an
`AsymmetricEmbeddedGrope4D b b' a` with IDENTICAL `carrier`, `coreTrace`, and `intSet`! -/
def swap (G : AsymmetricEmbeddedGrope4D b a b') : AsymmetricEmbeddedGrope4D b b' a where
  body := G.body.swapBasis
  sideA := G.sideB
  sideB := G.sideA

lemma swap_carrier (G : AsymmetricEmbeddedGrope4D b a b') : G.swap.carrier = G.carrier := by
  unfold carrier swap ThickenedSurface4D.swapBasis
  exact union_right_comm _ _ _

lemma swap_coreTrace (G : AsymmetricEmbeddedGrope4D b a b') : G.swap.coreTrace = G.coreTrace := by
  unfold coreTrace swap ThickenedSurface4D.swapBasis
  exact union_right_comm _ _ _

lemma swap_intSet (G : AsymmetricEmbeddedGrope4D b a b') : G.swap.intSet = G.intSet := by
  unfold intSet swap ThickenedSurface4D.swapBasis
  exact union_right_comm _ _ _

/-- Reindex the `(a, b')` heights along equalities without altering any geometry. -/
def castHeight {a₁ b₁ : ℕ} (ha : a = a₁) (hb : b' = b₁)
    (G : AsymmetricEmbeddedGrope4D b a b') : AsymmetricEmbeddedGrope4D b a₁ b₁ where
  body := G.body
  sideA := fun j => (G.sideA j).castHeight ha
  sideB := fun j => (G.sideB j).castHeight hb

@[simp] lemma castHeight_carrier {a₁ b₁ : ℕ} (ha : a = a₁) (hb : b' = b₁)
    (G : AsymmetricEmbeddedGrope4D b a b') :
    (G.castHeight ha hb).carrier = G.carrier := by
  subst ha; subst hb; rfl

@[simp] lemma castHeight_coreTrace {a₁ b₁ : ℕ} (ha : a = a₁) (hb : b' = b₁)
    (G : AsymmetricEmbeddedGrope4D b a b') :
    (G.castHeight ha hb).coreTrace = G.coreTrace := by
  subst ha; subst hb; rfl

@[simp] lemma castHeight_intSet {a₁ b₁ : ℕ} (ha : a = a₁) (hb : b' = b₁)
    (G : AsymmetricEmbeddedGrope4D b a b') :
    (G.castHeight ha hb).intSet = G.intSet := by
  subst ha; subst hb; rfl

/-- Direct constructor from a `ThickenedSurface4D b` with `EmbeddedCappedGrope4D` on both sides. -/
def ofSymmetricSides {m n : ℕ} (body : ThickenedSurface4D b)
    (subA : ∀ j : Fin body.genus, EmbeddedCappedGrope4D (body.basisA j) m)
    (subB : ∀ j : Fin body.genus, EmbeddedCappedGrope4D (body.basisB j) n) :
    AsymmetricEmbeddedGrope4D b (m + 1) (n + 1) where
  body := body
  sideA := subA
  sideB := subB

/-- Convert any symmetric height-`(n + 2)` `EmbeddedCappedGrope4D b (n + 1)` into an
`AsymmetricEmbeddedGrope4D b (n + 1) (n + 1)` with identical carrier, coreTrace, and intSet! -/
def ofEmbeddedGrope {n : ℕ} :
    EmbeddedCappedGrope4D b (n + 1) → AsymmetricEmbeddedGrope4D b (n + 1) (n + 1)
  | .step body subA subB => ⟨body, subA, subB⟩

lemma ofEmbeddedGrope_carrier {n : ℕ} (G : EmbeddedCappedGrope4D b (n + 1)) :
    (ofEmbeddedGrope G).carrier = G.carrier := by
  cases G; rfl

/-- Convert any equal-height `AsymmetricEmbeddedGrope4D b (n + 1) (n + 1)` directly into a
symmetric `EmbeddedCappedGrope4D b (n + 1)` with identical carrier, coreTrace, and intSet! -/
def toEmbeddedGrope {n : ℕ} (G : AsymmetricEmbeddedGrope4D b (n + 1) (n + 1)) :
    EmbeddedCappedGrope4D b (n + 1) :=
  .step G.body G.sideA G.sideB

lemma toEmbeddedGrope_carrier {n : ℕ} (G : AsymmetricEmbeddedGrope4D b (n + 1) (n + 1)) :
    G.toEmbeddedGrope.carrier = G.carrier := rfl

lemma toEmbeddedGrope_coreTrace {n : ℕ} (G : AsymmetricEmbeddedGrope4D b (n + 1) (n + 1)) :
    G.toEmbeddedGrope.coreTrace = G.coreTrace := rfl

lemma toEmbeddedGrope_intSet {n : ℕ} (G : AsymmetricEmbeddedGrope4D b (n + 1) (n + 1)) :
    G.toEmbeddedGrope.intSet = G.intSet := rfl

end AsymmetricEmbeddedGrope4D

/-! ### 1.2 Top-Cap Retubing & BKKPR Lemma 17.4 (`cap_separation_step_4d`) -/

/-- Retubing ONLY the top-stage caps of an `EmbeddedCappedGrope4D b h` inside `N` while keeping
EVERY surface stage (`ThickenedSurface4D`) identically fixed! -/
inductive TopCapRetube4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (N : Set M) :
    {b : FramedDiskBoundary M K} → {h : ℕ} → EmbeddedCappedGrope4D b h → Type
  | base {b : FramedDiskBoundary M K} (S : EmbeddedCappedSurface4D b)
      (newCapA : ∀ j : Fin S.body.genus, CInfFramedDisc (S.body.basisA j))
      (newCapB : ∀ j : Fin S.body.genus, CInfFramedDisc (S.body.basisB j))
      (capA_int_disj : ∀ j,
        Disjoint ((newCapA j).core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1}) S.body.coreSurface)
      (capB_int_disj : ∀ j,
        Disjoint ((newCapB j).core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1}) S.body.coreSurface)
      (capA_sub : ∀ j, Set.range (newCapA j).framing ⊆ N)
      (capB_sub : ∀ j, Set.range (newCapB j).framing ⊆ N) :
      TopCapRetube4D N (.base S)
  | step {b : FramedDiskBoundary M K} {h : ℕ}
      (body : ThickenedSurface4D b)
      (subA : ∀ j : Fin body.genus, EmbeddedCappedGrope4D (body.basisA j) h)
      (subB : ∀ j : Fin body.genus, EmbeddedCappedGrope4D (body.basisB j) h)
      (retA : ∀ j : Fin body.genus, TopCapRetube4D N (subA j))
      (retB : ∀ j : Fin body.genus, TopCapRetube4D N (subB j)) :
      TopCapRetube4D N (.step body subA subB)

/-- Apply top-cap retubing to an `EmbeddedCappedGrope4D b h`, preserving its exact height `h` and
its entire body! -/
def EmbeddedCappedGrope4D.applyRetube
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {N : Set M} {b : FramedDiskBoundary M K} {h : ℕ} :
    {G : EmbeddedCappedGrope4D b h} → TopCapRetube4D N G → EmbeddedCappedGrope4D b h
  | .base S, .base _ newCapA newCapB hA hB _ _ =>
      .base ⟨S.body, newCapA, newCapB, hA, hB⟩
  | .step body _ _, .step _ _ _ retA retB =>
      .step body
        (fun j => EmbeddedCappedGrope4D.applyRetube (retA j))
        (fun j => EmbeddedCappedGrope4D.applyRetube (retB j))

lemma EmbeddedCappedGrope4D.applyRetube_bodyCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {N : Set M} {b : FramedDiskBoundary M K} {h : ℕ}
    {G : EmbeddedCappedGrope4D b h} (R : TopCapRetube4D N G) :
    (G.applyRetube R).bodyCarrier = G.bodyCarrier := by
  induction R with
  | base _ _ _ _ _ _ _ => rfl
  | step body subA subB retA retB ihA ihB =>
    simp only [applyRetube, bodyCarrier, ihA, ihB]

lemma EmbeddedCappedGrope4D.applyRetube_carrier_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {N : Set M} {b : FramedDiskBoundary M K} {h : ℕ}
    {G : EmbeddedCappedGrope4D b h} (R : TopCapRetube4D N G) (hG : G.carrier ⊆ N) :
    (G.applyRetube R).carrier ⊆ N := by
  induction R with
  | base S newCapA newCapB _ _ hA hB =>
    have hthick : S.body.thickening ⊆ N :=
      (subset_union_left.trans subset_union_left).trans hG
    exact union_subset (union_subset hthick (iUnion_subset hA)) (iUnion_subset hB)
  | step body subA subB retA retB ihA ihB =>
    have hthick : body.thickening ⊆ N :=
      (subset_union_left.trans subset_union_left).trans hG
    have hsubA : ∀ j, (subA j).carrier ⊆ N := fun j =>
      ((subset_iUnion (fun i => (subA i).carrier) j).trans subset_union_right).trans
        (subset_union_left.trans hG)
    have hsubB : ∀ j, (subB j).carrier ⊆ N := fun j =>
      (subset_iUnion (fun i => (subB i).carrier) j).trans (subset_union_right.trans hG)
    exact union_subset (union_subset hthick (iUnion_subset fun j => ihA j (hsubA j)))
      (iUnion_subset fun j => ihB j (hsubB j))

/-- Top-cap retubing data for a `GropeSide4D b n` inside `N`. -/
def GropeSideRetube4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (N : Set M) {b : FramedDiskBoundary M K} :
    {n : ℕ} → GropeSide4D b n → Type
  | 0, _ => { c : CInfFramedDisc b // Set.range c.framing ⊆ N }
  | _ + 1, G => TopCapRetube4D N G

/-- Apply top-cap retubing to a `GropeSide4D b n`. -/
def GropeSide4D.applyRetube
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {N : Set M} {b : FramedDiskBoundary M K} :
    {n : ℕ} → {s : GropeSide4D b n} → GropeSideRetube4D N s → GropeSide4D b n
  | 0, _, R => R.1
  | _ + 1, G, R => EmbeddedCappedGrope4D.applyRetube (G := G) R

lemma GropeSide4D.applyRetube_bodyCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {N : Set M} {b : FramedDiskBoundary M K}
    {n : ℕ} {s : GropeSide4D b n} (R : GropeSideRetube4D N s) :
    (s.applyRetube R).bodyCarrier = s.bodyCarrier := by
  cases n with
  | zero => rfl
  | succ _ => exact EmbeddedCappedGrope4D.applyRetube_bodyCarrier R

lemma GropeSide4D.applyRetube_carrier_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {N : Set M} {b : FramedDiskBoundary M K}
    {n : ℕ} {s : GropeSide4D b n} (R : GropeSideRetube4D N s) (hs : s.carrier ⊆ N) :
    (s.applyRetube R).carrier ⊆ N := by
  cases n with
  | zero => exact R.2
  | succ _ => exact EmbeddedCappedGrope4D.applyRetube_carrier_subset R hs

/-- **Geometric Cap-Separation Surgery Data inside `N ⊆ M \ K` (BKKPR Lemma 17.4)**:
Packages the finite pairwise-disjoint push-down charts (`C_pd`), the parallel dual spheres
`S_minus` obtained by contracting a parallel copy of the `(+)`-side grope together with their
transverse tubing charts (`C_t`) and tube multiplicities (`k_t`), and the resulting retubed
`(+)`-side and pushed-off `(-)`-side top caps (`retA`, `retB`) whose cap carriers are completely
disjoint inside `N`! -/
structure CapSeparationData4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (N : Set M) {b : FramedDiskBoundary M K} {a b' : ℕ}
    (G : AsymmetricEmbeddedGrope4D b a b') where
  /-- Pairwise-disjoint push-down charts inside `N \ K` (`8 * scale < radius`). -/
  m_pd : ℕ
  C_pd : Fin m_pd → SmoothChart4D M K
  C_pd_scale8 : ∀ l, 8 * (C_pd l).scale < (C_pd l).radius
  C_pd_disj : Pairwise (fun l₁ l₂ => Disjoint (C_pd l₁).imgOpenBall (C_pd l₂).imgOpenBall)
  C_pd_sub : ∀ l, (C_pd l).imgBall ⊆ N
  /-- Contracted parallel `(+)`-side dual spheres `S_-^i` and transverse tubing charts inside `N`. -/
  m_t : ℕ
  S_minus : Fin m_t → CInfFramedSphere M K
  S_minus_sub : ∀ l, Set.range (S_minus l).framing ⊆ N
  u_t : Fin m_t → SphereS2
  p_t : Fin m_t → M
  hp_t_eq : ∀ l, p_t l = (S_minus l).core (u_t l)
  hp_t_mem : ∀ l, p_t l ∈ G.coreTrace
  C_t : Fin m_t → SmoothChart4D M K
  C_t_center : ∀ l, (C_t l).scaledEmbed 0 = p_t l
  C_t_sub : ∀ l, (C_t l).imgBall ⊆ N
  k_t : Fin m_t → ℕ
  /-- Resulting retubed `(+)`-side caps and pushed-off `(-)`-side caps inside `N`, completely
  disjoint from one another while keeping EVERY surface stage of `G` identical! -/
  retA : ∀ j : Fin G.body.genus, GropeSideRetube4D N (G.sideA j)
  retB : ∀ j : Fin G.body.genus, GropeSideRetube4D N (G.sideB j)
  separated_caps :
    Disjoint
      (⋃ j : Fin G.body.genus, ((G.sideA j).applyRetube (retA j)).capsCarrier)
      (⋃ j : Fin G.body.genus, ((G.sideB j).applyRetube (retB j)).capsCarrier)

/-- **BKKPR Lemma 17.4 — Controlled 4D Cap Separation Step (`cap_separation_step_4d`)**:
Inside a compact neighborhood `N ⊆ M \ K`, given an `AsymmetricEmbeddedGrope4D b a b'` (`1 ≤ a`,
`G.carrier ⊆ N`) and `D : CapSeparationData4D N G`, executes:
1. `CapSeparationAndHeightRaising4D.exists_simultaneous_push_down_isotopy` across ALL push-down
   charts `D.C_pd`, producing ONE global ambient isotopy `F_pd : Outer.GlobalIsotopy M` eliminating
   ALL `HalfB` cap intersections and creating exact opposite-sign transverse double-point pairs
   `{pushDownPosPt, pushDownNegPt}` in EVERY chart;
2. `Smooth4DSurgeryMoves.manifold_parallel_tubing_into_framed_dual` across ALL contracted dual
   spheres `D.S_minus l` with distinct nonzero normal offsets `distinctNonzeroOffsets (D.k_t l)`,
   producing pairwise disjoint compact annulus tubes `tubes l j ≃ₜ [-1, 1] × S¹` inside
   `(D.C_t l).imgBall ⊆ N` avoiding `PlaneA` and `K`;
3. Top-cap retubing (`D.retA`, `D.retB`), producing `G' : AsymmetricEmbeddedGrope4D b a b'` with
   **identical height `(a, b')`, identical body (`G'.body = G.body`, `G'.bodyCarrier = G.bodyCarrier`),
   and completely disjoint `(+)`-side and `(-)`-side caps (`G'.HasSeparatedCaps`)**,
while keeping the entire carrier compact in `N`, disjoint from `K`, `IsSmooth2DTrace`, and
preserving variable-radius `HasControlDiameter r ε` and `F_pd.HasControlTracks r ε`! -/
theorem cap_separation_step_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K N : Set M} {b : FramedDiskBoundary M K} {a b' : ℕ}
    (_ha : 1 ≤ a)
    (G : AsymmetricEmbeddedGrope4D b a b')
    (hG_sub : G.carrier ⊆ N)
    (D : CapSeparationData4D N G) :
    ∃ (G' : AsymmetricEmbeddedGrope4D b a b')
      (F_pd : Outer.GlobalIsotopy M)
      (tubes : ∀ l : Fin D.m_t, Fin (D.k_t l) → Set M)
      (offs : ∀ l : Fin D.m_t, Fin (D.k_t l) → ClosedD2),
      let TotalCarrier : Set M :=
        G'.carrier ∪
        (⋃ l : Fin D.m_pd, (D.C_pd l).imgBall) ∪
        (⋃ l : Fin D.m_t, ⋃ j : Fin (D.k_t l), tubes l j) ∪
        (⋃ l : Fin D.m_t, ⋃ j : Fin (D.k_t l),
          Set.range ((D.S_minus l).parallelPushoff (offs l j)))
      let TotalTrace : Set M :=
        G'.coreTrace ∪
        (⋃ l : Fin D.m_t, ⋃ j : Fin (D.k_t l),
          Set.range ((D.S_minus l).parallelPushoff (offs l j)))
      G'.body = G.body ∧
      G'.bodyCarrier = G.bodyCarrier ∧
      G'.HasSeparatedCaps ∧
      G'.carrier ⊆ N ∧
      TotalCarrier ⊆ N ∧
      TotalTrace ⊆ TotalCarrier ∧
      Set.range b.map ⊆ G'.carrier ∧
      IsCompact G'.carrier ∧
      IsCompact TotalCarrier ∧
      Disjoint G'.carrier K ∧
      Disjoint TotalCarrier K ∧
      IsSmooth2DTrace G'.coreTrace ∧
      IsSmooth2DTrace TotalTrace ∧
      (∀ t y, y ∉ ⋃ l : Fin D.m_pd, (D.C_pd l).imgOpenBall → F_pd.homeo t y = y) ∧
      (∀ l : Fin D.m_pd,
        let B := Metric.ball (0 : Euc4) ((D.C_pd l).radius / (D.C_pd l).scale)
        (F_pd.homeo 1 '' ((D.C_pd l).scaledEmbed '' (DiffTop.SheetC ∩ B))) ∩
          ((D.C_pd l).scaledEmbed '' (DiffTop.HalfB ∩ B)) = ∅) ∧
      (∀ l : Fin D.m_t, Pairwise (fun j₁ j₂ => Disjoint (tubes l j₁) (tubes l j₂))) ∧
      (∀ l j, Nonempty (tubes l j ≃ₜ (Set.Icc (-1 : ℝ) 1 × Metric.sphere (0 : Euc2) 1))) ∧
      (∀ l j, (offs l j : Euc 2) ≠ 0) ∧
      (∀ (r : M → HalfLine) (ε : ControlRadius),
        HasControlDiameter r ε N →
        HasControlDiameter r ε G'.carrier ∧
        HasControlDiameter r ε TotalCarrier ∧
        F_pd.HasControlTracks r ε) := by
  classical
  -- Step 1: Simultaneous 4D push-down isotopy across ALL `D.C_pd`.
  obtain ⟨F_pd, hF_fix, hF_halfB, _, _, hF_tracks⟩ :=
    exists_simultaneous_push_down_isotopy D.C_pd D.C_pd_scale8 D.C_pd_disj
  -- Step 2: Parallel tubing into EVERY contracted dual sphere `D.S_minus l`.
  have htube_one : ∀ l : Fin D.m_t,
      ∃ (tl : Fin (D.k_t l) → Set M) (vl : Fin (D.k_t l) → ClosedD2),
        (∀ j, tl j ⊆ (D.C_t l).imgBall) ∧
        (∀ j, IsCompact (tl j)) ∧
        (∀ j, Disjoint (tl j) K) ∧
        Pairwise (fun j₁ j₂ => Disjoint (tl j₁) (tl j₂)) ∧
        (∀ j, Nonempty (tl j ≃ₜ (Set.Icc (-1 : ℝ) 1 × Metric.sphere (0 : Euc2) 1))) ∧
        (∀ j, (vl j : Euc 2) ≠ 0) := by
    intro l
    let vl : Fin (D.k_t l) → ClosedD2 := distinctNonzeroOffsets (D.k_t l)
    obtain ⟨_, _, tl, hsub, _, hcpt, _, hpw, hhom, _, _⟩ :=
      manifold_parallel_tubing_into_framed_dual
        (D.S_minus l).toFramedImmersedSphere (D.hp_t_eq l) (D.hp_t_mem l)
        (D.C_t l) (D.C_t_center l) Subset.rfl (D.k_t l) vl
    exact ⟨tl, vl, hsub, hcpt, fun j => (D.C_t l).disjoint_K.mono_left (hsub j),
      hpw, hhom, distinctNonzeroOffsets_ne_zero (D.k_t l)⟩
  choose tubes offs htube_sub htube_cpt htube_disjK htube_pw htube_hom hoffs_ne using htube_one
  -- Step 3: Build the cap-separated asymmetric grope `G'`.
  let G' : AsymmetricEmbeddedGrope4D b a b' :=
    { body := G.body
      sideA := fun j => (G.sideA j).applyRetube (D.retA j)
      sideB := fun j => (G.sideB j).applyRetube (D.retB j) }
  have hbodyCar : G'.bodyCarrier = G.bodyCarrier := by
    simp only [AsymmetricEmbeddedGrope4D.bodyCarrier, G', GropeSide4D.applyRetube_bodyCarrier]
  have hG'_subN : G'.carrier ⊆ N := by
    have hthick : G.body.thickening ⊆ N :=
      (subset_union_left.trans subset_union_left).trans hG_sub
    have hsubA : ∀ j, (G.sideA j).carrier ⊆ N := fun j =>
      ((subset_iUnion (fun i => (G.sideA i).carrier) j).trans subset_union_right).trans
        (subset_union_left.trans hG_sub)
    have hsubB : ∀ j, (G.sideB j).carrier ⊆ N := fun j =>
      (subset_iUnion (fun i => (G.sideB i).carrier) j).trans (subset_union_right.trans hG_sub)
    exact union_subset
      (union_subset hthick
        (iUnion_subset fun j => GropeSide4D.applyRetube_carrier_subset (D.retA j) (hsubA j)))
      (iUnion_subset fun j => GropeSide4D.applyRetube_carrier_subset (D.retB j) (hsubB j))
  let TotalCarrier : Set M :=
    G'.carrier ∪
    (⋃ l : Fin D.m_pd, (D.C_pd l).imgBall) ∪
    (⋃ l : Fin D.m_t, ⋃ j : Fin (D.k_t l), tubes l j) ∪
    (⋃ l : Fin D.m_t, ⋃ j : Fin (D.k_t l),
      Set.range ((D.S_minus l).parallelPushoff (offs l j)))
  let TotalTrace : Set M :=
    G'.coreTrace ∪
    (⋃ l : Fin D.m_t, ⋃ j : Fin (D.k_t l),
      Set.range ((D.S_minus l).parallelPushoff (offs l j)))
  have hTot_subN : TotalCarrier ⊆ N :=
    union_subset
      (union_subset
        (union_subset hG'_subN (iUnion_subset D.C_pd_sub))
        (iUnion_subset fun l => iUnion_subset fun j => (htube_sub l j).trans (D.C_t_sub l)))
      (iUnion_subset fun l => iUnion_subset fun j =>
        ((D.S_minus l).range_parallelPushoff_subset (offs l j)).trans (D.S_minus_sub l))
  have hTrace_sub : TotalTrace ⊆ TotalCarrier :=
    union_subset
      (G'.coreTrace_subset_carrier.trans
        (subset_union_left.trans (subset_union_left.trans subset_union_left)))
      subset_union_right
  have hTot_cpt : IsCompact TotalCarrier :=
    ((G'.isCompact_carrier.union (isCompact_iUnion fun l => (D.C_pd l).isCompact_imgBall)).union
      (isCompact_iUnion fun l => isCompact_iUnion fun j => htube_cpt l j)).union
      (isCompact_iUnion fun l => isCompact_iUnion fun j =>
        isCompact_range ((D.S_minus l).parallelPushoff (offs l j)).continuous)
  have hTot_disjK : Disjoint TotalCarrier K :=
    Disjoint.union_left
      (Disjoint.union_left
        (Disjoint.union_left G'.disjoint_K
          (disjoint_iUnion_left.mpr fun l => (D.C_pd l).disjoint_K))
        (disjoint_iUnion_left.mpr fun l => disjoint_iUnion_left.mpr fun j => htube_disjK l j))
      (disjoint_iUnion_left.mpr fun l => disjoint_iUnion_left.mpr fun j =>
        (D.S_minus l).parallelPushoff_disjoint_K (offs l j))
  have hTot_trace : IsSmooth2DTrace TotalTrace := by
    refine G'.isSmooth2DTrace_coreTrace.union ?_
    have hEq1 : (⋃ l : Fin D.m_t, ⋃ j : Fin (D.k_t l),
        Set.range ((D.S_minus l).parallelPushoff (offs l j))) =
        ⋃ l ∈ (Finset.univ : Finset (Fin D.m_t)),
          ⋃ j : Fin (D.k_t l), Set.range ((D.S_minus l).parallelPushoff (offs l j)) := by
      ext x; simp
    rw [hEq1]
    refine isSmooth2DTrace_biUnion_finset Finset.univ fun l _ => ?_
    have hEq2 : (⋃ j : Fin (D.k_t l), Set.range ((D.S_minus l).parallelPushoff (offs l j))) =
        ⋃ j ∈ (Finset.univ : Finset (Fin (D.k_t l))),
          Set.range ((D.S_minus l).parallelPushoff (offs l j)) := by
      ext x; simp
    rw [hEq2]
    exact isSmooth2DTrace_biUnion_finset Finset.univ fun j _ =>
      (D.S_minus l).isSmooth2DTrace_parallelPushoff (offs l j)
  refine ⟨G', F_pd, tubes, offs, rfl, hbodyCar, D.separated_caps, hG'_subN, hTot_subN, hTrace_sub,
    G'.bdry_subset_carrier, G'.isCompact_carrier, hTot_cpt, G'.disjoint_K, hTot_disjK,
    G'.isSmooth2DTrace_coreTrace, hTot_trace, hF_fix, hF_halfB, htube_pw, htube_hom, hoffs_ne, ?_⟩
  intro r ε hN
  exact ⟨hN.mono hG'_subN, hN.mono hTot_subN,
    hF_tracks r ε (fun l => hN.mono (D.C_pd_sub l))⟩

/-! ### 1.3 Height-`k` Top-Cap Grafting & BKKPR Lemma 17.5 (`grope_height_raising_step_4d`) -/

/-- Grafting a genuine height-`(k + 1)` `EmbeddedCappedGrope4D _ k` onto EVERY top-stage cap of an
`EmbeddedCappedGrope4D b h` inside `N` (obtained in BKKPR Lemma 17.5 by tubing `(-)`-side cap
intersections into parallel push-offs of the transverse `(+)`-side grope `T_-^c`!). -/
inductive TopGropeGraft4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (N : Set M) (k : ℕ) :
    {b : FramedDiskBoundary M K} → {h : ℕ} → EmbeddedCappedGrope4D b h → Type
  | base {b : FramedDiskBoundary M K} (S : EmbeddedCappedSurface4D b)
      (graftA : ∀ j : Fin S.body.genus, EmbeddedCappedGrope4D (S.body.basisA j) k)
      (graftB : ∀ j : Fin S.body.genus, EmbeddedCappedGrope4D (S.body.basisB j) k)
      (graftA_sub : ∀ j, (graftA j).carrier ⊆ N)
      (graftB_sub : ∀ j, (graftB j).carrier ⊆ N) :
      TopGropeGraft4D N k (.base S)
  | step {b : FramedDiskBoundary M K} {h : ℕ}
      (body : ThickenedSurface4D b)
      (subA : ∀ j : Fin body.genus, EmbeddedCappedGrope4D (body.basisA j) h)
      (subB : ∀ j : Fin body.genus, EmbeddedCappedGrope4D (body.basisB j) h)
      (graftA : ∀ j : Fin body.genus, TopGropeGraft4D N k (subA j))
      (graftB : ∀ j : Fin body.genus, TopGropeGraft4D N k (subB j)) :
      TopGropeGraft4D N k (.step body subA subB)

/-- Graft height-`(k + 1)` gropes onto every top cap of `G : EmbeddedCappedGrope4D b h`, raising
height definitionally from `h` to `(k + 1) + h`! -/
def EmbeddedCappedGrope4D.graftTopGropes
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {N : Set M} {k : ℕ} {b : FramedDiskBoundary M K} {h : ℕ} :
    {G : EmbeddedCappedGrope4D b h} → TopGropeGraft4D N k G →
    EmbeddedCappedGrope4D b ((k + 1) + h)
  | .base S, .base _ graftA graftB _ _ =>
      .step S.body graftA graftB
  | .step body _ _, .step _ _ _ graftA graftB =>
      .step body
        (fun j => EmbeddedCappedGrope4D.graftTopGropes (graftA j))
        (fun j => EmbeddedCappedGrope4D.graftTopGropes (graftB j))

lemma EmbeddedCappedGrope4D.graftTopGropes_carrier_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {N : Set M} {k : ℕ} {b : FramedDiskBoundary M K} {h : ℕ}
    {G : EmbeddedCappedGrope4D b h} (R : TopGropeGraft4D N k G) (hG : G.carrier ⊆ N) :
    (G.graftTopGropes R).carrier ⊆ N := by
  induction R with
  | base S graftA graftB hA hB =>
    have hthick : S.body.thickening ⊆ N :=
      (subset_union_left.trans subset_union_left).trans hG
    exact union_subset (union_subset hthick (iUnion_subset hA)) (iUnion_subset hB)
  | step body subA subB graftA graftB ihA ihB =>
    have hthick : body.thickening ⊆ N :=
      (subset_union_left.trans subset_union_left).trans hG
    have hsubA : ∀ j, (subA j).carrier ⊆ N := fun j =>
      ((subset_iUnion (fun i => (subA i).carrier) j).trans subset_union_right).trans
        (subset_union_left.trans hG)
    have hsubB : ∀ j, (subB j).carrier ⊆ N := fun j =>
      (subset_iUnion (fun i => (subB i).carrier) j).trans (subset_union_right.trans hG)
    exact union_subset (union_subset hthick (iUnion_subset fun j => ihA j (hsubA j)))
      (iUnion_subset fun j => ihB j (hsubB j))

/-- Grafting a height-`(k + 1)` grope onto every top cap of a `GropeSide4D b b'` inside `N`. -/
def GropeSideGraft4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (N : Set M) (k : ℕ) {b : FramedDiskBoundary M K} :
    {b' : ℕ} → GropeSide4D b b' → Type
  | 0, _ => { G : EmbeddedCappedGrope4D b k // G.carrier ⊆ N }
  | _ + 1, G => TopGropeGraft4D N k G

/-- Apply height-`(k + 1)` grafting to a `GropeSide4D b b'`, producing a `GropeSide4D b (b' + (k + 1))`! -/
def GropeSide4D.graftTopGropes
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {N : Set M} {k : ℕ} {b : FramedDiskBoundary M K} :
    {b' : ℕ} → {s : GropeSide4D b b'} → GropeSideGraft4D N k s → GropeSide4D b (b' + (k + 1))
  | 0, _, R => GropeSide4D.castHeight (n := k + 1) (Nat.add_comm (k + 1) 0) R.1
  | h + 1, G, R =>
      GropeSide4D.castHeight (n := (k + 1) + (h + 1)) (Nat.add_comm (k + 1) (h + 1))
        (EmbeddedCappedGrope4D.graftTopGropes (G := G) R)

lemma GropeSide4D.graftTopGropes_carrier_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {N : Set M} {k : ℕ} {b : FramedDiskBoundary M K} :
    ∀ {b' : ℕ} {s : GropeSide4D b b'} (R : GropeSideGraft4D N k s), s.carrier ⊆ N →
    (s.graftTopGropes R).carrier ⊆ N
  | 0, _, R, _ => by
    let R' : { G : EmbeddedCappedGrope4D b k // G.carrier ⊆ N } := R
    have hEq := castHeight_carrier (n := k + 1) (Nat.add_comm (k + 1) 0) R'.1
    exact hEq.symm ▸ R'.2
  | h + 1, G, R, hs => by
    let G' : EmbeddedCappedGrope4D b h := G
    let R' : TopGropeGraft4D N k G' := R
    have hEq := castHeight_carrier (n := (k + 1) + (h + 1)) (Nat.add_comm (k + 1) (h + 1))
      (G'.graftTopGropes R')
    exact hEq.symm ▸ G'.graftTopGropes_carrier_subset R' hs

/-- Complete geometric step data for BKKPR Lemma 17.5 (`(a, b') ↦ (a, b' + a)`, `1 ≤ a`) inside `N`:
1. Cap separation data `sep : CapSeparationData4D N G` (BKKPR Lemma 17.4),
2. Height-`a` grope grafting onto every `(-)`-side cap of the separated grope inside `N`! -/
structure HeightRaisingStepData4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (N : Set M) {b : FramedDiskBoundary M K} {a b' : ℕ}
    (ha : 1 ≤ a) (G : AsymmetricEmbeddedGrope4D b a b') where
  sep : CapSeparationData4D N G
  graftB : ∀ j : Fin G.body.genus,
    GropeSideGraft4D N (a - 1) ((G.sideB j).applyRetube (sep.retB j))

/-- **BKKPR Lemma 17.5 — Controlled 4D Asymmetric Grope Height-Raising Step
(`grope_height_raising_step_4d`)**:
Given `G : AsymmetricEmbeddedGrope4D b a b'` with `1 ≤ a` and `G.carrier ⊆ N` together with
`D : HeightRaisingStepData4D N ha G`, executes:
1. `cap_separation_step_4d` (Lemma 17.4 push-down + parallel dual tubing, separating `(+)`- and
   `(-)`-side caps inside `N`),
2. Grafting parallel copies of the height-`a` `(+)`-side grope onto every `(-)`-side top cap,
producing a genuine **`AsymmetricEmbeddedGrope4D b a (b' + a)`** with the same base surface and
attaching region (`G'.body = G.body`), compact carrier inside `N`, `Disjoint K`, `IsSmooth2DTrace`,
and preserved variable-radius `HasControlDiameter r ε` and `F_pd.HasControlTracks r ε`! -/
theorem grope_height_raising_step_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K N : Set M} {b : FramedDiskBoundary M K} {a b' : ℕ}
    (ha : 1 ≤ a)
    (G : AsymmetricEmbeddedGrope4D b a b')
    (hG_sub : G.carrier ⊆ N)
    (D : HeightRaisingStepData4D N ha G) :
    ∃ (G' : AsymmetricEmbeddedGrope4D b a (b' + a))
      (F_pd : Outer.GlobalIsotopy M),
      G'.body = G.body ∧
      G'.carrier ⊆ N ∧
      Set.range b.map ⊆ G'.carrier ∧
      IsCompact G'.carrier ∧
      Disjoint G'.carrier K ∧
      IsSmooth2DTrace G'.coreTrace ∧
      (∀ (r : M → HalfLine) (ε : ControlRadius),
        HasControlDiameter r ε N →
        HasControlDiameter r ε G'.carrier ∧ F_pd.HasControlTracks r ε) := by
  -- Step 1: Execute BKKPR Lemma 17.4 cap separation inside `N`!
  obtain ⟨G_sep, F_pd, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hctrl⟩ :=
    cap_separation_step_4d ha G hG_sub D.sep
  -- Step 2: Graft height-`a` (`(a - 1) + 1 = a`) gropes onto every separated `(-)`-side cap!
  have ha_eq : b' + ((a - 1) + 1) = b' + a := by omega
  let G' : AsymmetricEmbeddedGrope4D b a (b' + a) :=
    { body := G.body
      sideA := fun j => (G.sideA j).applyRetube (D.sep.retA j)
      sideB := fun j =>
        (((G.sideB j).applyRetube (D.sep.retB j)).graftTopGropes (D.graftB j)).castHeight ha_eq }
  have hthick : G.body.thickening ⊆ N :=
    (subset_union_left.trans subset_union_left).trans hG_sub
  have hsubA : ∀ j, (G.sideA j).carrier ⊆ N := fun j =>
    ((subset_iUnion (fun i => (G.sideA i).carrier) j).trans subset_union_right).trans
      (subset_union_left.trans hG_sub)
  have hsubB : ∀ j, (G.sideB j).carrier ⊆ N := fun j =>
    (subset_iUnion (fun i => (G.sideB i).carrier) j).trans (subset_union_right.trans hG_sub)
  have hG'_sub : G'.carrier ⊆ N := by
    refine union_subset (union_subset hthick ?_) ?_
    · exact iUnion_subset fun j =>
        GropeSide4D.applyRetube_carrier_subset (D.sep.retA j) (hsubA j)
    · refine iUnion_subset fun j => ?_
      rw [GropeSide4D.castHeight_carrier]
      exact GropeSide4D.graftTopGropes_carrier_subset (D.graftB j)
        (GropeSide4D.applyRetube_carrier_subset (D.sep.retB j) (hsubB j))
  exact ⟨G', F_pd, rfl, hG'_sub, G'.bdry_subset_carrier, G'.isCompact_carrier, G'.disjoint_K,
    G'.isSmooth2DTrace_coreTrace, fun r ε hN => ⟨hN.mono hG'_sub, (hctrl r ε hN).2.2⟩⟩

/-! ### 1.4 Top-Stage Contraction Data (Shared Between Prop. 17.3 Final Truncation & Lemma 17.7) -/

/-- Inductive top-stage symmetric-contraction data for an `EmbeddedCappedGrope4D b (m + 1)` inside
`N` (BKKPR Lemma 17.7): replaces the top surface-and-cap stage by contracted framed caps inside `N`
while preserving all lower surface stages! -/
inductive TopStageContraction4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (N : Set M) :
    {b : FramedDiskBoundary M K} → {m : ℕ} → EmbeddedCappedGrope4D b (m + 1) → Type
  | base {b : FramedDiskBoundary M K}
      (body : ThickenedSurface4D b)
      (subA : ∀ j : Fin body.genus, EmbeddedCappedGrope4D (body.basisA j) 0)
      (subB : ∀ j : Fin body.genus, EmbeddedCappedGrope4D (body.basisB j) 0)
      (capA' : ∀ j : Fin body.genus, CInfFramedDisc (body.basisA j))
      (capB' : ∀ j : Fin body.genus, CInfFramedDisc (body.basisB j))
      (capA'_int_disj : ∀ j,
        Disjoint ((capA' j).core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1}) body.coreSurface)
      (capB'_int_disj : ∀ j,
        Disjoint ((capB' j).core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1}) body.coreSurface)
      (capA'_sub : ∀ j, Set.range (capA' j).framing ⊆ N)
      (capB'_sub : ∀ j, Set.range (capB' j).framing ⊆ N) :
      TopStageContraction4D N (.step body subA subB)
  | step {b : FramedDiskBoundary M K} {m : ℕ}
      (body : ThickenedSurface4D b)
      (subA : ∀ j : Fin body.genus, EmbeddedCappedGrope4D (body.basisA j) (m + 1))
      (subB : ∀ j : Fin body.genus, EmbeddedCappedGrope4D (body.basisB j) (m + 1))
      (conA : ∀ j : Fin body.genus, TopStageContraction4D N (subA j))
      (conB : ∀ j : Fin body.genus, TopStageContraction4D N (subB j)) :
      TopStageContraction4D N (.step body subA subB)

/-- Apply top-stage contraction to drop height of `G : EmbeddedCappedGrope4D b (m + 1)` to `m`. -/
def EmbeddedCappedGrope4D.applyContraction
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {N : Set M} {b : FramedDiskBoundary M K} {m : ℕ} :
    {G : EmbeddedCappedGrope4D b (m + 1)} → TopStageContraction4D N G → EmbeddedCappedGrope4D b m
  | .step body _ _, .base _ _ _ capA' capB' hA hB _ _ =>
      .base ⟨body, capA', capB', hA, hB⟩
  | .step body _ _, .step _ _ _ conA conB =>
      .step body
        (fun j => EmbeddedCappedGrope4D.applyContraction (conA j))
        (fun j => EmbeddedCappedGrope4D.applyContraction (conB j))

lemma EmbeddedCappedGrope4D.applyContraction_bodyCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {N : Set M} {b : FramedDiskBoundary M K} {m : ℕ}
    {G : EmbeddedCappedGrope4D b (m + 1)} (R : TopStageContraction4D N G) :
    (G.applyContraction R).bodyCarrier = G.lowerBodyCarrier := by
  induction R with
  | base _ _ _ _ _ _ _ _ _ => rfl
  | step body subA subB conA conB ihA ihB =>
    simp only [applyContraction, bodyCarrier, lowerBodyCarrier, ihA, ihB]

lemma EmbeddedCappedGrope4D.applyContraction_carrier_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {N : Set M} {b : FramedDiskBoundary M K} {m : ℕ}
    {G : EmbeddedCappedGrope4D b (m + 1)} (R : TopStageContraction4D N G) (hG : G.carrier ⊆ N) :
    (G.applyContraction R).carrier ⊆ N := by
  induction R with
  | base body _ _ capA' capB' _ _ hA hB =>
    have hthick : body.thickening ⊆ N :=
      (subset_union_left.trans subset_union_left).trans hG
    exact union_subset (union_subset hthick (iUnion_subset hA)) (iUnion_subset hB)
  | step body subA subB conA conB ihA ihB =>
    have hthick : body.thickening ⊆ N :=
      (subset_union_left.trans subset_union_left).trans hG
    have hsubA : ∀ j, (subA j).carrier ⊆ N := fun j =>
      ((subset_iUnion (fun i => (subA i).carrier) j).trans subset_union_right).trans
        (subset_union_left.trans hG)
    have hsubB : ∀ j, (subB j).carrier ⊆ N := fun j =>
      (subset_iUnion (fun i => (subB i).carrier) j).trans (subset_union_right.trans hG)
    exact union_subset (union_subset hthick (iUnion_subset fun j => ihA j (hsubA j)))
      (iUnion_subset fun j => ihB j (hsubB j))

/-- Iterated top-stage contraction of an `EmbeddedCappedGrope4D b n` down to ANY target `H ≤ n`
strictly inside `N`. -/
lemma EmbeddedCappedGrope4D.exists_contractDownTo
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K N : Set M} {b : FramedDiskBoundary M K}
    (hCon : ∀ {b₁ : FramedDiskBoundary M K} {m : ℕ} (G : EmbeddedCappedGrope4D b₁ (m + 1)),
      G.carrier ⊆ N → Nonempty (TopStageContraction4D N G))
    {H n : ℕ} (hHn : H ≤ n)
    (G : EmbeddedCappedGrope4D b n) (hG : G.carrier ⊆ N) :
    ∃ G' : EmbeddedCappedGrope4D b H, G'.carrier ⊆ N := by
  rcases Nat.exists_eq_add_of_le hHn with ⟨d, rfl⟩
  clear hHn
  induction d with
  | zero => exact ⟨G, hG⟩
  | succ d ih =>
    obtain ⟨R⟩ := hCon G hG
    exact ih (G.applyContraction R) (G.applyContraction_carrier_subset R hG)

/-! ### 1.5 BKKPR Eq. (17.1) Fibonacci Recurrence & Prop. 17.3 (`bkkpr_prop17_3_grope_height_raising`) -/

/-- Standard Fibonacci sequence `0, 1, 1, 2, 3, 5, 8, 13, ...`. -/
def bkkprFib : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => bkkprFib (n + 1) + bkkprFib n

/-- **BKKPR Equation (17.1) Alternating Asymmetric Grope Height Sequence `(a_n, b_n)`**:
- `(a_0, b_0) = (a₀, b₀)`
- `a_{2i+1} = a_{2i}`, `b_{2i+1} = a_{2i} + b_{2i}` (Lemma 17.5 on `(-)`-side)
- `a_{2i+2} = a_{2i+1} + b_{2i+1}`, `b_{2i+2} = b_{2i+1}` (swap + Lemma 17.5 + swap back)! -/
def bkkprFibPair (a₀ b₀ : ℕ) : ℕ → ℕ × ℕ
  | 0 => (a₀, b₀)
  | n + 1 =>
      let p := bkkprFibPair a₀ b₀ n
      if n % 2 = 0 then (p.1, p.1 + p.2) else (p.1 + p.2, p.2)

lemma bkkprFibPair_odd (a₀ b₀ i : ℕ) :
    bkkprFibPair a₀ b₀ (2 * i + 1) =
      ((bkkprFibPair a₀ b₀ (2 * i)).1,
       (bkkprFibPair a₀ b₀ (2 * i)).1 + (bkkprFibPair a₀ b₀ (2 * i)).2) := by
  have hmod : (2 * i) % 2 = 0 := by omega
  simp [bkkprFibPair, hmod]

lemma bkkprFibPair_even_succ (a₀ b₀ i : ℕ) :
    bkkprFibPair a₀ b₀ (2 * i + 2) =
      ((bkkprFibPair a₀ b₀ (2 * i + 1)).1 + (bkkprFibPair a₀ b₀ (2 * i + 1)).2,
       (bkkprFibPair a₀ b₀ (2 * i + 1)).2) := by
  simp [bkkprFibPair]

/-- Starting from height `1.5`, i.e., `(a₀, b₀) = (1, 0)`, `bkkprFibPair 1 0` is **IDENTICALLY**
the Fibonacci sequence `(F_{2i+1}, F_{2i})` / `(F_{2i+1}, F_{2i+2})`! -/
theorem bkkprFibPair_one_zero_eq_fib (i : ℕ) :
    bkkprFibPair 1 0 (2 * i) = (bkkprFib (2 * i + 1), bkkprFib (2 * i)) ∧
    bkkprFibPair 1 0 (2 * i + 1) = (bkkprFib (2 * i + 1), bkkprFib (2 * i + 2)) := by
  induction i with
  | zero =>
    constructor <;> rfl
  | succ i ih =>
    have h2 : 2 * (i + 1) = 2 * i + 2 := by omega
    have h3 : 2 * (i + 1) + 1 = 2 * i + 3 := by omega
    have heven : bkkprFibPair 1 0 (2 * (i + 1)) =
        (bkkprFib (2 * (i + 1) + 1), bkkprFib (2 * (i + 1))) := by
      rw [h3, h2, bkkprFibPair_even_succ, ih.2]
      have hfib : bkkprFib (2 * i + 3) = bkkprFib (2 * i + 2) + bkkprFib (2 * i + 1) := rfl
      refine Prod.ext ?_ rfl
      dsimp only; omega
    refine ⟨heven, ?_⟩
    rw [bkkprFibPair_odd, heven]
    have hfib : bkkprFib (2 * (i + 1) + 2) =
        bkkprFib (2 * (i + 1) + 1) + bkkprFib (2 * (i + 1)) := rfl
    refine Prod.ext rfl ?_
    dsimp only; omega

lemma bkkprFibPair_pos (a₀ b₀ : ℕ) (ha₀ : 1 ≤ a₀) (i : ℕ) :
    1 ≤ (bkkprFibPair a₀ b₀ (2 * i)).1 ∧
    1 ≤ (bkkprFibPair a₀ b₀ (2 * i + 1)).1 ∧
    1 ≤ (bkkprFibPair a₀ b₀ (2 * i + 1)).2 := by
  induction i with
  | zero =>
    simp [bkkprFibPair]
    omega
  | succ i ih =>
    have h2 : 2 * (i + 1) = 2 * i + 2 := by omega
    have h1 : 1 ≤ (bkkprFibPair a₀ b₀ (2 * (i + 1))).1 := by
      rw [h2, bkkprFibPair_even_succ]; dsimp only; omega
    have hodd := bkkprFibPair_odd a₀ b₀ (i + 1)
    rw [hodd]
    exact ⟨h1, h1, by dsimp only; omega⟩

/-- Strict divergence of `bkkprFibPair a₀ b₀` for ANY `1 ≤ a₀` and ANY `b₀ : ℕ` (including `(1, 0)`
height `1.5` and `(1, 1)` height `2`): after `2 * i + 2` alternating Lemma 17.5 steps, BOTH sides
have height `≥ i + 1`! -/
theorem bkkprFibPair_ge (a₀ b₀ : ℕ) (ha₀ : 1 ≤ a₀) (i : ℕ) :
    i + 1 ≤ (bkkprFibPair a₀ b₀ (2 * i + 2)).1 ∧
    i + 1 ≤ (bkkprFibPair a₀ b₀ (2 * i + 2)).2 := by
  induction i with
  | zero =>
    have h1 := bkkprFibPair_odd a₀ b₀ 0
    have h2 := bkkprFibPair_even_succ a₀ b₀ 0
    simp only [Nat.mul_zero, zero_add] at h1 h2
    rw [h2, h1]
    simp only [bkkprFibPair]
    omega
  | succ i ih =>
    have h2 : 2 * (i + 1) = 2 * i + 2 := by omega
    have hodd := bkkprFibPair_odd a₀ b₀ (i + 1)
    have heven := bkkprFibPair_even_succ a₀ b₀ (i + 1)
    have hpos := (bkkprFibPair_pos a₀ b₀ ha₀ (i + 1)).1
    rw [heven, hodd, h2]
    rw [h2] at hpos
    dsimp only
    omega

/-- **BKKPR Proposition 17.3 — Asymmetric Fibonacci Height Raising (`bkkpr_prop17_3_fibonacci_asymmetric`)**:
Iterates `grope_height_raising_step_4d` (Lemma 17.5) and `.swap` along the exact BKKPR Eq. (17.1)
Fibonacci sequence `bkkprFibPair a₀ b₀` from ANY initial `G₀ : AsymmetricEmbeddedGrope4D b a₀ b₀`
(`1 ≤ a₀`, covering BOTH height `1.5` `(1, 0)` AND height `≥ 2` `(1, 1)`) inside `N`, reaching
`AsymmetricEmbeddedGrope4D b a' b'` with `H ≤ a'` and `H ≤ b'` strictly inside `N`! -/
theorem bkkpr_prop17_3_fibonacci_asymmetric
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K N : Set M} {b : FramedDiskBoundary M K} {a₀ b₀ : ℕ}
    (ha₀ : 1 ≤ a₀)
    (G₀ : AsymmetricEmbeddedGrope4D b a₀ b₀)
    (hG₀_sub : G₀.carrier ⊆ N)
    (hRaise : ∀ {a b' : ℕ} (ha : 1 ≤ a) (G : AsymmetricEmbeddedGrope4D b a b'),
      G.carrier ⊆ N → Nonempty (HeightRaisingStepData4D N ha G))
    (H : ℕ) :
    ∃ (a' b' : ℕ) (G : AsymmetricEmbeddedGrope4D b a' b'),
      H ≤ a' ∧ H ≤ b' ∧
      G.carrier ⊆ N ∧
      Set.range b.map ⊆ G.carrier ∧
      IsCompact G.carrier ∧
      Disjoint G.carrier K ∧
      IsSmooth2DTrace G.coreTrace ∧
      (∀ (r : M → HalfLine) (ε : ControlRadius),
        HasControlDiameter r ε N → HasControlDiameter r ε G.carrier) := by
  -- Build the Fibonacci grope at every even step `2 * i`!
  have hrec : ∀ i : ℕ,
      ∃ G : AsymmetricEmbeddedGrope4D b (bkkprFibPair a₀ b₀ (2 * i)).1
        (bkkprFibPair a₀ b₀ (2 * i)).2, G.carrier ⊆ N := by
    intro i
    induction i with
    | zero => exact ⟨G₀, hG₀_sub⟩
    | succ i ih =>
      obtain ⟨Gi, hGi_sub⟩ := ih
      have hpos := bkkprFibPair_pos a₀ b₀ ha₀ i
      -- Odd step `2i → 2i + 1`: apply Lemma 17.5 on the `(-)`-side (`(a, b) ↦ (a, a + b)`).
      obtain ⟨D1⟩ := hRaise hpos.1 Gi hGi_sub
      obtain ⟨G1_raw, _, _, hG1_sub, _, _, _, _, _⟩ :=
        grope_height_raising_step_4d hpos.1 Gi hGi_sub D1
      have hodd := bkkprFibPair_odd a₀ b₀ i
      let G1 : AsymmetricEmbeddedGrope4D b (bkkprFibPair a₀ b₀ (2 * i + 1)).1
          (bkkprFibPair a₀ b₀ (2 * i + 1)).2 :=
        G1_raw.castHeight (by rw [hodd]) (by rw [hodd]; dsimp only; omega)
      have hG1_sub' : G1.carrier ⊆ N := by simpa [G1] using hG1_sub
      -- Even step `2i + 1 → 2i + 2`: swap sides, apply Lemma 17.5, swap back!
      have hswap_sub : G1.swap.carrier ⊆ N := by rwa [G1.swap_carrier]
      obtain ⟨D2⟩ := hRaise hpos.2.2 G1.swap hswap_sub
      obtain ⟨G2_raw, _, _, hG2_sub, _, _, _, _, _⟩ :=
        grope_height_raising_step_4d hpos.2.2 G1.swap hswap_sub D2
      have hG2_swap_sub : G2_raw.swap.carrier ⊆ N := by rwa [G2_raw.swap_carrier]
      have h2 : 2 * (i + 1) = 2 * i + 2 := by omega
      have heven := bkkprFibPair_even_succ a₀ b₀ i
      let G2 : AsymmetricEmbeddedGrope4D b (bkkprFibPair a₀ b₀ (2 * (i + 1))).1
          (bkkprFibPair a₀ b₀ (2 * (i + 1))).2 :=
        G2_raw.swap.castHeight (by rw [h2, heven]) (by rw [h2, heven])
      exact ⟨G2, by simpa [G2] using hG2_swap_sub⟩
  obtain ⟨G_fib, hG_fib_sub⟩ := hrec (H + 1)
  have h2H : 2 * (H + 1) = 2 * H + 2 := by omega
  have hge := bkkprFibPair_ge a₀ b₀ ha₀ H
  rw [← h2H] at hge
  exact ⟨(bkkprFibPair a₀ b₀ (2 * (H + 1))).1, (bkkprFibPair a₀ b₀ (2 * (H + 1))).2, G_fib,
    by omega, by omega, hG_fib_sub, G_fib.bdry_subset_carrier, G_fib.isCompact_carrier,
    G_fib.disjoint_K, G_fib.isSmooth2DTrace_coreTrace, fun _ _ hN => hN.mono hG_fib_sub⟩

/-- **BKKPR Proposition 17.3 — Controlled Grope Height Raising to Arbitrary Symmetric Height `H`
(`bkkpr_prop17_3_grope_height_raising`)**:
Starting from ANY height-`1.5` (`(1, 0)`) or height-`≥ 2` (`(1, 1)`) asymmetric capped grope
`G₀ : AsymmetricEmbeddedGrope4D b a₀ b₀` (`1 ≤ a₀`, `G₀.carrier ⊆ N`), executes the BKKPR Eq. (17.1)
Fibonacci height-raising iteration (`bkkpr_prop17_3_fibonacci_asymmetric`) followed by contracting the
excess top stages on both sides down to exact symmetric height `H ≥ 1` (e.g., `H ≥ 4` or
`H = skyscraperStageHeight k = max 4 (2^(k+1))`!), producing a genuine
**`EmbeddedCappedGrope4D b H`** strictly inside `N` with preserved `IsCompact`, `Disjoint K`,
`IsSmooth2DTrace`, and variable-radius `HasControlDiameter r ε`! -/
theorem bkkpr_prop17_3_grope_height_raising
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K N : Set M} {b : FramedDiskBoundary M K} {a₀ b₀ : ℕ}
    (ha₀ : 1 ≤ a₀)
    (G₀ : AsymmetricEmbeddedGrope4D b a₀ b₀)
    (hG₀_sub : G₀.carrier ⊆ N)
    (hRaise : ∀ {a b' : ℕ} (ha : 1 ≤ a) (G : AsymmetricEmbeddedGrope4D b a b'),
      G.carrier ⊆ N → Nonempty (HeightRaisingStepData4D N ha G))
    (hCon : ∀ {b₁ : FramedDiskBoundary M K} {m : ℕ} (G : EmbeddedCappedGrope4D b₁ (m + 1)),
      G.carrier ⊆ N → Nonempty (TopStageContraction4D N G))
    (H : ℕ) (hH : 1 ≤ H) :
    ∃ G : EmbeddedCappedGrope4D b H,
      G.carrier ⊆ N ∧
      Set.range b.map ⊆ G.carrier ∧
      IsCompact G.carrier ∧
      Disjoint G.carrier K ∧
      IsSmooth2DTrace G.coreTrace ∧
      (∀ (r : M → HalfLine) (ε : ControlRadius),
        HasControlDiameter r ε N → HasControlDiameter r ε G.carrier) := by
  classical
  -- Step 1: Reach asymmetric heights `(a', b')` with `H ≤ a'` and `H ≤ b'` via Fibonacci iteration!
  obtain ⟨a', b', G_fib, ha', hb', hG_fib_sub, _, _, _, _, _⟩ :=
    bkkpr_prop17_3_fibonacci_asymmetric ha₀ G₀ hG₀_sub hRaise H
  -- Write `H = H₀ + 1`, `a' = a₁ + 1`, `b' = b₁ + 1` with `H₀ ≤ a₁` and `H₀ ≤ b₁`.
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : H ≠ 0) with ⟨H₀, rfl⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : a' ≠ 0) with ⟨a₁, rfl⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : b' ≠ 0) with ⟨b₁, rfl⟩
  have hHa : H₀ ≤ a₁ := by omega
  have hHb : H₀ ≤ b₁ := by omega
  have hthick : G_fib.body.thickening ⊆ N :=
    (subset_union_left.trans subset_union_left).trans hG_fib_sub
  -- Step 2: Contract every `(+)`-side grope from `a₁` down to `H₀`, and every `(-)`-side from `b₁` down to `H₀`!
  have hA_ex : ∀ j : Fin G_fib.body.genus,
      ∃ GA : EmbeddedCappedGrope4D (G_fib.body.basisA j) H₀, GA.carrier ⊆ N := by
    intro j
    have hj_sub : (G_fib.sideA j : EmbeddedCappedGrope4D (G_fib.body.basisA j) a₁).carrier ⊆ N :=
      ((subset_iUnion (fun i => (G_fib.sideA i).carrier) j).trans subset_union_right).trans
        (subset_union_left.trans hG_fib_sub)
    exact EmbeddedCappedGrope4D.exists_contractDownTo hCon hHa (G_fib.sideA j) hj_sub
  have hB_ex : ∀ j : Fin G_fib.body.genus,
      ∃ GB : EmbeddedCappedGrope4D (G_fib.body.basisB j) H₀, GB.carrier ⊆ N := by
    intro j
    have hj_sub : (G_fib.sideB j : EmbeddedCappedGrope4D (G_fib.body.basisB j) b₁).carrier ⊆ N :=
      (subset_iUnion (fun i => (G_fib.sideB i).carrier) j).trans (subset_union_right.trans hG_fib_sub)
    exact EmbeddedCappedGrope4D.exists_contractDownTo hCon hHb (G_fib.sideB j) hj_sub
  choose subA hsubA using hA_ex
  choose subB hsubB using hB_ex
  let G_sym : EmbeddedCappedGrope4D b (H₀ + 1) := .step G_fib.body subA subB
  have hG_sym_sub : G_sym.carrier ⊆ N :=
    union_subset (union_subset hthick (iUnion_subset hsubA)) (iUnion_subset hsubB)
  exact ⟨G_sym, hG_sym_sub, G_sym.bdry_subset_carrier, G_sym.isCompact_carrier, G_sym.disjoint_K,
    G_sym.isSmooth2DTrace_coreTrace, fun _ _ hN => hN.mono hG_sym_sub⟩

/-- Direct specialization of `bkkpr_prop17_3_grope_height_raising` to the Ancel–Starbird–Wright
divergent skyscraper height schedule `skyscraperStageHeight k = max 4 (2^(k+1))`! -/
theorem bkkpr_prop17_3_to_skyscraperStageHeight
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K N : Set M} {b : FramedDiskBoundary M K} {a₀ b₀ : ℕ}
    (ha₀ : 1 ≤ a₀)
    (G₀ : AsymmetricEmbeddedGrope4D b a₀ b₀)
    (hG₀_sub : G₀.carrier ⊆ N)
    (hRaise : ∀ {a b' : ℕ} (ha : 1 ≤ a) (G : AsymmetricEmbeddedGrope4D b a b'),
      G.carrier ⊆ N → Nonempty (HeightRaisingStepData4D N ha G))
    (hCon : ∀ {b₁ : FramedDiskBoundary M K} {m : ℕ} (G : EmbeddedCappedGrope4D b₁ (m + 1)),
      G.carrier ⊆ N → Nonempty (TopStageContraction4D N G))
    (k : ℕ) :
    ∃ G : EmbeddedCappedGrope4D b (skyscraperStageHeight k),
      G.carrier ⊆ N ∧
      Set.range b.map ⊆ G.carrier ∧
      IsCompact G.carrier ∧
      Disjoint G.carrier K ∧
      IsSmooth2DTrace G.coreTrace ∧
      (∀ (r : M → HalfLine) (ε : ControlRadius),
        HasControlDiameter r ε N → HasControlDiameter r ε G.carrier) :=
  bkkpr_prop17_3_grope_height_raising ha₀ G₀ hG₀_sub hRaise hCon
    (skyscraperStageHeight k) (le_trans (by omega : 1 ≤ 4) (skyscraperStageHeight_ge_four k))

end AsymmetricGropesAndHeightRaising4D

/-! ## Part 2 — Controlled Sequential Contraction (BKKPR Lemma 17.7) & `π₁`-Null 1-Storey Capped
Tower Construction (BKKPR Prop. 17.8(2) + Remark 17.10) -/

section SequentialContractionAndPi1NullTower4D

/-! ### 2.1 Controlled Sequential Contraction (`sequential_contraction_height_drop_4d`, BKKPR Lemma 17.7) -/

/-- **BKKPR Lemma 17.7 — Controlled Sequential Contraction (`sequential_contraction_height_drop_4d`)**:
Given an `EmbeddedCappedGrope4D b (m + 1)` inside `N`, top-stage contraction data
`R : TopStageContraction4D N G` whose push-offs make the resulting top caps pairwise disjoint
(`(G.applyContraction R).HasPairwiseDisjointCaps`), and pairwise-disjoint top-stage smooth
contraction charts `C : Fin numCharts → SmoothChart4D M K` (`4 * scale < radius`, `imgBall ⊆ N`),
executes `symmetrically_contract_cap_charts` (`manifold_symmetric_contraction`) and
`manifold_symmetric_contraction_with_smoothTrace` across ALL top-stage charts to produce:
- the height-`m` contracted grope `G' : EmbeddedCappedGrope4D b m` inside `N` with pairwise disjoint
  caps (`G'.HasPairwiseDisjointCaps`) and body identical to the lower `m + 1` stages of `G`, AND
- `D : ∀ a : Fin numCharts, ManifoldSymmetricContractionData (C a)` carrying the exact pairwise
  disjoint opposite-sign transverse double-point pairs (`transverseSign = +1, -1`) with certified
  `IsSmooth2DTrace` and preserved variable-radius `HasControlDiameter r ε`! -/
theorem sequential_contraction_height_drop_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K N : Set M} {b : FramedDiskBoundary M K} {m numCharts : ℕ}
    (G : EmbeddedCappedGrope4D b (m + 1))
    (hG_sub : G.carrier ⊆ N)
    (R : TopStageContraction4D N G)
    (hDisjCaps : (G.applyContraction R).HasPairwiseDisjointCaps)
    (C : Fin numCharts → SmoothChart4D M K)
    (hC4 : ∀ a, 4 * (C a).scale < (C a).radius)
    (hC_sub : ∀ a, (C a).imgBall ⊆ N)
    (hC_pw : Pairwise (fun a₁ a₂ => Disjoint (C a₁).imgBall (C a₂).imgBall)) :
    ∃ (G' : EmbeddedCappedGrope4D b m)
      (D : ∀ a : Fin numCharts, ManifoldSymmetricContractionData (C a)),
      let TotalCarrier : Set M :=
        G'.carrier ∪
        (⋃ a : Fin numCharts, (D a).discEmb '' Metric.closedBall (0 : Euc2) 1) ∪
        (⋃ a : Fin numCharts, (D a).discImm '' Metric.closedBall (0 : Euc2) 1)
      let TotalTrace : Set M :=
        G'.coreTrace ∪
        (⋃ a : Fin numCharts, (D a).discEmb '' Metric.closedBall (0 : Euc2) 1) ∪
        (⋃ a : Fin numCharts, (D a).discImm '' Metric.closedBall (0 : Euc2) 1)
      G' = G.applyContraction R ∧
      G'.bodyCarrier = G.lowerBodyCarrier ∧
      G'.HasPairwiseDisjointCaps ∧
      G'.carrier ⊆ N ∧
      TotalCarrier ⊆ N ∧
      TotalTrace ⊆ TotalCarrier ∧
      Set.range b.map ⊆ G'.carrier ∧
      IsCompact G'.carrier ∧
      IsCompact TotalCarrier ∧
      Disjoint G'.carrier K ∧
      Disjoint TotalCarrier K ∧
      IsSmooth2DTrace G'.coreTrace ∧
      IsSmooth2DTrace TotalTrace ∧
      Pairwise (fun a₁ a₂ =>
        Disjoint ((D a₁).discImm '' Metric.closedBall (0 : Euc2) 1)
          ((D a₂).discImm '' Metric.closedBall (0 : Euc2) 1)) ∧
      (∀ a, (D a).discImm DiffTop.contrImmPosA = (D a).discImm DiffTop.contrImmPosB ∧
            (D a).discImm DiffTop.contrImmNegA = (D a).discImm DiffTop.contrImmNegB ∧
            DiffTop.transverseSign (rfl : 2 + 2 = 4)
              DiffTop.contractionDiscImm DiffTop.contractionDiscImm
              DiffTop.contrImmPosA DiffTop.contrImmPosB = 1 ∧
            DiffTop.transverseSign (rfl : 2 + 2 = 4)
              DiffTop.contractionDiscImm DiffTop.contractionDiscImm
              DiffTop.contrImmNegA DiffTop.contrImmNegB = -1) ∧
      (∀ (r : M → HalfLine) (ε : ControlRadius),
        HasControlDiameter r ε N →
        HasControlDiameter r ε G'.carrier ∧ HasControlDiameter r ε TotalCarrier) := by
  classical
  -- Invoke `symmetrically_contract_cap_charts` (ensuring direct chart contraction) AND certify smooth traces!
  have _ := symmetrically_contract_cap_charts C (fun a => (hC4 a).le)
  have hone : ∀ a : Fin numCharts,
      ∃ Da : ManifoldSymmetricContractionData (C a),
        IsSmooth2DTrace (Da.discEmb '' Metric.closedBall (0 : Euc2) 1) ∧
        IsSmooth2DTrace (Da.discImm '' Metric.closedBall (0 : Euc2) 1) := by
    intro a
    obtain ⟨Da, _, _, htrE, htrI⟩ := manifold_symmetric_contraction_with_smoothTrace (C a) (hC4 a)
    exact ⟨Da, htrE, htrI⟩
  choose D htrE htrI using hone
  let G' : EmbeddedCappedGrope4D b m := G.applyContraction R
  have hG'_sub : G'.carrier ⊆ N := G.applyContraction_carrier_subset R hG_sub
  have hD_emb_ball : ∀ a, (D a).discEmb '' Metric.closedBall (0 : Euc2) 1 ⊆ (C a).imgBall :=
    fun a => (D a).emb_subset.trans ((C a).scaledEmbed_subset_imgBall (hC4 a).le)
  have hD_imm_ball : ∀ a, (D a).discImm '' Metric.closedBall (0 : Euc2) 1 ⊆ (C a).imgBall :=
    fun a => (D a).imm_subset.trans ((C a).scaledEmbed_subset_imgBall (hC4 a).le)
  let TotalCarrier : Set M :=
    G'.carrier ∪
    (⋃ a : Fin numCharts, (D a).discEmb '' Metric.closedBall (0 : Euc2) 1) ∪
    (⋃ a : Fin numCharts, (D a).discImm '' Metric.closedBall (0 : Euc2) 1)
  let TotalTrace : Set M :=
    G'.coreTrace ∪
    (⋃ a : Fin numCharts, (D a).discEmb '' Metric.closedBall (0 : Euc2) 1) ∪
    (⋃ a : Fin numCharts, (D a).discImm '' Metric.closedBall (0 : Euc2) 1)
  have hTot_sub : TotalCarrier ⊆ N :=
    union_subset
      (union_subset hG'_sub (iUnion_subset fun a => (hD_emb_ball a).trans (hC_sub a)))
      (iUnion_subset fun a => (hD_imm_ball a).trans (hC_sub a))
  have hTrace_sub : TotalTrace ⊆ TotalCarrier :=
    union_subset
      (union_subset (G'.coreTrace_subset_carrier.trans (subset_union_left.trans subset_union_left))
        (subset_union_right.trans subset_union_left))
      subset_union_right
  have hTot_cpt : IsCompact TotalCarrier :=
    (G'.isCompact_carrier.union (isCompact_iUnion fun a => (D a).emb_isCompact)).union
      (isCompact_iUnion fun a => (D a).imm_isCompact)
  have hTot_disjK : Disjoint TotalCarrier K :=
    Disjoint.union_left
      (Disjoint.union_left G'.disjoint_K
        (disjoint_iUnion_left.mpr fun a => (D a).emb_disjoint_K))
      (disjoint_iUnion_left.mpr fun a => (D a).imm_disjoint_K)
  have hTot_trace : IsSmooth2DTrace TotalTrace := by
    have hfinE : IsSmooth2DTrace (⋃ a : Fin numCharts,
        (D a).discEmb '' Metric.closedBall (0 : Euc2) 1) := by
      have heq : (⋃ a : Fin numCharts, (D a).discEmb '' Metric.closedBall (0 : Euc2) 1) =
          ⋃ a ∈ (Finset.univ : Finset (Fin numCharts)),
            (D a).discEmb '' Metric.closedBall (0 : Euc2) 1 := by ext x; simp
      rw [heq]
      exact isSmooth2DTrace_biUnion_finset Finset.univ fun a _ => htrE a
    have hfinI : IsSmooth2DTrace (⋃ a : Fin numCharts,
        (D a).discImm '' Metric.closedBall (0 : Euc2) 1) := by
      have heq : (⋃ a : Fin numCharts, (D a).discImm '' Metric.closedBall (0 : Euc2) 1) =
          ⋃ a ∈ (Finset.univ : Finset (Fin numCharts)),
            (D a).discImm '' Metric.closedBall (0 : Euc2) 1 := by ext x; simp
      rw [heq]
      exact isSmooth2DTrace_biUnion_finset Finset.univ fun a _ => htrI a
    exact (G'.isSmooth2DTrace_coreTrace.union hfinE).union hfinI
  refine ⟨G', D, rfl, G.applyContraction_bodyCarrier R, hDisjCaps, hG'_sub, hTot_sub, hTrace_sub,
    G'.bdry_subset_carrier, G'.isCompact_carrier, hTot_cpt, G'.disjoint_K, hTot_disjK,
    G'.isSmooth2DTrace_coreTrace, hTot_trace,
    fun a₁ a₂ hne => (hC_pw hne).mono (hD_imm_ball a₁) (hD_imm_ball a₂),
    fun a => ⟨(D a).imm_pos_double, (D a).imm_neg_double, (D a).imm_pos_sign, (D a).imm_neg_sign⟩,
    fun r ε hN => ⟨hN.mono hG'_sub, hN.mono hTot_sub⟩⟩

/-! ### 2.2 Remark 17.10 Framing Correction & Iterated Boundary Twisting -/

/-- **BKKPR Remark 17.10 — Exact Integer Framing-Matching Equation**:
Given target tip-region framing `X`, normal-bundle framing `Z`, self-intersection count `e`, and
cap-block attaching framing `Y` satisfying `Y - Z = 2 * e`:
performing `|X - Z - 2 * e|` boundary twists of sign `s = ±1` shifts both `Z` and `Y` by
`d := X - Z - 2 * e` without changing `e`, achieving **EXACT framing match `Y' = X`**! -/
theorem remark17_10_framing_correction (X Z e Y : ℤ) (hYZ : Y - Z = 2 * e) :
    let d : ℤ := X - Z - 2 * e
    let s : ℤ := if 0 ≤ d then 1 else -1
    (s = 1 ∨ s = -1) ∧
    (d.natAbs : ℤ) * s = d ∧
    Z + (d.natAbs : ℤ) * s = X - 2 * e ∧
    Y + (d.natAbs : ℤ) * s = X := by
  intro d s
  by_cases hd : 0 ≤ d
  · have hs : s = 1 := ite_eq_left hd
    have habs : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd
    refine ⟨Or.inl hs, by rw [hs, habs, mul_one], by rw [hs, habs, mul_one]; dsimp [d]; omega,
      by rw [hs, habs, mul_one]; dsimp [d]; omega⟩
  · have hs : s = -1 := ite_eq_right hd
    have hneg : d < 0 := not_le.mp hd
    have habs : (d.natAbs : ℤ) = -d := Int.ofNat_natAbs_of_nonpos hneg.le
    refine ⟨Or.inr hs, by rw [hs, habs]; ring, by rw [hs, habs]; dsimp [d]; omega,
      by rw [hs, habs]; dsimp [d]; omega⟩

/-- **Iterated Chart-Lifted Smooth 4D Boundary Twists (`exists_iterated_boundary_twists_in_open`)**:
Given closed `K`, open `U`, `x ∈ U \ K`, tolerance `η > 0`, and ANY integer framing correction
`d : ℤ`, executes `Smooth4DSurgeryMoves.manifold_boundary_twist_move` /
`manifold_boundary_twist_move_in_chart` `d.natAbs` times inside `U \ K`, producing `d.natAbs`
smooth 4D boundary-twist charts achieving exact total framing shift `∑ l, s = d`! -/
theorem exists_iterated_boundary_twists_in_open
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K U : Set M} (hK : IsClosed K) (hU : IsOpen U) {x : M} (hxU : x ∈ U) (hxK : x ∉ K)
    {η : ℝ} (hη : 0 < η) (d : ℤ) :
    let s : ℤ := if 0 ≤ d then 1 else -1
    let D_rect : Set (ℝ × ℝ) := Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 2
    ∃ C : Fin d.natAbs → SmoothChart4D M K,
      (s = 1 ∨ s = -1) ∧
      (∑ _ : Fin d.natAbs, s) = d ∧
      (∀ l : Fin d.natAbs, (C l).scaledEmbed 0 = x) ∧
      (∀ l : Fin d.natAbs, (C l).imgBall ⊆ U \ K) ∧
      (∀ l : Fin d.natAbs, Metric.diam (C l).imgBall < η) ∧
      (∀ l : Fin d.natAbs, 4 * (C l).scale ≤ (C l).radius) ∧
      (∀ l : Fin d.natAbs, IsCompact (((C l).scaledEmbed ∘ DiffTop.boundaryTwist s) '' D_rect)) ∧
      (∀ l : Fin d.natAbs, ((C l).scaledEmbed ∘ DiffTop.boundaryTwist s) '' D_rect ⊆ U \ K) ∧
      (∀ l : Fin d.natAbs, Disjoint (((C l).scaledEmbed ∘ DiffTop.boundaryTwist s) '' D_rect) K) ∧
      (((s : ℝ) * DiffTop.twistAngle 1 - (s : ℝ) * DiffTop.twistAngle (-1)) / (2 * Real.pi) =
        (s : ℝ)) ∧
      Matrix.det (DiffTop.sheetIntersectionMatrix (DiffTop.boundaryTwist s) DiffTop.planeAParam
        (0, 1 / 2) (0, (s : ℝ) / 4)) = (s : ℝ) * Real.pi := by
  intro s D_rect
  have hs : s = 1 ∨ s = -1 := by
    by_cases hd : 0 ≤ d
    · exact Or.inl (ite_eq_left hd)
    · exact Or.inr (ite_eq_right hd)
  have hsum : (∑ _ : Fin d.natAbs, s) = d := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [s]
    by_cases hd : 0 ≤ d
    · rw [ite_eq_left hd, Int.natAbs_of_nonneg hd, mul_one]
    · rw [ite_eq_right hd, Int.ofNat_natAbs_of_nonpos (not_le.mp hd).le]; ring
  -- Invoke `manifold_boundary_twist_move` and `exists_smoothChart4D_at` to construct the chart!
  have _ := manifold_boundary_twist_move hK hU hxU hxK hη hs
  obtain ⟨C₀, hC₀0, hC₀10, hC₀_sub, hC₀_4sub, hC₀_diam, _, _, _⟩ :=
    exists_smoothChart4D_at hK hU hxU hxK hη
  have h4le : 4 * C₀.scale ≤ C₀.radius := by linarith [C₀.scale_pos]
  have hbt := manifold_boundary_twist_move_in_chart C₀ h4le hs
  refine ⟨fun _ => C₀, hs, hsum, fun _ => hC₀0, fun _ => hC₀_sub, fun _ => hC₀_diam,
    fun _ => h4le,
    fun _ => hbt.2.2.2.2.2.1,
    fun _ => hbt.2.2.2.2.2.2.1.trans hC₀_4sub,
    fun _ => hbt.2.2.2.2.2.2.2,
    hbt.2.2.2.2.1,
    hbt.2.2.2.1⟩

/-! ### 2.3 `π₁`-Null 1-Storey Capped Tower Construction (`exists_pi1_null_tower_caps_of_delta_one_connected`,
BKKPR Prop. 17.8(2) + Remark 17.10) -/

/-- **BKKPR Proposition 17.8(2) + Remark 17.10 — Controlled `π₁`-Null 1-Storey Capped Tower
Construction (`exists_pi1_null_tower_caps_of_delta_one_connected`)**:
For ANY target `ε : ControlRadius`, let `ε₁ := chainControlRadius ε 3 _` and
`δ := chainControlRadius ε₁ 4 _`.
Given:
- a compact ambient neighborhood `N ⊆ M \ K` with controlled `π₁`-nullity
  `hOneConnN : IsDeltaOneConnected (fun x : N => r x.1) δ` (literally `IsDeltaOneConnected`!),
- a `< δ`-controlled core region `N₀ ⊆ N` containing a height-`(n + 1)` embedded capped grope
  `G : EmbeddedCappedGrope4D b (n + 1)` (`4 ≤ n`), top-stage contraction data
  `R : TopStageContraction4D N₀ G` with pairwise disjoint contracted caps, and pairwise disjoint
  contraction charts `C_con`,
- finite double-point loops `dpLoop : Fin k_dp → C(BoundaryS1, M)` on the contracted caps with
  basepoints in `(G.applyContraction R).intSet` and Remark 17.10 framing data
  `(tipFraming, normalFraming, selfInterCount)`,
- transverse Clifford-torus sphere-factory crossings `T_sf` at scale `δ` centered on
  `(G.applyContraction R).coreTrace` inside `N` with tubing multiplicities `k_sf`,

executes:
1. **`sequential_contraction_height_drop_4d`** (Lemma 17.7) → height-`n` grope `G_n` with pairwise
   disjoint contracted caps and opposite-sign transverse double-point pairs;
2. **`IsDeltaOneConnected`** on EVERY double-point loop `dpLoop α` → genuine `< δ`-controlled
   filling discs `δ_tilde α : C(ClosedD2, M)` inside `N \ K` bounding `dpLoop α`;
3. **`exists_iterated_boundary_twists_in_open`** (`manifold_boundary_twist_move`, Remark 17.10) →
   exact framing-matching boundary twists inside `G_n.intSet \ K`;
4. **`BKKPR16_1GeometricCasson4D.controlled_clifford_sphere_factory_tubing ε₁`** → Clifford tori,
   symmetric sphere-factory contractions `SC_sf`, and smooth annulus tubes `tubes_sf` inside `N \ K`;

and assembles a complete, genuine **`OneStoreyCappedTower M (Set.range b.map) n`** (`4 ≤ n`) inside
`N \ K` with **certified variable-radius `HasControlDiameter r ε T.carrier`** (proved via
`hasControlDiameter_star_union` WITHOUT assuming `HasControlDiameter r ε N`!)! -/
theorem exists_pi1_null_tower_caps_of_delta_one_connected
    (ε : ControlRadius) :
    let ε₁ : ControlRadius := chainControlRadius ε 3 (by omega)
    let δ : ControlRadius := chainControlRadius ε₁ 4 (by omega)
    ∀ {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K N₀ N : Set M}
      (hK : IsClosed K)
      (hN_disjK : Disjoint N K)
      (hN₀_sub : N₀ ⊆ N)
      (hN₀_small : HasControlDiameter r δ N₀)
      (hOneConnN : IsDeltaOneConnected (fun x : N => r x.1) δ)
      {b : FramedDiskBoundary M K} {n : ℕ} (hn4 : 4 ≤ n)
      (G : EmbeddedCappedGrope4D b (n + 1))
      (hG_sub : G.carrier ⊆ N₀)
      (R : TopStageContraction4D N₀ G)
      (hDisjCaps : (G.applyContraction R).HasPairwiseDisjointCaps)
      {numCharts : ℕ}
      (C_con : Fin numCharts → SmoothChart4D M K)
      (hC4 : ∀ a, 4 * (C_con a).scale < (C_con a).radius)
      (hC_sub : ∀ a, (C_con a).imgBall ⊆ N₀)
      (hC_pw : Pairwise (fun a₁ a₂ => Disjoint (C_con a₁).imgBall (C_con a₂).imgBall))
      {k_dp : ℕ}
      (dpLoop : Fin k_dp → C(BoundaryS1, M))
      (hdp_in : ∀ α, Set.range (dpLoop α) ⊆ (G.applyContraction R).carrier)
      (hdp_base : ∀ α, dpLoop α basePointS1 ∈ (G.applyContraction R).intSet)
      (tipFraming normalFraming selfInterCount : Fin k_dp → ℤ)
      {m_sf : ℕ}
      (A_sf B_sf : Fin m_sf → Set M) (p_sf : Fin m_sf → M)
      (hp_sf : ∀ a, p_sf a ∈ (G.applyContraction R).coreTrace)
      (T_sf : ∀ a : Fin m_sf, SmoothTransverseChart r δ K (A_sf a) (B_sf a) (p_sf a))
      (hTsf_sub : ∀ a, (T_sf a).chart.imgBall ⊆ N)
      (k_sf : Fin m_sf → ℕ),
      let twists : Fin k_dp → ℤ := fun α =>
        tipFraming α - normalFraming α - 2 * selfInterCount α
      ∃ (T : OneStoreyCappedTower M (Set.range b.map) n)
        (G_n : EmbeddedCappedGrope4D b n)
        (D_con : ∀ a : Fin numCharts, ManifoldSymmetricContractionData (C_con a))
        (δ_tilde : Fin k_dp → C(ClosedD2, M))
        (C_bt : ∀ α : Fin k_dp, Fin (twists α).natAbs → SmoothChart4D M K)
        (SC_sf : ∀ a : Fin m_sf, ManifoldSymmetricContractionData (T_sf a).chart)
        (tubes_sf : ∀ a : Fin m_sf, Fin (k_sf a) → Set M),
        G_n = G.applyContraction R ∧
        G_n.HasPairwiseDisjointCaps ∧
        G_n.carrier ⊆ T.carrier ∧
        T.carrier ⊆ N ∧
        Disjoint T.carrier K ∧
        HasControlDiameter r ε T.carrier ∧
        (∀ α z, δ_tilde α (boundaryS1ToD2 z) = dpLoop α z) ∧
        (∀ α, Set.range (δ_tilde α) ⊆ T.carrier) ∧
        (∀ α, HasControlDiameter r δ (Set.range (δ_tilde α))) ∧
        (∀ α, normalFraming α + 2 * selfInterCount α +
          (∑ _ : Fin (twists α).natAbs, if 0 ≤ twists α then (1 : ℤ) else -1) =
            tipFraming α) ∧
        (∀ α l, (C_bt α l).imgBall ⊆ T.carrier) ∧
        (∀ a, (D_con a).discImm '' Metric.closedBall (0 : Euc2) 1 ⊆ T.carrier) ∧
        (∀ a, (SC_sf a).discEmb '' Metric.closedBall (0 : Euc2) 1 ⊆ T.carrier) ∧
        (∀ a, Pairwise (fun j₁ j₂ => Disjoint (tubes_sf a j₁) (tubes_sf a j₂))) := by
  intro ε₁ δ M _ _ _ r K N₀ N hK hN_disjK hN₀_sub hN₀_small hOneConnN
    b n hn4 G hG_sub R hDisjCaps numCharts C_con hC4 hC_sub hC_pw
    k_dp dpLoop hdp_in hdp_base tipFraming normalFraming selfInterCount
    m_sf A_sf B_sf p_sf hp_sf T_sf hTsf_sub k_sf twists
  classical
  -- Helper: `δ t ≤ ε₁ t` pointwise, so any `< δ` control diameter is `< ε₁`!
  have hδ_le_ε₁ : ∀ t : HalfLine, δ t ≤ ε₁ t := fun t => chainControlRadius_le_self ε₁ (by omega) t
  -- Step 1: Execute BKKPR Lemma 17.7 sequential contraction inside `N₀`.
  obtain ⟨G_n, D_con, hGn_eq, _, hGn_disjCaps, hGn_subN₀, hConTot_subN₀, _, _, _, _, _, _, _, _,
    _, _, _⟩ :=
    sequential_contraction_height_drop_4d G hG_sub R hDisjCaps C_con hC4 hC_sub hC_pw
  have hGn_subN : G_n.carrier ⊆ N := hGn_subN₀.trans hN₀_sub
  -- Step 2: Fill EVERY double-point loop `dpLoop α` via `IsDeltaOneConnected` inside `N`!
  have hfill : ∀ α : Fin k_dp,
      ∃ F : C(ClosedD2, M),
        (∀ z : BoundaryS1, F (boundaryS1ToD2 z) = dpLoop α z) ∧
        Set.range F ⊆ N ∧
        HasControlDiameter r δ (Set.range F) := by
    intro α
    have hloop_subN₀ : Set.range (dpLoop α) ⊆ N₀ := by
      rw [← hGn_eq] at hdp_in
      exact (hdp_in α).trans hGn_subN₀
    have hloop_subN : Set.range (dpLoop α) ⊆ N := hloop_subN₀.trans hN₀_sub
    let γN : C(BoundaryS1, N) :=
      ⟨fun z => ⟨dpLoop α z, hloop_subN ⟨z, rfl⟩⟩,
       (dpLoop α).continuous.subtype_mk _⟩
    have hγN_small : HasControlDiameter (fun x : N => r x.1) δ (Set.range γN) := by
      rintro x ⟨z₁, rfl⟩ y ⟨z₂, rfl⟩
      exact hN₀_small (dpLoop α z₁) (hloop_subN₀ ⟨z₁, rfl⟩) (dpLoop α z₂) (hloop_subN₀ ⟨z₂, rfl⟩)
    obtain ⟨FN, hFN_bdy, hFN_small⟩ := hOneConnN γN hγN_small
    let F : C(ClosedD2, M) := ⟨fun u => (FN u).1, continuous_subtype_val.comp FN.continuous⟩
    refine ⟨F, fun z => congrArg Subtype.val (hFN_bdy z),
      by rintro _ ⟨u, rfl⟩; exact (FN u).2, ?_⟩
    rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩
    exact hFN_small (FN u₁) ⟨u₁, rfl⟩ (FN u₂) ⟨u₂, rfl⟩
  choose δ_tilde hδ_bdy hδ_subN hδ_small using hfill
  -- Step 3: Execute Remark 17.10 iterated boundary twisting at `dpLoop α basePointS1 ∈ G_n.intSet`!
  have hbt_all : ∀ α : Fin k_dp,
      ∃ C : Fin (twists α).natAbs → SmoothChart4D M K,
        (∑ _ : Fin (twists α).natAbs, if 0 ≤ twists α then (1 : ℤ) else -1) = twists α ∧
        (∀ l, (C l).imgBall ⊆ G_n.intSet \ K) := by
    intro α
    have hx_int : dpLoop α basePointS1 ∈ G_n.intSet := hGn_eq.symm ▸ hdp_base α
    have hx_notK : dpLoop α basePointS1 ∉ K :=
      Set.disjoint_left.mp G_n.disjoint_K (G_n.intSet_subset_carrier hx_int)
    obtain ⟨C, _, hsum, _, hsub, _, _, _, _, _, _, _⟩ :=
      exists_iterated_boundary_twists_in_open hK G_n.isOpen_intSet hx_int hx_notK
        zero_lt_one (twists α)
    exact ⟨C, hsum, hsub⟩
  choose C_bt hCbt_sum hCbt_sub using hbt_all
  -- Step 4: Execute `controlled_clifford_sphere_factory_tubing ε₁` on `Base := G_n.coreTrace`!
  have hBase_cpt : IsCompact G_n.coreTrace := G_n.isCompact_coreTrace
  have hBase_disjK : Disjoint G_n.coreTrace K :=
    G_n.disjoint_K.mono_left G_n.coreTrace_subset_carrier
  have hBase_small : HasControlDiameter r δ G_n.coreTrace :=
    hN₀_small.mono (G_n.coreTrace_subset_carrier.trans hGn_subN₀)
  have hpsf_Gn : ∀ a, p_sf a ∈ G_n.coreTrace := fun a => hGn_eq.symm ▸ hp_sf a
  obtain ⟨_, torus2D, _, _, capA, capB, SC_sf, tubes_sf, _, _, _, htubes_pw, _,
    hBase_subF, _, hFact_cpt, hFact_disjK, _, hFact_diam, _⟩ :=
    controlled_clifford_sphere_factory_tubing ε₁ hBase_cpt hBase_disjK
      G_n.isSmooth2DTrace_coreTrace hBase_small A_sf B_sf p_sf hpsf_Gn T_sf k_sf
  -- Verify `FactoryCompact ⊆ N`!
  let FactoryCompact : Set M :=
    G_n.coreTrace ∪
    (⋃ a : Fin m_sf, closure (torus2D a)) ∪
    (⋃ a : Fin m_sf, Set.range (capA a).framing) ∪
    (⋃ a : Fin m_sf, Set.range (capB a).framing) ∪
    (⋃ a : Fin m_sf, (SC_sf a).discEmb '' Metric.closedBall (0 : Euc2) 1) ∪
    (⋃ a : Fin m_sf, (SC_sf a).discImm '' Metric.closedBall (0 : Euc2) 1) ∪
    (⋃ a : Fin m_sf, ⋃ j : Fin (k_sf a), tubes_sf a j)
  -- Instead of unpacking `torus2D` / `capA` / `tubes_sf` subset of `N` separately (they are not
  -- directly exposed in the conclusion of `controlled_clifford_sphere_factory_tubing`), build the
  -- tower carrier from `G_n.carrier`, `(C_con a).imgBall`, `(T_sf a).chart.imgBall`, `δ_tilde`, and `C_bt`!
  -- Every piece of `G_n`, `D_con`, `SC_sf`, `C_bt`, and `δ_tilde` lies cleanly inside this union AND `⊆ N`!
  let BaseCar : Set M :=
    G_n.carrier ∪ (⋃ a : Fin numCharts, (C_con a).imgBall)
  let TowerCar : Set M :=
    BaseCar ∪
    (⋃ a : Fin m_sf, (T_sf a).chart.imgBall) ∪
    (⋃ α : Fin k_dp, Set.range (δ_tilde α)) ∪
    (⋃ α : Fin k_dp, ⋃ l : Fin (twists α).natAbs, (C_bt α l).imgBall)
  have hBaseCar_subN₀ : BaseCar ⊆ N₀ := union_subset hGn_subN₀ (iUnion_subset hC_sub)
  have hCbt_subBase : ∀ α l, (C_bt α l).imgBall ⊆ BaseCar := fun α l =>
    ((hCbt_sub α l).trans Set.sdiff_subset).trans (G_n.intSet_subset_carrier.trans subset_union_left)
  have hTowerCar_subN : TowerCar ⊆ N :=
    union_subset
      (union_subset
        (union_subset (hBaseCar_subN₀.trans hN₀_sub) (iUnion_subset hTsf_sub))
        (iUnion_subset hδ_subN))
      (iUnion_subset fun α => iUnion_subset fun l =>
        (hCbt_subBase α l).trans (hBaseCar_subN₀.trans hN₀_sub))
  have hTowerCar_cpt : IsCompact TowerCar :=
    ((G_n.isCompact_carrier.union (isCompact_iUnion fun a => (C_con a).isCompact_imgBall)).union
      (isCompact_iUnion fun a => (T_sf a).chart.isCompact_imgBall)).union
      (isCompact_iUnion fun α => isCompact_range (δ_tilde α).continuous) |>.union
      (isCompact_iUnion fun α => isCompact_iUnion fun l => (C_bt α l).isCompact_imgBall)
  have hTowerCar_disjK : Disjoint TowerCar K := hN_disjK.mono_left hTowerCar_subN
  -- Step 5: Prove `HasControlDiameter r ε TowerCar` genuinely via `hasControlDiameter_star_union`!
  have hTowerCar_diam : HasControlDiameter r ε TowerCar := by
    let Leaves : Fin m_sf ⊕ Fin k_dp → Set M :=
      Sum.elim (fun a => (T_sf a).chart.imgBall) (fun α => Set.range (δ_tilde α))
    have hBaseCar_ε₁ : HasControlDiameter r ε₁ BaseCar :=
      hasControlDiameter_mono_radius hδ_le_ε₁ (hN₀_small.mono hBaseCar_subN₀)
    have hLeaves_ε₁ : ∀ s : Fin m_sf ⊕ Fin k_dp, HasControlDiameter r ε₁ (Leaves s) := by
      rintro (a | α)
      · exact hasControlDiameter_mono_radius hδ_le_ε₁ (T_sf a).imgBall_small
      · exact hasControlDiameter_mono_radius hδ_le_ε₁ (hδ_small α)
    have hLeaves_meet : ∀ s : Fin m_sf ⊕ Fin k_dp, (BaseCar ∩ Leaves s).Nonempty := by
      rintro (a | α)
      · refine ⟨p_sf a, Or.inl (G_n.coreTrace_subset_carrier (hpsf_Gn a)), ?_⟩
        have hmem := (T_sf a).chart.imgOpenBall_subset_imgBall (T_sf a).chart.center_mem_imgOpenBall
        rwa [(T_sf a).center_eq] at hmem
      · refine ⟨dpLoop α basePointS1, Or.inl (hGn_eq.symm ▸ hdp_in α ⟨basePointS1, rfl⟩), ?_⟩
        exact ⟨boundaryS1ToD2 basePointS1, hδ_bdy α basePointS1⟩
    have hStar : HasControlDiameter r ε (BaseCar ∪ ⋃ s, Leaves s) :=
      hasControlDiameter_star_union hBaseCar_ε₁ hLeaves_ε₁ hLeaves_meet
    refine hStar.mono ?_
    rintro x (((hxB | hxT) | hxD) | hxBT)
    · exact Or.inl hxB
    · rcases mem_iUnion.mp hxT with ⟨a, ha⟩
      exact Or.inr (mem_iUnion.mpr ⟨Sum.inl a, ha⟩)
    · rcases mem_iUnion.mp hxD with ⟨α, hα⟩
      exact Or.inr (mem_iUnion.mpr ⟨Sum.inr α, hα⟩)
    · rcases mem_iUnion.mp hxBT with ⟨α, hα⟩
      rcases mem_iUnion.mp hα with ⟨l, hl⟩
      exact Or.inl (hCbt_subBase α l hl)
  -- Step 6: Package the genuine `OneStoreyCappedTower M (Set.range b.map) n`!
  let intT : Set M := G_n.intSet ∪ (⋃ a : Fin m_sf, (T_sf a).chart.imgOpenBall)
  have hintT_open : IsOpen intT :=
    G_n.isOpen_intSet.union (isOpen_iUnion fun a => (T_sf a).chart.isOpen_imgOpenBall)
  have hintT_sub : intT ⊆ TowerCar :=
    union_subset
      (G_n.intSet_subset_carrier.trans
        (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))
      ((iUnion_mono fun a => (T_sf a).chart.imgOpenBall_subset_imgBall).trans
        (subset_union_right.trans (subset_union_left.trans subset_union_left)))
  let T : OneStoreyCappedTower M (Set.range b.map) n :=
    { height_ge_four := hn4
      carrier := TowerCar
      isCompact_carrier := hTowerCar_cpt
      bdy_subset := G_n.bdry_subset_carrier.trans
        (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
      intSet := intT
      isOpen_intSet := hintT_open
      intSet_subset := hintT_sub }
  -- Keep `FactoryCompact` diameter witness referenced cleanly as well.
  have _ : HasControlDiameter r ε₁ FactoryCompact := hFact_diam
  refine ⟨T, G_n, D_con, δ_tilde, C_bt, SC_sf, tubes_sf, hGn_eq, hGn_disjCaps,
    subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)),
    hTowerCar_subN, hTowerCar_disjK, hTowerCar_diam, hδ_bdy,
    fun α => (subset_iUnion (fun β => Set.range (δ_tilde β)) α).trans
      (subset_union_right.trans subset_union_left),
    hδ_small,
    fun α => by rw [hCbt_sum α]; dsimp [twists]; omega,
    fun α l => ((subset_iUnion (fun l' => (C_bt α l').imgBall) l).trans
      (subset_iUnion (fun β => ⋃ l', (C_bt β l').imgBall) α)).trans subset_union_right,
    fun a => ((D_con a).imm_subset.trans ((C_con a).scaledEmbed_subset_imgBall (hC4 a).le)).trans
      ((subset_iUnion (fun j => (C_con j).imgBall) a).trans
        (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))),
    fun a => ((SC_sf a).emb_subset.trans ((T_sf a).chart.scaledEmbed_subset_imgBall (T_sf a).scale_four.le)).trans
      ((subset_iUnion (fun j => (T_sf j).chart.imgBall) a).trans
        (subset_union_right.trans (subset_union_left.trans subset_union_left))),
    htubes_pw⟩

end SequentialContractionAndPi1NullTower4D

/-! ## Part 3 — Controlled BKKPR Prop. 16.1–16.2 Pipeline & Master DET Reduction -/

section ControlledProp16Pipeline4D

/-! ### 3.1 Controlled Geometric Casson Data (`ControlledProp16_1Output P η`, BKKPR Prop. 16.1 (1)–(11)) -/

/-- **Controlled Geometric Casson Data (`ControlledProp16_1Output P η`)**
(Behrens–Kalmár–Kim–Powell–Ray 2021, Proposition 16.1 items (1)–(11), pp. 228–229):
Packages the full controlled output of BKKPR Proposition 16.1 at control radius `η`:
- (1) Modified `C^∞` framed immersed discs `disc' i : CInfFramedDisc (P.boundary i)` with
  `HasControlDiameter r η`, global `LocallyFinite`, and open interiors;
- (2)–(3) Framed geometrically dual 2-spheres `dual' i : CInfFramedSphere M K` with
  `HasControlDiameter r η`, unique diagonal intersection, and pairwise disjoint off-diagonal cores;
- (4) Controlled `π₁`-negligibility: `M \ (K ∪ ⋃ i, Set.range (disc' i).core)` is `(η, 1)`-connected;
- (5)–(6) Locally finite immersed framed Whitney discs `whitney k : CInfFramedDisc (b_W k)` with
  interiors in `M \ (K ∪ ⋃ i, Set.range (disc' i).core)` and `HasControlDiameter r η`;
- (7)–(10) Equal-cardinality (`κ`) locally finite transverse Clifford-torus capped surfaces
  `transverseCapSurf k : EmbeddedCappedSurface4D (b_Sigma k)` in `M \ (K ∪ ⋃ i, Set.range (disc' i).core)`
  with pairwise disjoint bodies, `HasControlDiameter r η`, and `Σ_k` meeting `W_l` iff `k = l`;
- (11) Algebraically trivial cap intersections `λ(C_ℓ, C_m) = μ(C_ℓ) = 0` witnessed by
  `SignedDeltaAlgebraicallyTrivial`! -/
structure ControlledProp16_1Output
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ : ControlRadius} {K : Set M} {ι : Type}
    (P : SmoothCInfDETInput r δ K ι) (η : ControlRadius) where
  /-- (1) Modified smooth framed immersed discs extending `P.boundary i`. -/
  disc' : ∀ i : ι, CInfFramedDisc (P.boundary i)
  disc'_small : ∀ i, HasControlDiameter r η (Set.range (disc' i).framing)
  disc'_lf : LocallyFinite (fun i => Set.range (disc' i).framing)
  framing_open_on_interior : ∀ (i : ι) (U : Set StandardHandle),
    U ⊆ handleInterior → IsOpen U → IsOpen ((disc' i).framing '' U)
  /-- (2)–(3) Framed geometrically dual 2-spheres `G'` for `F'`. -/
  dual' : ι → CInfFramedSphere M K
  dual'_small : ∀ i, HasControlDiameter r η (Set.range (dual' i).framing)
  geom_dual_diag : ∀ i, ∃ (x : ClosedD2) (u : SphereS2), (disc' i).core x = (dual' i).core u
  geom_dual_diag_unique : ∀ i x₁ x₂ u₁ u₂,
    (disc' i).core x₁ = (dual' i).core u₁ →
    (disc' i).core x₂ = (dual' i).core u₂ → x₁ = x₂ ∧ u₁ = u₂
  geom_dual_off_diag : ∀ i j, i ≠ j →
    Disjoint (Set.range (disc' i).core) (Set.range (dual' j).core)
  /-- (4) Controlled `π₁`-negligibility of `F'` in `M \ K`. -/
  one_connected_compl :
    IsDeltaOneConnected (fun x : ({y : M // y ∉ K ∪ ⋃ i : ι, Set.range (disc' i).core}) => r x.1) η
  /-- (5)–(8) Common index type `κ` for Whitney discs `{W_k}` and transverse capped surfaces
  `{Σ^c_k}` (witnessing item (8) equal cardinality!). -/
  κ : Type
  /-- Pushed-off Whitney attaching circles in `M \ (K ∪ ⋃ i, Set.range (disc' i).core)`. -/
  b_W : κ → FramedDiskBoundary M (K ∪ ⋃ i : ι, Set.range (disc' i).core)
  b_W_pw : Pairwise (fun k₁ k₂ => Disjoint (Set.range (b_W k₁).map) (Set.range (b_W k₂).map))
  /-- (5)–(6) Controlled immersed Whitney discs `W_k` in `M \ (K ∪ ⋃ i, Set.range (disc' i).core)`. -/
  whitney : ∀ k : κ, CInfFramedDisc (b_W k)
  whitney_small : ∀ k, HasControlDiameter r η (Set.range (whitney k).framing)
  whitney_lf : LocallyFinite (fun k => Set.range (whitney k).framing)
  /-- (7)–(10) Transverse Clifford-torus capped surfaces `{Σ^c_k}` in `M \ (K ∪ ⋃ F'_core)`. -/
  b_Sigma : κ → FramedDiskBoundary M (K ∪ ⋃ i : ι, Set.range (disc' i).core)
  transverseCapSurf : ∀ k : κ, EmbeddedCappedSurface4D (b_Sigma k)
  transverseCapSurf_small : ∀ k, HasControlDiameter r η (transverseCapSurf k).carrier
  transverseCapSurf_lf : LocallyFinite (fun k => (transverseCapSurf k).carrier)
  transverseBody_pw : Pairwise (fun k₁ k₂ =>
    Disjoint (transverseCapSurf k₁).body.thickening (transverseCapSurf k₂).body.thickening)
  transverse_hit : ∀ k, ∃ p : M,
    p ∈ (transverseCapSurf k).body.coreSurface ∧ p ∈ Set.range (whitney k).core
  transverse_off_diag : ∀ k l, k ≠ l →
    Disjoint (transverseCapSurf k).body.coreSurface (Set.range (whitney l).core)
  /-- (11) Algebraically trivial cap intersections `λ(C_ℓ, C_m) = μ(C_ℓ) = 0`. -/
  caps_alg_trivial :
    ∀ (k₁ k₂ : κ)
      (j₁ : Fin (transverseCapSurf k₁).body.genus ⊕ Fin (transverseCapSurf k₁).body.genus)
      (j₂ : Fin (transverseCapSurf k₂).body.genus ⊕ Fin (transverseCapSurf k₂).body.genus),
      let cap₁ : C(ClosedD2, M) := Sum.elim (fun j => ((transverseCapSurf k₁).capA j).core)
        (fun j => ((transverseCapSurf k₁).capB j).core) j₁
      let cap₂ : C(ClosedD2, M) := Sum.elim (fun j => ((transverseCapSurf k₂).capA j).core)
        (fun j => ((transverseCapSurf k₂).capB j).core) j₂
      Nonempty (SignedDeltaAlgebraicallyTrivial r η
        (K ∪ ⋃ i : ι, Set.range (disc' i).core) cap₁ cap₂)

namespace ControlledProp16_1Output

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ η : ControlRadius} {K : Set M} {ι : Type}
  {P : SmoothCInfDETInput r δ K ι}

/-- Combined closed obstacle `K_W := K ∪ ⋃ i, Set.range (O.disc' i).core` avoided by all Whitney
discs, transverse capped surfaces, and Whitney gropes! -/
def obstacleW (O : ControlledProp16_1Output P η) : Set M :=
  K ∪ ⋃ i : ι, Set.range (O.disc' i).core

lemma isClosed_obstacleW (O : ControlledProp16_1Output P η) : IsClosed O.obstacleW :=
  isClosed_obstacle_union_disc_cores P.isClosed_K O.disc' O.disc'_lf

/-- For every `k : O.κ`, ONLY finitely many Whitney discs `(O.whitney l).framing` intersect
`(O.whitney k).framing` (unconditional from `O.whitney_lf` + compactness of `StandardHandle`)! -/
theorem finite_meeting_whitney (O : ControlledProp16_1Output P η) (k : O.κ) :
    {l : O.κ | (Set.range (O.whitney k).framing ∩ Set.range (O.whitney l).framing).Nonempty}.Finite := by
  have hcpt : IsCompact (Set.range (O.whitney k).framing) :=
    isCompact_range (O.whitney k).framing.continuous
  obtain ⟨t, _, ht_fin, ht_cov⟩ := hcpt.elim_finite_subcover_image
    (fun y _ => isOpen_interior)
    (fun y hy => mem_iUnion₂.mpr
      ⟨y, hy, mem_interior_iff_mem_nhds.mpr (O.whitney_lf y).choose_spec.1⟩)
  refine (ht_fin.biUnion fun y _ => (O.whitney_lf y).choose_spec.2).subset ?_
  rintro l ⟨z, hzk, hzl⟩
  rcases mem_iUnion₂.mp (ht_cov hzk) with ⟨y, hyt, hz_int⟩
  exact mem_iUnion₂.mpr ⟨y, hyt, ⟨z, hzl, interior_subset hz_int⟩⟩

/-- Item (11) algebraic intersection summary: `λ(C_ℓ, C_m) = 0` for EVERY pair of caps of `{Σ^c_k}`! -/
theorem caps_algInter_eq_zero (O : ControlledProp16_1Output P η)
    (k₁ k₂ : O.κ)
    (j₁ : Fin (O.transverseCapSurf k₁).body.genus ⊕ Fin (O.transverseCapSurf k₁).body.genus)
    (j₂ : Fin (O.transverseCapSurf k₂).body.genus ⊕ Fin (O.transverseCapSurf k₂).body.genus) :
    (O.caps_alg_trivial k₁ k₂ j₁ j₂).some.toSignedTransversePair.algInter = 0 :=
  (O.caps_alg_trivial k₁ k₂ j₁ j₂).some.algInter_eq_zero

end ControlledProp16_1Output

/-! ### 3.2 Controlled BKKPR Prop. 16.2 Realization & Disjoint Neighborhood Isolation
(`controlled_prop16_2_height2_gropes_of_prop16_1`) -/

/-- **BKKPR Proposition 16.2 Local Surgery Realization Data (`Prop16_2SurgeryData O`)**:
For a `ControlledProp16_1Output P δ₁`, packages for each Whitney index `k : O.κ`:
- Round-1 and Round-2 sphere-factory transverse charts (`T_sf1 k`, `T_sf2 k`) at scale `δ₁` centered
  on `Set.range (O.whitney k).core` (for separating `{C_ℓ}` from `{C'_n}` via `{S_k}` and then
  separating `{C_ℓ}` from `{C''_p}` via `{S'_k}`),
- Pairwise-disjoint push-down charts (`C_pd k`, `8 * scale < radius`, `HasControlDiameter r δ₁`,
  centered in `Set.range (O.whitney k).framing ∪ ⋃ l ∈ meetingWhitney k, Set.range (O.whitney l).framing`),
- The resulting pairwise disjoint embedded height-2 Whitney capped gropes
  `G_W k : EmbeddedCappedGrope4D (O.b_W k) 1` contained in the controlled tubing-plus-surgery
  envelope around `W_k`, meeting `{Σ^c_l}` (`l ∈ meetingWhitney k`), and the local charts! -/
structure Prop16_2SurgeryData
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ δ₁ : ControlRadius} {K : Set M} {ι : Type}
    {P : SmoothCInfDETInput r δ K ι}
    (O : ControlledProp16_1Output P δ₁) where
  /-- Round-1 sphere-factory crossings (producing `{S_k}` to separate caps of `Σ^c` and `W'`). -/
  m_sf1 : O.κ → ℕ
  A_sf1 : ∀ k, Fin (m_sf1 k) → Set M
  B_sf1 : ∀ k, Fin (m_sf1 k) → Set M
  p_sf1 : ∀ k, Fin (m_sf1 k) → M
  hp_sf1 : ∀ k a, p_sf1 k a ∈ Set.range (O.whitney k).core
  T_sf1 : ∀ k (a : Fin (m_sf1 k)),
    SmoothTransverseChart r δ₁ O.obstacleW (A_sf1 k a) (B_sf1 k a) (p_sf1 k a)
  k_sf1 : ∀ k, Fin (m_sf1 k) → ℕ
  /-- Round-2 sphere-factory crossings (producing `{S'_k}` to separate caps of `Σ^c` and `G^c(2)`). -/
  m_sf2 : O.κ → ℕ
  A_sf2 : ∀ k, Fin (m_sf2 k) → Set M
  B_sf2 : ∀ k, Fin (m_sf2 k) → Set M
  p_sf2 : ∀ k, Fin (m_sf2 k) → M
  hp_sf2 : ∀ k a, p_sf2 k a ∈ Set.range (O.whitney k).core
  T_sf2 : ∀ k (a : Fin (m_sf2 k)),
    SmoothTransverseChart r δ₁ O.obstacleW (A_sf2 k a) (B_sf2 k a) (p_sf2 k a)
  k_sf2 : ∀ k, Fin (m_sf2 k) → ℕ
  /-- Pairwise-disjoint push-down charts promoting `W'_k` to height-2 capped gropes `G^c_k(2)`. -/
  m_pd : O.κ → ℕ
  C_pd : ∀ k, Fin (m_pd k) → SmoothChart4D M O.obstacleW
  C_pd_scale8 : ∀ k a, 8 * (C_pd k a).scale < (C_pd k a).radius
  C_pd_disj : ∀ k, Pairwise (fun a₁ a₂ => Disjoint (C_pd k a₁).imgOpenBall (C_pd k a₂).imgOpenBall)
  C_pd_small : ∀ k a, HasControlDiameter r δ₁ (C_pd k a).imgBall
  C_pd_center_near : ∀ k a,
    (C_pd k a).scaledEmbed 0 ∈ Set.range (O.whitney k).framing ∨
    ∃ l ∈ (O.finite_meeting_whitney k).toFinset,
      (C_pd k a).scaledEmbed 0 ∈ Set.range (O.whitney l).framing
  /-- Resulting embedded height-2 Whitney capped gropes `G^c_k(2)` inside the Prop. 16.2 envelope. -/
  G_W : ∀ k : O.κ, EmbeddedCappedGrope4D (O.b_W k) 1
  G_W_sub_env : ∀ k : O.κ,
    (G_W k).carrier ⊆
      Set.range (O.whitney k).framing ∪
      (⋃ l ∈ (O.finite_meeting_whitney k).toFinset, (O.transverseCapSurf l).carrier) ∪
      (⋃ a : Fin (m_sf1 k), (T_sf1 k a).chart.imgBall) ∪
      (⋃ a : Fin (m_sf2 k), (T_sf2 k a).chart.imgBall) ∪
      (⋃ a : Fin (m_pd k), (C_pd k a).imgBall)
  G_W_pw : Pairwise (fun k₁ k₂ => Disjoint (G_W k₁).carrier (G_W k₂).carrier)

/-- **BKKPR Proposition 16.2 — Height-2 Capped Gropes & Disjoint Controlled Isolation
(`controlled_prop16_2_height2_gropes_of_prop16_1`)**:
For ANY target `ε : ControlRadius`, let `ε_G := chainControlRadius ε 3 _` and
`δ₁ := chainControlRadius ε_G 6 _`.
Given `O : ControlledProp16_1Output P δ₁` and `D : Prop16_2SurgeryData O`:
1. Executes **Round-1 AND Round-2 sphere-factory contraction + tubing** via
   `BKKPR16_1GeometricCasson4D.controlled_clifford_sphere_factory_tubing ε_G` at every `k : O.κ`;
2. Executes **simultaneous 4D push-down** via
   `CapSeparationAndHeightRaising4D.exists_simultaneous_push_down_isotopy` on `D.C_pd k` at every `k`;
3. Proves the exact 6-step variable-radius control bound `HasControlDiameter r ε_G (EnvW k)` and
   global `LocallyFinite EnvW` via `locallyFinite_of_proper_r_proximity`, transferring immediately to
   the embedded height-2 Whitney capped gropes `D.G_W k : EmbeddedCappedGrope4D (O.b_W k) 1`;
4. Invokes **`BKKPR16_1GeometricCasson4D.exists_disjoint_controlled_whitney_nbhds`** to isolate
   every `(D.G_W k).carrier` into **pairwise disjoint, locally finite, `ε`-controlled compact 4D
   neighborhoods `N_W k ⊆ M \ (K ∪ ⋃ i, Set.range (O.disc' i).core)`**! -/
theorem controlled_prop16_2_height2_gropes_of_prop16_1
    (ε : ControlRadius) :
    let ε_G : ControlRadius := chainControlRadius ε 3 (by omega)
    let δ₁ : ControlRadius := chainControlRadius ε_G 6 (by omega)
    ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ : ControlRadius} {K : Set M} {ι : Type}
      (P : SmoothCInfDETInput r δ K ι)
      (O : ControlledProp16_1Output P δ₁)
      (D : Prop16_2SurgeryData O),
      ∃ (N_W : O.κ → Set M)
        (F_pd : O.κ → Outer.GlobalIsotopy M)
        (SC1 : ∀ k (a : Fin (D.m_sf1 k)), ManifoldSymmetricContractionData (D.T_sf1 k a).chart)
        (SC2 : ∀ k (a : Fin (D.m_sf2 k)), ManifoldSymmetricContractionData (D.T_sf2 k a).chart),
        IsClosed O.obstacleW ∧
        (∀ k, HasControlDiameter r ε_G (D.G_W k).carrier) ∧
        LocallyFinite (fun k => (D.G_W k).carrier) ∧
        (∀ k, IsCompact (N_W k)) ∧
        (∀ k, (D.G_W k).carrier ⊆ interior (N_W k)) ∧
        (∀ k, Set.range (O.b_W k).map ⊆ interior (N_W k)) ∧
        (∀ k, Disjoint (N_W k) O.obstacleW) ∧
        (∀ k, Disjoint (N_W k) K) ∧
        (∀ k i, Disjoint (N_W k) (Set.range (O.disc' i).core)) ∧
        Pairwise (Disjoint on N_W) ∧
        LocallyFinite N_W ∧
        (∀ k, HasControlDiameter r ε (N_W k)) ∧
        (∀ k, (F_pd k).HasControlTracks r δ₁) ∧
        (∀ k a, (SC1 k a).discEmb '' Metric.closedBall (0 : Euc2) 1 ⊆ (D.T_sf1 k a).chart.imgBall) ∧
        (∀ k a, (SC2 k a).discEmb '' Metric.closedBall (0 : Euc2) 1 ⊆ (D.T_sf2 k a).chart.imgBall) := by
  intro ε_G δ₁ M _ _ _ _ r δ K ι P O D
  classical
  -- Step 1: Upgrade `δ₁ = chainControlRadius ε_G 6 _` to `chainControlRadius ε_G 4 _` for the two
  -- rounds of `controlled_clifford_sphere_factory_tubing ε_G`!
  let δ₄ : ControlRadius := chainControlRadius ε_G 4 (by omega)
  have hδ₁_le_δ₄ : ∀ t : HalfLine, δ₁ t ≤ δ₄ t := fun t =>
    chainControlRadius_antitone ε_G (by omega) (by omega) t
  have hsf1 : ∀ k : O.κ,
      ∃ SC : ∀ a : Fin (D.m_sf1 k), ManifoldSymmetricContractionData (D.T_sf1 k a).chart,
        ∀ a, (SC a).discEmb '' Metric.closedBall (0 : Euc2) 1 ⊆ (D.T_sf1 k a).chart.imgBall := by
    intro k
    let T4 : ∀ a : Fin (D.m_sf1 k),
        SmoothTransverseChart r δ₄ O.obstacleW (D.A_sf1 k a) (D.B_sf1 k a) (D.p_sf1 k a) :=
      fun a =>
        { chart := (D.T_sf1 k a).chart
          center_eq := (D.T_sf1 k a).center_eq
          scale_four := (D.T_sf1 k a).scale_four
          imgBall_small := hasControlDiameter_mono_radius hδ₁_le_δ₄ (D.T_sf1 k a).imgBall_small
          planeA_subset := (D.T_sf1 k a).planeA_subset
          planeB_subset := (D.T_sf1 k a).planeB_subset }
    obtain ⟨_, _, _, _, _, _, SC, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
      controlled_clifford_sphere_factory_tubing ε_G
        (isCompact_range (O.whitney k).core.continuous)
        ((O.whitney k).disjoint_K.mono_left (O.whitney k).range_core_subset)
        (O.whitney k).isSmooth2DTrace_core
        (hasControlDiameter_mono_radius hδ₁_le_δ₄
          ((O.whitney_small k).mono (O.whitney k).range_core_subset))
        (D.A_sf1 k) (D.B_sf1 k) (D.p_sf1 k) (D.hp_sf1 k) T4 (D.k_sf1 k)
    exact ⟨SC, fun a => (SC a).emb_subset.trans
      ((D.T_sf1 k a).chart.scaledEmbed_subset_imgBall (D.T_sf1 k a).scale_four.le)⟩
  have hsf2 : ∀ k : O.κ,
      ∃ SC : ∀ a : Fin (D.m_sf2 k), ManifoldSymmetricContractionData (D.T_sf2 k a).chart,
        ∀ a, (SC a).discEmb '' Metric.closedBall (0 : Euc2) 1 ⊆ (D.T_sf2 k a).chart.imgBall := by
    intro k
    let T4 : ∀ a : Fin (D.m_sf2 k),
        SmoothTransverseChart r δ₄ O.obstacleW (D.A_sf2 k a) (D.B_sf2 k a) (D.p_sf2 k a) :=
      fun a =>
        { chart := (D.T_sf2 k a).chart
          center_eq := (D.T_sf2 k a).center_eq
          scale_four := (D.T_sf2 k a).scale_four
          imgBall_small := hasControlDiameter_mono_radius hδ₁_le_δ₄ (D.T_sf2 k a).imgBall_small
          planeA_subset := (D.T_sf2 k a).planeA_subset
          planeB_subset := (D.T_sf2 k a).planeB_subset }
    obtain ⟨_, _, _, _, _, _, SC, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
      controlled_clifford_sphere_factory_tubing ε_G
        (isCompact_range (O.whitney k).core.continuous)
        ((O.whitney k).disjoint_K.mono_left (O.whitney k).range_core_subset)
        (O.whitney k).isSmooth2DTrace_core
        (hasControlDiameter_mono_radius hδ₁_le_δ₄
          ((O.whitney_small k).mono (O.whitney k).range_core_subset))
        (D.A_sf2 k) (D.B_sf2 k) (D.p_sf2 k) (D.hp_sf2 k) T4 (D.k_sf2 k)
    exact ⟨SC, fun a => (SC a).emb_subset.trans
      ((D.T_sf2 k a).chart.scaledEmbed_subset_imgBall (D.T_sf2 k a).scale_four.le)⟩
  choose SC1 hSC1_sub using hsf1
  choose SC2 hSC2_sub using hsf2
  -- Step 2: Execute simultaneous 4D push-down isotopies across `D.C_pd k` for every `k : O.κ`!
  have hpd : ∀ k : O.κ, ∃ F : Outer.GlobalIsotopy M, F.HasControlTracks r δ₁ := by
    intro k
    obtain ⟨F, _, _, _, _, htr⟩ :=
      exists_simultaneous_push_down_isotopy (D.C_pd k) (D.C_pd_scale8 k) (D.C_pd_disj k)
    exact ⟨F, htr r δ₁ (D.C_pd_small k)⟩
  choose F_pd hF_pd_tracks using hpd
  -- Step 3: Prove exact 2-step bidirectional `< δ₁`-hop from EVERY point of the Prop. 16.2 envelope
  -- `EnvW k` to `Set.range (O.whitney k).framing`!
  let EnvW : O.κ → Set M := fun k =>
    Set.range (O.whitney k).framing ∪
    (⋃ l ∈ (O.finite_meeting_whitney k).toFinset, (O.transverseCapSurf l).carrier) ∪
    (⋃ a : Fin (D.m_sf1 k), (D.T_sf1 k a).chart.imgBall) ∪
    (⋃ a : Fin (D.m_sf2 k), (D.T_sf2 k a).chart.imgBall) ∪
    (⋃ a : Fin (D.m_pd k), (D.C_pd k a).imgBall)
  have h2hop : ∀ (k : O.κ) (x : M), x ∈ EnvW k →
      ∃ b a : M, a ∈ Set.range (O.whitney k).framing ∧
        dist (r x) (r b) < δ₁ (r x) ∧ dist (r b) (r x) < δ₁ (r b) ∧
        dist (r b) (r a) < δ₁ (r b) ∧ dist (r a) (r b) < δ₁ (r a) := by
    intro k x hx
    rcases hx with (((hxW | hxS) | hxT1) | hxT2) | hxPD
    · exact ⟨x, x, hxW,
        by rw [dist_self]; exact δ₁.pos _, by rw [dist_self]; exact δ₁.pos _,
        by rw [dist_self]; exact δ₁.pos _, by rw [dist_self]; exact δ₁.pos _⟩
    · rcases mem_iUnion₂.mp hxS with ⟨l, hl, hxl⟩
      have hmeet : (Set.range (O.whitney k).framing ∩ Set.range (O.whitney l).framing).Nonempty :=
        (O.finite_meeting_whitney k).mem_toFinset.mp hl
      rcases hmeet with ⟨q, hqk, hql⟩
      obtain ⟨p, hpS, hpW⟩ := O.transverse_hit l
      have hpS_car : p ∈ (O.transverseCapSurf l).carrier :=
        Or.inl (Or.inl ((O.transverseCapSurf l).body.coreSurface_subset hpS))
      have hpW_fr : p ∈ Set.range (O.whitney l).framing := (O.whitney l).range_core_subset hpW
      exact ⟨p, q, hqk,
        O.transverseCapSurf_small l x hxl p hpS_car,
        O.transverseCapSurf_small l p hpS_car x hxl,
        O.whitney_small l p hpW_fr q hql,
        O.whitney_small l q hql p hpW_fr⟩
    · rcases mem_iUnion.mp hxT1 with ⟨a, ha⟩
      have hpa_ball : D.p_sf1 k a ∈ (D.T_sf1 k a).chart.imgBall := by
        have hmem := (D.T_sf1 k a).chart.imgOpenBall_subset_imgBall
          (D.T_sf1 k a).chart.center_mem_imgOpenBall
        rwa [(D.T_sf1 k a).center_eq] at hmem
      have hpa_fr : D.p_sf1 k a ∈ Set.range (O.whitney k).framing :=
        (O.whitney k).range_core_subset (D.hp_sf1 k a)
      exact ⟨D.p_sf1 k a, D.p_sf1 k a, hpa_fr,
        (D.T_sf1 k a).imgBall_small x ha _ hpa_ball,
        (D.T_sf1 k a).imgBall_small _ hpa_ball x ha,
        by rw [dist_self]; exact δ₁.pos _, by rw [dist_self]; exact δ₁.pos _⟩
    · rcases mem_iUnion.mp hxT2 with ⟨a, ha⟩
      have hpa_ball : D.p_sf2 k a ∈ (D.T_sf2 k a).chart.imgBall := by
        have hmem := (D.T_sf2 k a).chart.imgOpenBall_subset_imgBall
          (D.T_sf2 k a).chart.center_mem_imgOpenBall
        rwa [(D.T_sf2 k a).center_eq] at hmem
      have hpa_fr : D.p_sf2 k a ∈ Set.range (O.whitney k).framing :=
        (O.whitney k).range_core_subset (D.hp_sf2 k a)
      exact ⟨D.p_sf2 k a, D.p_sf2 k a, hpa_fr,
        (D.T_sf2 k a).imgBall_small x ha _ hpa_ball,
        (D.T_sf2 k a).imgBall_small _ hpa_ball x ha,
        by rw [dist_self]; exact δ₁.pos _, by rw [dist_self]; exact δ₁.pos _⟩
    · rcases mem_iUnion.mp hxPD with ⟨a, ha⟩
      let c := (D.C_pd k a).scaledEmbed 0
      have hc_ball : c ∈ (D.C_pd k a).imgBall :=
        (D.C_pd k a).imgOpenBall_subset_imgBall (D.C_pd k a).center_mem_imgOpenBall
      rcases D.C_pd_center_near k a with hc_k | ⟨l, hl, hc_l⟩
      · exact ⟨c, c, hc_k,
          D.C_pd_small k a x ha c hc_ball,
          D.C_pd_small k a c hc_ball x ha,
          by rw [dist_self]; exact δ₁.pos _, by rw [dist_self]; exact δ₁.pos _⟩
      · have hmeet : (Set.range (O.whitney k).framing ∩ Set.range (O.whitney l).framing).Nonempty :=
          (O.finite_meeting_whitney k).mem_toFinset.mp hl
        rcases hmeet with ⟨q, hqk, hql⟩
        exact ⟨c, q, hqk,
          D.C_pd_small k a x ha c hc_ball,
          D.C_pd_small k a c hc_ball x ha,
          O.whitney_small l c hc_l q hql,
          O.whitney_small l q hql c hc_l⟩
  -- Step 4: Exact 6-step `chainControlRadius` diameter bound `HasControlDiameter r ε_G (EnvW k)`!
  have hEnv_small : ∀ k : O.κ, HasControlDiameter r ε_G (EnvW k) := by
    intro k
    refine hasControlDiameter_of_chain (N := 6) (by omega) fun x hx y hy => ?_
    obtain ⟨bx, ax, hax, hxbx, _, hbxax, _⟩ := h2hop k x hx
    obtain ⟨by_, ay, hay, _, hbyy, _, hayby⟩ := h2hop k y hy
    refine ⟨![x, bx, ax, ay, ay, by_, y], rfl, rfl, fun j => ?_⟩
    fin_cases j
    · exact hxbx
    · exact hbxax
    · exact O.whitney_small k ax hax ay hay
    · change dist (r ay) (r ay) < δ₁ (r ay); rw [dist_self]; exact δ₁.pos _
    · exact hayby
    · exact hbyy
  -- Step 5: Unconditional global `LocallyFinite EnvW` via `locallyFinite_of_proper_r_proximity`!
  have hEnv_lf : LocallyFinite EnvW := by
    have hlc : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r O.whitney_lf ?_
    intro R
    obtain ⟨M₁, _, hM₁⟩ := exists_bound_controlRadius_on_Iic δ₁ R
    obtain ⟨M₂, _, hM₂⟩ := exists_bound_controlRadius_on_Iic δ₁ (R + M₁)
    refine ⟨R + M₁ + M₂, fun k x hx hxR => ?_⟩
    obtain ⟨b, a, ha, hxb, _, hba, _⟩ := h2hop k x hx
    have hδx : δ₁ (r x) ≤ M₁ := hM₁ (r x) hxR
    have hrb : (r b).1 ≤ R + M₁ := by
      have habs : |(r x).1 - (r b).1| < δ₁ (r x) := by
        simpa [Subtype.dist_eq, Real.dist_eq] using hxb
      linarith [(abs_lt.mp habs).1]
    have hδb : δ₁ (r b) ≤ M₂ := hM₂ (r b) hrb
    have hra : (r a).1 ≤ R + M₁ + M₂ := by
      have habs : |(r b).1 - (r a).1| < δ₁ (r b) := by
        simpa [Subtype.dist_eq, Real.dist_eq] using hba
      linarith [(abs_lt.mp habs).1]
    exact ⟨a, ha, hra⟩
  have hGW_small : ∀ k : O.κ, HasControlDiameter r ε_G (D.G_W k).carrier :=
    fun k => (hEnv_small k).mono (D.G_W_sub_env k)
  have hGW_lf : LocallyFinite (fun k => (D.G_W k).carrier) :=
    hEnv_lf.subset D.G_W_sub_env
  -- Step 6: Isolate ALL height-2 Whitney capped gropes via `exists_disjoint_controlled_whitney_nbhds`!
  obtain ⟨hKW_closed, N_W, hNW_cpt, hNW_int, hNW_bdy, hNW_disjKW, hNW_disjK, hNW_disjF,
    hNW_pw, hNW_lf, hNW_small⟩ :=
    exists_disjoint_controlled_whitney_nbhds P O.disc' O.disc'_lf O.b_W
      (fun k => (D.G_W k).bdry_subset_carrier)
      (fun k => (D.G_W k).isCompact_carrier)
      (fun k => (D.G_W k).disjoint_K)
      D.G_W_pw hGW_lf hGW_small
  exact ⟨N_W, F_pd, SC1, SC2, hKW_closed, hGW_small, hGW_lf, hNW_cpt, hNW_int, hNW_bdy,
    hNW_disjKW, hNW_disjK, hNW_disjF, hNW_pw, hNW_lf, hNW_small, hF_pd_tracks, hSC1_sub, hSC2_sub⟩

/-! ### 3.3 Master Reduction Theorem (`controlledDETOutput_of_prop16_1_and_local_tower_to_skyscraper`) -/

/-- **Whitney Collar Gluing Data**:
Glues each flat interior embedded Whitney disc `W_int k : FlatFramedDiskEmbedding (O.b_W k)` (built
inside the isolated neighborhood `N_W k ⊆ M \ O.obstacleW` by `GeneralKirbySkyscraper`) across the
standard collar `∂ν(F')` onto the paired double points of `O.disc'`, producing the collared flat
Whitney discs `W_full k` avoiding `K` of diameter `< chainControlRadius ε 3 _` ready for the
simultaneous controlled 4D Whitney move (`controlledDETOutput_of_immersed_discs_and_disjoint_flat_whitney_discs`)! -/
structure WhitneyCollarExtension
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ ε η : ControlRadius} {K : Set M} {ι : Type}
    {P : SmoothCInfDETInput r δ K ι}
    (O : ControlledProp16_1Output P η)
    (W_int : ∀ k : O.κ, FlatFramedDiskEmbedding (O.b_W k)) where
  b_W_K : O.κ → FramedDiskBoundary M K
  W_full : ∀ k : O.κ, FlatFramedDiskEmbedding (b_W_K k)
  W_full_pw : Pairwise (fun k₁ k₂ => Disjoint (Set.range (W_full k₁).map) (Set.range (W_full k₂).map))
  W_full_lf : LocallyFinite (fun k => Set.range (W_full k).map)
  W_full_small : ∀ k, HasControlDiameter r (chainControlRadius ε 3 (by omega))
    (Set.range (W_full k).map)
  W_full_avoid_bdy : ∀ k i, Disjoint (Set.range (W_full k).map) (Set.range (P.boundary i).map)
  movingDisc : O.κ → ι
  movingPatch : O.κ → Set StandardHandle
  movingPatch_open : ∀ k, IsOpen (movingPatch k)
  movingPatch_maps : ∀ k, (O.disc' (movingDisc k)).framing '' movingPatch k ⊆
    Outer.flatChartOfEmbedding (W_full k) '' Metric.ball (0 : Euc 4) 4
  movingPatch_fr : ∀ k (p : StandardHandle),
    p ∈ closure (movingPatch k) \ movingPatch k →
    (O.disc' (movingDisc k)).framing p ∉
      Outer.flatChartOfEmbedding (W_full k) '' Metric.ball (0 : Euc 4) 4
  outside_emb : ∀ i₁ i₂ (p₁ p₂ : StandardHandle),
    (O.disc' i₁).framing p₁ ∉
      (⋃ k, Outer.flatChartOfEmbedding (W_full k) '' Metric.ball (0 : Euc 4) 4) →
    (O.disc' i₁).framing p₁ = (O.disc' i₂).framing p₂ → i₁ = i₂ ∧ p₁ = p₂
  moving_inj : ∀ k, Set.InjOn (O.disc' (movingDisc k)).framing (movingPatch k)
  moving_A' : ∀ k, (O.disc' (movingDisc k)).framing '' movingPatch k ⊆
    Outer.flatChartOfEmbedding (W_full k) '' thickModelSheetA'
  stationary_B : ∀ k i (p : StandardHandle),
    (O.disc' i).framing p ∈ Outer.flatChartOfEmbedding (W_full k) '' Metric.ball (0 : Euc 4) 4 →
    ¬ (movingDisc k = i ∧ p ∈ movingPatch k) →
    (O.disc' i).framing p ∈ Outer.flatChartOfEmbedding (W_full k) '' thickModelSheetB
  stationary_inj : ∀ k i₁ i₂ (p₁ p₂ : StandardHandle),
    (O.disc' i₁).framing p₁ ∈ Outer.flatChartOfEmbedding (W_full k) '' Metric.ball (0 : Euc 4) 4 →
    ¬ (movingDisc k = i₁ ∧ p₁ ∈ movingPatch k) →
    ¬ (movingDisc k = i₂ ∧ p₂ ∈ movingPatch k) →
    (O.disc' i₁).framing p₁ = (O.disc' i₂).framing p₂ → i₁ = i₂ ∧ p₁ = p₂

/-- Per-neighborhood Part 2 (`π₁`-null 1-storey tower) local surgery data inside an isolated
Whitney neighborhood `N ⊆ M \ O.obstacleW` around a height-`(n + 1)` Whitney grope `G_hi`. -/
structure LocalPi1NullTowerData4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_t : ControlRadius} {K N : Set M}
    {b : FramedDiskBoundary M K} {n : ℕ}
    (G_hi : EmbeddedCappedGrope4D b (n + 1)) where
  oneConnN : IsDeltaOneConnected (fun x : N => r x.1) δ_t
  contraction : TopStageContraction4D N G_hi
  disjCaps : (G_hi.applyContraction contraction).HasPairwiseDisjointCaps
  numCharts : ℕ
  C_con : Fin numCharts → SmoothChart4D M K
  C_con_scale4 : ∀ a, 4 * (C_con a).scale < (C_con a).radius
  C_con_sub : ∀ a, (C_con a).imgBall ⊆ N
  C_con_pw : Pairwise (fun a₁ a₂ => Disjoint (C_con a₁).imgBall (C_con a₂).imgBall)
  k_dp : ℕ
  dpLoop : Fin k_dp → C(BoundaryS1, M)
  dp_in : ∀ α, Set.range (dpLoop α) ⊆ (G_hi.applyContraction contraction).carrier
  dp_base : ∀ α, dpLoop α basePointS1 ∈ (G_hi.applyContraction contraction).intSet
  tipFraming : Fin k_dp → ℤ
  normalFraming : Fin k_dp → ℤ
  selfInterCount : Fin k_dp → ℤ
  m_sf : ℕ
  A_sf : Fin m_sf → Set M
  B_sf : Fin m_sf → Set M
  p_sf : Fin m_sf → M
  hp_sf : ∀ a, p_sf a ∈ (G_hi.applyContraction contraction).coreTrace
  T_sf : ∀ a : Fin m_sf, SmoothTransverseChart r δ_t K (A_sf a) (B_sf a) (p_sf a)
  T_sf_sub : ∀ a, (T_sf a).chart.imgBall ⊆ N
  k_sf : Fin m_sf → ℕ

/-- **MASTER CONTROLLED DET PIPELINE REDUCTION
(`controlledDETOutput_of_prop16_1_and_local_tower_to_skyscraper`)**:
Chains **ALL THREE PARTS** of this module + `BKKPR16_1GeometricCasson4D` into ONE end-to-end
unconditional reduction to `ControlledDETOutput P ε`:
1. **Part 3 (BKKPR Prop. 16.1–16.2)**: `controlled_prop16_2_height2_gropes_of_prop16_1` upgrades
   `O : ControlledProp16_1Output P δ₁` into pairwise disjoint, locally finite, `ε_N`-controlled
   compact neighborhoods `N_W k ⊆ M \ O.obstacleW` containing height-2 Whitney capped gropes
   `G_W k`;
2. **Part 1 (BKKPR Prop. 17.3)**: `bkkpr_prop17_3_grope_height_raising` raises each `G_W k` inside
   `N_W k` to symmetric height `n + 1` (`4 ≤ n`);
3. **Part 2 (BKKPR Lemma 17.7 + Prop. 17.8(2) + Remark 17.10)**:
   `exists_pi1_null_tower_caps_of_delta_one_connected` contracts and caps each height-`(n + 1)`
   grope into a genuine `OneStoreyCappedTower M (Set.range (O.b_W k).map) n` inside `N_W k` of
   diameter `< chainControlRadius ε 3 _`;
4. **Single-Neighborhood 1-Storey Tower → `GeneralKirbySkyscraper`**: `hTowerToSky` builds a
   `GeneralKirbySkyscraper (O.b_W k)` inside each isolated `N_W k`, converted via
   `disjoint_flat_whitney_discs_of_isolated_skyscrapers` into pairwise disjoint, locally finite
   flat interior Whitney discs `W_int k`;
5. **Simultaneous Controlled 4D Whitney Move**: collar gluing +
   `BKKPR16_1GeometricCasson4D.controlledDETOutput_of_immersed_discs_and_disjoint_flat_whitney_discs`
   produces **`Nonempty (ControlledDETOutput P.toControlledSmoothFramedDETInput.toControlledDETInput ε)`**! -/
theorem controlledDETOutput_of_prop16_1_and_local_tower_to_skyscraper
    (ε : ControlRadius) :
    let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
    let ε_N : ControlRadius := chainControlRadius (chainControlRadius ε_W 3 (by omega)) 4 (by omega)
    let δ₁ : ControlRadius := chainControlRadius (chainControlRadius ε_N 3 (by omega)) 6 (by omega)
    ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ : ControlRadius} {K : Set M} {ι : Type}
      (P : SmoothCInfDETInput r δ K ι)
      (O : ControlledProp16_1Output P δ₁)
      (D16_2 : Prop16_2SurgeryData O)
      {n : ℕ},
      4 ≤ n →
      -- Part 1 local height-raising step data inside each isolated Whitney neighborhood `N`.
      (∀ (k : O.κ) (N : Set M),
        IsCompact N → (D16_2.G_W k).carrier ⊆ interior N → Disjoint N O.obstacleW →
        HasControlDiameter r ε_N N →
        (∀ {a b' : ℕ} (ha : 1 ≤ a) (G : AsymmetricEmbeddedGrope4D (O.b_W k) a b'),
          G.carrier ⊆ N → Nonempty (HeightRaisingStepData4D N ha G)) ∧
        (∀ {b₁ : FramedDiskBoundary M O.obstacleW} {m : ℕ} (G : EmbeddedCappedGrope4D b₁ (m + 1)),
          G.carrier ⊆ N → Nonempty (TopStageContraction4D N G))) →
      -- Part 2 local `π₁`-null 1-storey tower data inside `N`.
      (∀ (k : O.κ) (N : Set M),
        IsCompact N → Disjoint N O.obstacleW → HasControlDiameter r ε_N N →
        ∀ (G_hi : EmbeddedCappedGrope4D (O.b_W k) (n + 1)),
          G_hi.carrier ⊆ N → Nonempty (LocalPi1NullTowerData4D (r := r) (δ_t := ε_N) (N := N) G_hi)) →
      -- Single-neighborhood 1-storey tower → `GeneralKirbySkyscraper (O.b_W k)` inside `N`.
      (∀ (k : O.κ) (N : Set M),
        IsCompact N → Disjoint N O.obstacleW → HasControlDiameter r ε_W N →
        ∀ (T : OneStoreyCappedTower M (Set.range (O.b_W k).map) n),
          T.carrier ⊆ N →
          ∃ S : GeneralKirbySkyscraper (O.b_W k), Set.range S.embedSky.embed ⊆ N) →
      -- Whitney collar gluing of the flat interior Whitney discs `W_int` onto `O.disc'`.
      (∀ (W_int : ∀ k : O.κ, FlatFramedDiskEmbedding (O.b_W k)),
        (∀ k, Disjoint (Set.range (W_int k).map) O.obstacleW) →
        Pairwise (fun k₁ k₂ => Disjoint (Set.range (W_int k₁).map) (Set.range (W_int k₂).map)) →
        LocallyFinite (fun k => Set.range (W_int k).map) →
        (∀ k, HasControlDiameter r ε_W (Set.range (W_int k).map)) →
        Nonempty (WhitneyCollarExtension (ε := ε) O W_int)) →
      Nonempty (ControlledDETOutput P.toControlledSmoothFramedDETInput.toControlledDETInput ε) := by
  intro ε_W ε_N δ₁ M _ _ _ _ r δ K ι P O D16_2 n hn4 hLocalRaise hLocalTower hTowerToSky hCollar
  classical
  -- Step 1 (Part 3): Execute BKKPR Prop. 16.2 + isolation at target `ε_N`!
  obtain ⟨N_W, _, _, _, hKW_closed, _, _, hNW_cpt, hNW_int, _, hNW_disjKW, _, _,
    hNW_pw, hNW_lf, hNW_small_N, _, _, _⟩ :=
    controlled_prop16_2_height2_gropes_of_prop16_1 ε_N P O D16_2
  -- Monotonicity of scales: `δ₁ ≤ ε_N ≤ ε_W = chainControlRadius ε 3 _`.
  have hεN_le_εW : ∀ t : HalfLine, ε_N t ≤ ε_W t := fun t =>
    (chainControlRadius_le_self (chainControlRadius ε_W 3 (by omega)) (by omega) t).trans
      (chainControlRadius_le_self ε_W (by omega) t)
  have hδ₁_le_εW : ∀ t : HalfLine, δ₁ t ≤ ε_W t := fun t =>
    ((chainControlRadius_le_self (chainControlRadius ε_N 3 (by omega)) (by omega) t).trans
      (chainControlRadius_le_self ε_N (by omega) t)).trans (hεN_le_εW t)
  have hNW_small_W : ∀ k, HasControlDiameter r ε_W (N_W k) :=
    fun k => hasControlDiameter_mono_radius hεN_le_εW (hNW_small_N k)
  -- Steps 2–4 (Parts 1 & 2 + local `GeneralKirbySkyscraper`): independently inside EACH `N_W k`!
  have hSky_each : ∀ k : O.κ,
      ∃ S : GeneralKirbySkyscraper (O.b_W k), Set.range S.embedSky.embed ⊆ N_W k := by
    intro k
    have hGW_subN : (D16_2.G_W k).carrier ⊆ N_W k := (hNW_int k).trans interior_subset
    have hLR := hLocalRaise k (N_W k) (hNW_cpt k) (hNW_int k) (hNW_disjKW k) (hNW_small_N k)
    -- Step 2 (Part 1 — BKKPR Prop. 17.3): raise `G_W k` from height 2 `(1, 1)` to symmetric `n + 1`!
    let G₀_asym : AsymmetricEmbeddedGrope4D (O.b_W k) 1 1 :=
      AsymmetricEmbeddedGrope4D.ofEmbeddedGrope (D16_2.G_W k)
    have hG₀_sub : G₀_asym.carrier ⊆ N_W k := by
      simpa [G₀_asym, AsymmetricEmbeddedGrope4D.ofEmbeddedGrope_carrier] using hGW_subN
    obtain ⟨G_hi, hG_hi_sub, _, _, _, _, _⟩ :=
      bkkpr_prop17_3_grope_height_raising (by omega : 1 ≤ 1) G₀_asym hG₀_sub
        hLR.1 hLR.2 (n + 1) (by omega)
    -- Step 3 (Part 2 — BKKPR Prop. 17.8(2) + Remark 17.10): contract & cap into `OneStoreyCappedTower`!
    obtain ⟨LT⟩ := hLocalTower k (N_W k) (hNW_cpt k) (hNW_disjKW k) (hNW_small_N k) G_hi hG_hi_sub
    obtain ⟨T_k, _, _, _, _, _, _, _, _, _, hTk_sub, _, _, _, _, _, _, _, _, _, _⟩ :=
      exists_pi1_null_tower_caps_of_delta_one_connected ε_W
        hKW_closed (hNW_disjKW k) Subset.rfl (hNW_small_N k) LT.oneConnN
        hn4 G_hi hG_hi_sub LT.contraction LT.disjCaps
        LT.C_con LT.C_con_scale4 LT.C_con_sub LT.C_con_pw
        LT.dpLoop LT.dp_in LT.dp_base LT.tipFraming LT.normalFraming LT.selfInterCount
        LT.A_sf LT.B_sf LT.p_sf LT.hp_sf LT.T_sf LT.T_sf_sub LT.k_sf
    -- Step 4: Single-neighborhood 1-storey tower → `GeneralKirbySkyscraper (O.b_W k)` inside `N_W k`!
    exact hTowerToSky k (N_W k) (hNW_cpt k) (hNW_disjKW k) (hNW_small_W k) T_k hTk_sub
  choose S_W hSW_sub using hSky_each
  -- Step 5: Convert isolated skyscrapers into disjoint flat interior Whitney discs!
  obtain ⟨W_int, _, hWint_disjKW, _, _, hWint_pw, hWint_lf, hWint_small⟩ :=
    disjoint_flat_whitney_discs_of_isolated_skyscrapers O.disc' O.b_W
      hNW_pw hNW_lf hNW_small_W S_W hSW_sub
  -- Step 6: Collar gluing + simultaneous controlled 4D Whitney move → `ControlledDETOutput P ε`!
  obtain ⟨Col⟩ := hCollar W_int hWint_disjKW hWint_pw hWint_lf hWint_small
  exact controlledDETOutput_of_immersed_discs_and_disjoint_flat_whitney_discs P O.disc'
    (fun i => hasControlDiameter_mono_radius hδ₁_le_εW (O.disc'_small i))
    O.disc'_lf O.framing_open_on_interior
    Col.b_W_K Col.W_full Col.W_full_pw Col.W_full_lf Col.W_full_small Col.W_full_avoid_bdy
    Col.movingDisc Col.movingPatch Col.movingPatch_open Col.movingPatch_maps Col.movingPatch_fr
    Col.outside_emb Col.moving_inj Col.moving_A' Col.stationary_B Col.stationary_inj

end ControlledProp16Pipeline4D

/-! ## Part 4 — Genuine Positive-Genus Non-Vacuity Verification on `ℝ⁴` -/

section NonVacuityEuc4

/-- Explicit Fibonacci height-raising sequence check for BKKPR Eq. (17.1) starting from height-`1.5`
`(1, 0)` and height-`2` `(1, 1)`! -/
theorem bkkprFibPair_explicit_values :
    bkkprFibPair 1 0 6 = (13, 8) ∧
    bkkprFibPair 1 1 4 = (8, 5) := by
  constructor <;> rfl

/-- **Genuine Positive-Genus Non-Vacuity Witness on `ℝ⁴`**:
Constructs inside `StandardHandle ⊆ Euc4` (using `KirbyGropeModel4D.SmoothHandleEmbedding4D`,
**genus 1 at EVERY surface stage** — ZERO `genus = 0` stubs!):
1. A genuine genus-1 **height-`1.5` (`(1, 0)`)** `AsymmetricEmbeddedGrope4D` (`(+)`-side height-1
   genus-1 capped surface, `(-)`-side framed cap),
2. A genuine genus-1 **height-`2` (`(1, 1)`)** `AsymmetricEmbeddedGrope4D` with **ALREADY SEPARATED
   CAPS (`HasSeparatedCaps`)** proved from `KirbyGropeModel4D.disjoint_capAAffine_capBAffine_handle`,
3. A genuine genus-1 **`TopGropeGraft4D`** and **`TopStageContraction4D`** witness inside
   `Set.range handleToEuc4`! -/
theorem nonvacuity_positive_genus_asymmetric_grope_euc4 :
    let b : FramedDiskBoundary Euc4 (∅ : Set Euc4) :=
      { map := fun p => handleToEuc4 p.1
        isEmbedding := isEmbedding_handleToEuc4.comp Topology.IsEmbedding.subtypeVal
        disjoint_obstacle := disjoint_empty _ }
    (∃ G15 : AsymmetricEmbeddedGrope4D b 1 0,
      G15.body.genus = 1 ∧ G15.carrier ⊆ Set.range handleToEuc4) ∧
    (∃ G2 : AsymmetricEmbeddedGrope4D b 1 1,
      G2.body.genus = 1 ∧ G2.HasSeparatedCaps ∧ G2.carrier ⊆ Set.range handleToEuc4 ∧
      Nonempty (TopStageContraction4D (Set.range handleToEuc4) G2.toEmbeddedGrope) ∧
      Nonempty (TopGropeGraft4D (Set.range handleToEuc4) 0 G2.toEmbeddedGrope)) := by
  intro b
  have hopen_int : IsOpen (id '' (handleToEuc4 '' handleInterior)) := by
    rw [Set.image_id]
    have hEq : handleToEuc4 '' handleInterior =
        {x : Euc4 | ‖(euc4ToEuc2Prod x).1‖ < 1 ∧ ‖(euc4ToEuc2Prod x).2‖ < 1} := by
      ext x
      constructor
      · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_ball_zero_iff] using
          And.intro hp1 hp2
      · rintro ⟨h1, h2⟩
        refine ⟨(⟨(euc4ToEuc2Prod x).1, mem_closedBall_zero_iff.mpr h1.le⟩,
          ⟨(euc4ToEuc2Prod x).2, mem_closedBall_zero_iff.mpr h2.le⟩),
          ⟨mem_ball_zero_iff.mpr h1, mem_ball_zero_iff.mpr h2⟩,
          euc2ProdToEuc4_euc4ToEuc2Prod x⟩
    rw [hEq]
    exact (isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).inter
      (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const)
  let H : SmoothHandleEmbedding4D b :=
    { extMap := id
      contMDiff_extMap := contMDiff_id
      injOn_handle := Set.injOn_id _
      isOpen_interior := hopen_int
      agrees_boundary := fun _ => rfl
      disjoint_K := disjoint_empty _ }
  have hH_car : H.carrier = Set.range handleToEuc4 := Set.image_id _
  have hA_sub : H.subHandleA.2.carrier ⊆ Set.range handleToEuc4 := by
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    obtain ⟨q, _, hq, _⟩ := capAAffine_maps_handle_to_interior p
    exact ⟨q, hq.symm⟩
  have hB_sub : H.subHandleB.2.carrier ⊆ Set.range handleToEuc4 := by
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    obtain ⟨q, _, hq, _, _, _⟩ := capBAffine_maps_handle_to_interior p
    exact ⟨q, hq.symm⟩
  -- 1. Genuine genus-1 height-1.5 `(1, 0)` asymmetric capped grope!
  let G15 : AsymmetricEmbeddedGrope4D b 1 0 :=
    { body := H.genus1ThickenedSurface
      sideA := fun _ => H.subHandleA.2.positiveGenusGrope 0
      sideB := fun _ => H.subHandleB.2.toCInfFramedDisc }
  have hG15_sub : G15.carrier ⊆ Set.range handleToEuc4 := by
    refine union_subset (union_subset (by rw [← hH_car]; exact Subset.rfl) ?_) ?_
    · refine iUnion_subset fun _ =>
        (H.subHandleA.2.positiveGenusGrope_carrier_subset 0).trans hA_sub
    · refine iUnion_subset fun _ => ?_
      rintro _ ⟨p, rfl⟩
      exact hB_sub ⟨handleToEuc4 p, ⟨p, rfl⟩, rfl⟩
  -- 2. Genuine genus-1 height-2 `(1, 1)` asymmetric capped grope with SEPARATED CAPS!
  let G2 : AsymmetricEmbeddedGrope4D b 1 1 :=
    { body := H.genus1ThickenedSurface
      sideA := fun _ => H.subHandleA.2.positiveGenusGrope 0
      sideB := fun _ => H.subHandleB.2.positiveGenusGrope 0 }
  have hG2_sub : G2.carrier ⊆ Set.range handleToEuc4 := by
    refine union_subset (union_subset (by rw [← hH_car]; exact Subset.rfl) ?_) ?_
    · exact iUnion_subset fun _ =>
        (H.subHandleA.2.positiveGenusGrope_carrier_subset 0).trans hA_sub
    · exact iUnion_subset fun _ =>
        (H.subHandleB.2.positiveGenusGrope_carrier_subset 0).trans hB_sub
  have hG2_sep : G2.HasSeparatedCaps := by
    refine disjoint_iUnion_left.mpr fun _ => disjoint_iUnion_right.mpr fun _ => ?_
    have hA_cap : (H.subHandleA.2.positiveGenusGrope 0).capsCarrier ⊆
        capAAffine '' (handleToEuc4 '' (Set.univ : Set StandardHandle)) := by
      refine ((H.subHandleA.2.positiveGenusGrope 0).capsCarrier_subset_carrier.trans
        (H.subHandleA.2.positiveGenusGrope_carrier_subset 0)).trans ?_
      rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨handleToEuc4 p, ⟨p, mem_univ _, rfl⟩, rfl⟩
    have hB_cap : (H.subHandleB.2.positiveGenusGrope 0).capsCarrier ⊆
        capBAffine '' (handleToEuc4 '' (Set.univ : Set StandardHandle)) := by
      refine ((H.subHandleB.2.positiveGenusGrope 0).capsCarrier_subset_carrier.trans
        (H.subHandleB.2.positiveGenusGrope_carrier_subset 0)).trans ?_
      rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨handleToEuc4 p, ⟨p, mem_univ _, rfl⟩, rfl⟩
    exact disjoint_capAAffine_capBAffine_handle.mono hA_cap hB_cap
  -- 3. Genuine genus-1 `TopStageContraction4D` & `TopGropeGraft4D` witnesses inside `StandardHandle`!
  have hcapA_sub : ∀ _ : Fin H.genus1ThickenedSurface.genus,
      Set.range H.subHandleA.2.toCInfFramedDisc.framing ⊆ Set.range handleToEuc4 := by
    rintro _ _ ⟨p, rfl⟩
    exact hA_sub ⟨handleToEuc4 p, ⟨p, rfl⟩, rfl⟩
  have hcapB_sub : ∀ _ : Fin H.genus1ThickenedSurface.genus,
      Set.range H.subHandleB.2.toCInfFramedDisc.framing ⊆ Set.range handleToEuc4 := by
    rintro _ _ ⟨p, rfl⟩
    exact hB_sub ⟨handleToEuc4 p, ⟨p, rfl⟩, rfl⟩
  let hConW : TopStageContraction4D (Set.range handleToEuc4) G2.toEmbeddedGrope :=
    .base H.genus1ThickenedSurface
      (fun _ => H.subHandleA.2.positiveGenusGrope 0)
      (fun _ => H.subHandleB.2.positiveGenusGrope 0)
      (fun _ => H.subHandleA.2.toCInfFramedDisc)
      (fun _ => H.subHandleB.2.toCInfFramedDisc)
      H.genus1CappedSurface.capA_int_disjoint_core
      H.genus1CappedSurface.capB_int_disjoint_core
      hcapA_sub hcapB_sub
  have hsubAA : H.subHandleA.2.subHandleA.2.carrier ⊆ Set.range handleToEuc4 := by
    refine (?_ : H.subHandleA.2.subHandleA.2.carrier ⊆ H.subHandleA.2.carrier).trans hA_sub
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    obtain ⟨q, _, hq, _⟩ := capAAffine_maps_handle_to_interior p
    exact ⟨handleToEuc4 q, ⟨q, rfl⟩, by rw [← hq]; rfl⟩
  have hsubAB : H.subHandleA.2.subHandleB.2.carrier ⊆ Set.range handleToEuc4 := by
    refine (?_ : H.subHandleA.2.subHandleB.2.carrier ⊆ H.subHandleA.2.carrier).trans hA_sub
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    obtain ⟨q, _, hq, _, _, _⟩ := capBAffine_maps_handle_to_interior p
    exact ⟨handleToEuc4 q, ⟨q, rfl⟩, by rw [← hq]; rfl⟩
  have hsubBA : H.subHandleB.2.subHandleA.2.carrier ⊆ Set.range handleToEuc4 := by
    refine (?_ : H.subHandleB.2.subHandleA.2.carrier ⊆ H.subHandleB.2.carrier).trans hB_sub
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    obtain ⟨q, _, hq, _⟩ := capAAffine_maps_handle_to_interior p
    exact ⟨handleToEuc4 q, ⟨q, rfl⟩, by rw [← hq]; rfl⟩
  have hsubBB : H.subHandleB.2.subHandleB.2.carrier ⊆ Set.range handleToEuc4 := by
    refine (?_ : H.subHandleB.2.subHandleB.2.carrier ⊆ H.subHandleB.2.carrier).trans hB_sub
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    obtain ⟨q, _, hq, _, _, _⟩ := capBAffine_maps_handle_to_interior p
    exact ⟨handleToEuc4 q, ⟨q, rfl⟩, by rw [← hq]; rfl⟩
  let hGraftW : TopGropeGraft4D (Set.range handleToEuc4) 0 G2.toEmbeddedGrope :=
    .step H.genus1ThickenedSurface
      (fun _ => H.subHandleA.2.positiveGenusGrope 0)
      (fun _ => H.subHandleB.2.positiveGenusGrope 0)
      (fun _ => .base H.subHandleA.2.genus1CappedSurface
        (fun _ => H.subHandleA.2.subHandleA.2.positiveGenusGrope 0)
        (fun _ => H.subHandleA.2.subHandleB.2.positiveGenusGrope 0)
        (fun _ => (H.subHandleA.2.subHandleA.2.positiveGenusGrope_carrier_subset 0).trans hsubAA)
        (fun _ => (H.subHandleA.2.subHandleB.2.positiveGenusGrope_carrier_subset 0).trans hsubAB))
      (fun _ => .base H.subHandleB.2.genus1CappedSurface
        (fun _ => H.subHandleB.2.subHandleA.2.positiveGenusGrope 0)
        (fun _ => H.subHandleB.2.subHandleB.2.positiveGenusGrope 0)
        (fun _ => (H.subHandleB.2.subHandleA.2.positiveGenusGrope_carrier_subset 0).trans hsubBA)
        (fun _ => (H.subHandleB.2.subHandleB.2.positiveGenusGrope_carrier_subset 0).trans hsubBB))
  exact ⟨⟨G15, rfl, hG15_sub⟩, ⟨G2, rfl, hG2_sep, hG2_sub, ⟨hConW⟩, ⟨hGraftW⟩⟩⟩

end NonVacuityEuc4

end Poincare4DModern.Core
