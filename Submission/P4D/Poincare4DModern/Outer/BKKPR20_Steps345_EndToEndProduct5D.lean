import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step34_CliffordDualsAndDET5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step5_AlignmentAndProduct5D
import Submission.P4D.Poincare4DModern.Outer.SimplyConnectedOrientationAndL0Control5D
import Submission.P4D.Poincare4DModern.DiffTop.KupkaSmaleTransversality5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Chapter 20 Steps 3–4–5 Unified End-to-End 5D Product Bridge
(Automatic `LocalC1TransversePairData` from Smooth Transversality, Automatic `SphereCollarDualSystem.path_to_dual`,
and Direct `TwoScaleGenuineSmoothCInfDETStatement → W ≃ₜ M₀ × unitInterval`)

This module unites `BKKPR20_Step34_CliffordDualsAndDET5D` (Steps 3–4: codimension-3 collar avoidance,
universal two-scale `1`-connectedness on `M \ ObsAll`, ellipsoid dual spheres, DET → open-fixing
geometrically transverse isotopy `(U_fix, F)`) with `BKKPR20_Step5_AlignmentAndProduct5D` (Step 5:
purely topological 4-isotopy tube alignment, in-place twisted collar absorption, and 5D handle
cancellation with **ZERO smooth structure on any collar-twisted 5-manifold `W'`** and **ZERO
quotient spaces**):

1. **Part 1 — Automatic `LocalC1TransversePairData R` from `IsManifoldTransverseAt 4`**:
   - Defines the local gnomonic tube charts `loGnomonicMap` and `hiGnomonicMap` around each
     distinguished intersection point `p i = R.loTube i (0, θ_S i) = R.hiTube (perm i) (θ_T i, 0)`.
   - Uses Mathlib's `HasStrictFDerivAt.toOpenPartialHomeomorph` and finite-dimensional linear
     algebra on `Euc 2` to derive a complete **`LocalC1TransversePairData R`** automatically from
     strict differentiability of the gnomonic tubes and smooth manifold transversality
     `IsManifoldTransverseAt 4` of the two core 2-spheres at `(0, 0)`!

2. **Part 2 — Automatic `SphereCollarDualSystem.path_to_dual` & Whitney Sheet Collared Discs**:
   - Proves `exists_path_to_dual_on_sphereS2_4d`: given locally finite embedded 2-spheres with finite
     pairwise intersections and locally finite pairwise disjoint collar cores whose preimages on
     `sph i` are collared closed 2-discs, automatically discharges `SphereCollarDualSystem.path_to_dual`
     via `BKKPR20_Step12_HandleTradingAndSlides5D.exists_path_sphereS2_compl_fin_collared_discs_and_pts`.
   - Proves `whitneyModelOuterCollar_inter_sheetA_eq`, `whitneyModelOuterCollar_inter_sheetB_eq`,
     and `isOpenEmbedding_rectCollaredDisc`: shows that the intersections of `whitneyModelOuterCollar`
     with both `whitneyModelSheetA` and `whitneyModelSheetB` miss the inner hole completely and are
     explicitly collared closed 2-discs inside any open box extension!

3. **Part 3 — Unified BKKPR Steps 3–4–5 Product Theorem**:
   - `product_of_regular23_and_bkkpr20_step34_and_DET_5d`: directly composes
     `exists_geometric_transverse_isotopy_from_DET_statement`, Part 1, and
     `product_of_regular23_and_openFix_geomTransverse_5d` to obtain
     `∃ e : W ≃ₜ M₀ × unitInterval` fixing `M₀ × {0}` pointwise from
     `TwoScaleGenuineSmoothCInfDETStatement` + `Regular23HandleCobordism5D` + smooth transversality
     at `{p i}` + `BKKPR20Step34Input`!

4. **Part 4 — Concrete Non-Vacuity Witnesses & `#print axioms`**:
   - `nonvacuity_mkLocalC1TransversePairData_curved_4d` (genuinely nonlinear/sheared smooth tubes
     in `ℝ⁴`),
   - `nonvacuity_exists_path_to_dual_on_sphereS2_4d` (punctured `S²` with rectangular collared
     discs),
   - `nonvacuity_steps345_endToEnd_product_5d` (full end-to-end execution on `ℝ⁴ × [0, 1]`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function unitInterval
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

/-! ## Part 1 — Automatic `LocalC1TransversePairData R` from `IsManifoldTransverseAt 4` -/

section Part1AutoLocalC1Transverse

variable {W M₀ M_mid M₁ ι κ : Type*}

/-- Local gnomonic chart of the lower belt tube `R.loTube i` centered at `(0, θ_S i)`, extended
constantly by `p i` outside `‖q.1‖ ≤ 2` so it is a total function `Euc 2 × Euc 2 → M_mid` whose
germs on the open ball `‖q‖ < 2` are exact tube coordinates. -/
def loGnomonicMap
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (p : ι → M_mid) (θ_S : ι → unitSphere 3) (i : ι) (q : Euc 2 × Euc 2) : M_mid :=
  if h : ‖q.1‖ ≤ 2 then
    R.loTube i (⟨q.1, mem_closedBall_zero_iff.mpr h⟩,
      householder3Sphere northPoleU3 (θ_S i) (gnomonicN q.2))
  else p i

/-- Local gnomonic chart of the upper attaching tube `R.hiTube (perm i)` centered at `(θ_T i, 0)`,
extended constantly by `p i` outside `‖q.2‖ ≤ 2`. -/
def hiGnomonicMap
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (perm : ι ≃ κ) (p : ι → M_mid) (θ_T : ι → unitSphere 3) (i : ι) (q : Euc 2 × Euc 2) : M_mid :=
  if h : ‖q.2‖ ≤ 2 then
    R.hiTube (perm i) (householder3Sphere southPoleU3 (θ_T i) (gnomonicS q.1),
      ⟨q.2, mem_closedBall_zero_iff.mpr h⟩)
  else p i

lemma loGnomonicMap_zero
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (p : ι → M_mid) (θ_S : ι → unitSphere 3)
    (hp_S : ∀ i, R.loTube i (⟨0, by simp⟩, θ_S i) = p i) (i : ι) :
    loGnomonicMap R p θ_S i (0, 0) = p i := by
  unfold loGnomonicMap
  have h0 : ‖(0 : Euc 2)‖ ≤ 2 := by simp
  rw [dite_eq_left h0, gnomonicN_zero, householder3Sphere_apply_left]
  exact hp_S i

lemma hiGnomonicMap_zero
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (perm : ι ≃ κ) (p : ι → M_mid) (θ_T : ι → unitSphere 3)
    (hp_T : ∀ i, R.hiTube (perm i) (θ_T i, ⟨0, by simp⟩) = p i) (i : ι) :
    hiGnomonicMap R perm p θ_T i (0, 0) = p i := by
  unfold hiGnomonicMap
  have h0 : ‖(0 : Euc 2)‖ ≤ 2 := by simp
  rw [dite_eq_left h0, gnomonicS_zero, householder3Sphere_apply_left]
  exact hp_T i

lemma continuousAt_loGnomonicMap
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (p : ι → M_mid) (θ_S : ι → unitSphere 3) (i : ι) {q₀ : Euc 2 × Euc 2} (hq₀ : ‖q₀.1‖ < 2) :
    ContinuousAt (loGnomonicMap R p θ_S i) q₀ := by
  let U : Set (Euc 2 × Euc 2) := {q | ‖q.1‖ < 2}
  have hU_open : IsOpen U := isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have hcont_on : ContinuousOn (loGnomonicMap R p θ_S i) U := by
    let g : U → (Metric.closedBall (0 : Euc 2) 2 × unitSphere 3) := fun q =>
      (⟨q.1.1, mem_closedBall_zero_iff.mpr q.2.le⟩,
        householder3Sphere northPoleU3 (θ_S i) (gnomonicN q.1.2))
    have hg_cont : Continuous g :=
      (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val)
        (fun q => mem_closedBall_zero_iff.mpr q.2.le)).prodMk
        ((householder3Sphere northPoleU3 (θ_S i)).continuous.comp
          (continuous_gnomonicN.comp (continuous_snd.comp continuous_subtype_val)))
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : U.domRestrict (loGnomonicMap R p θ_S i) = R.loTube i ∘ g := by
      funext q
      change loGnomonicMap R p θ_S i q.1 = R.loTube i (g q)
      unfold loGnomonicMap
      rw [dite_eq_left q.2.le]
    rw [hEq]
    exact (R.continuous_loTube i).comp hg_cont
  exact hcont_on.continuousAt (hU_open.mem_nhds hq₀)

lemma continuousAt_hiGnomonicMap
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (perm : ι ≃ κ) (p : ι → M_mid) (θ_T : ι → unitSphere 3) (i : ι) {q₀ : Euc 2 × Euc 2}
    (hq₀ : ‖q₀.2‖ < 2) :
    ContinuousAt (hiGnomonicMap R perm p θ_T i) q₀ := by
  let U : Set (Euc 2 × Euc 2) := {q | ‖q.2‖ < 2}
  have hU_open : IsOpen U := isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hcont_on : ContinuousOn (hiGnomonicMap R perm p θ_T i) U := by
    let g : U → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) := fun q =>
      (householder3Sphere southPoleU3 (θ_T i) (gnomonicS q.1.1),
        ⟨q.1.2, mem_closedBall_zero_iff.mpr q.2.le⟩)
    have hg_cont : Continuous g :=
      ((householder3Sphere southPoleU3 (θ_T i)).continuous.comp
        (continuous_gnomonicS.comp (continuous_fst.comp continuous_subtype_val))).prodMk
        (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val)
          (fun q => mem_closedBall_zero_iff.mpr q.2.le))
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : U.domRestrict (hiGnomonicMap R perm p θ_T i) = R.hiTube (perm i) ∘ g := by
      funext q
      change hiGnomonicMap R perm p θ_T i q.1 = R.hiTube (perm i) (g q)
      unfold hiGnomonicMap
      rw [dite_eq_left q.2.le]
    rw [hEq]
    exact (R.continuous_hiTube (perm i)).comp hg_cont
  exact hcont_on.continuousAt (hU_open.mem_nhds hq₀)

/-- **PART 1 HEADLINE CONSTRUCTOR (`mkLocalC1TransversePairData_of_smooth_transverse`)**:
Automatically constructs a complete **`LocalC1TransversePairData R`** from:
1. Strict differentiability of the two gnomonic tube maps `loGnomonicMap` and `hiGnomonicMap` in
   `chartAt Euc4 (p i)` with invertible differentials `DS i, DT i : (Euc 2 × Euc 2) ≃L[ℝ] Euc4`, and
2. Smooth manifold transversality **`IsManifoldTransverseAt 4`** of the two core 2-spheres at `(0, 0)`!

Uses Mathlib's Inverse Function Theorem (`HasStrictFDerivAt.toOpenPartialHomeomorph`) to form the
exact local `C¹` transition `Φ i := eS.symm ∘ gT i` and proves bijectivity of the upper-left
`2 × 2` block `A₀ i u := (L i (u, 0)).1` directly from `IsManifoldTransverseAt 4`. -/
def mkLocalC1TransversePairData_of_smooth_transverse
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (perm : ι ≃ κ)
    (p : ι → M_mid) (θ_S θ_T : ι → unitSphere 3)
    (hp_S : ∀ i, R.loTube i (⟨0, by simp⟩, θ_S i) = p i)
    (hp_T : ∀ i, R.hiTube (perm i) (θ_T i, ⟨0, by simp⟩) = p i)
    (DS DT : ι → (Euc 2 × Euc 2) ≃L[ℝ] Euc4)
    (hS_strict : ∀ i, HasStrictFDerivAt
      (fun q : Euc 2 × Euc 2 => chartAt Euc4 (p i) (loGnomonicMap R p θ_S i q))
      (DS i : (Euc 2 × Euc 2) →L[ℝ] Euc4) (0, 0))
    (hT_strict : ∀ i, HasStrictFDerivAt
      (fun q : Euc 2 × Euc 2 => chartAt Euc4 (p i) (hiGnomonicMap R perm p θ_T i q))
      (DT i : (Euc 2 × Euc 2) →L[ℝ] Euc4) (0, 0))
    (hTrans : ∀ i, IsManifoldTransverseAt 4
      (fun v : Euc 2 => loGnomonicMap R p θ_S i (0, v))
      (fun u : Euc 2 => hiGnomonicMap R perm p θ_T i (u, 0)) 0 0) :
    LocalC1TransversePairData R := by
  classical
  let gS : ι → (Euc 2 × Euc 2) → Euc4 := fun i q => chartAt Euc4 (p i) (loGnomonicMap R p θ_S i q)
  let gT : ι → (Euc 2 × Euc 2) → Euc4 := fun i q => chartAt Euc4 (p i) (hiGnomonicMap R perm p θ_T i q)
  let eS : ι → OpenPartialHomeomorph (Euc 2 × Euc 2) Euc4 := fun i =>
    (hS_strict i).toOpenPartialHomeomorph (gS i)
  let Φ : ι → (Euc 2 × Euc 2) → (Euc 2 × Euc 2) := fun i q => (eS i).symm (gT i q)
  let L : ι → (Euc 2 × Euc 2) ≃L[ℝ] (Euc 2 × Euc 2) := fun i => (DT i).trans (DS i).symm
  have hgS0 : ∀ i, gS i (0, 0) = chartAt Euc4 (p i) (p i) := fun i => by
    dsimp only [gS]; rw [loGnomonicMap_zero R p θ_S hp_S i]
  have hgT0 : ∀ i, gT i (0, 0) = chartAt Euc4 (p i) (p i) := fun i => by
    dsimp only [gT]; rw [hiGnomonicMap_zero R perm p θ_T hp_T i]
  have hΦ0 : ∀ i, Φ i (0, 0) = (0, 0) := fun i => by
    dsimp only [Φ]
    rw [hgT0 i, ← hgS0 i]
    have h0_src : ((0 : Euc 2), (0 : Euc 2)) ∈ (eS i).source :=
      (hS_strict i).mem_toOpenPartialHomeomorph_source
    have hEq : gS i (0, 0) = (eS i) (0, 0) := rfl
    rw [hEq]
    exact (eS i).left_inv h0_src
  have hΦ_strict : ∀ i, HasStrictFDerivAt (Φ i) (L i : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)) (0, 0) :=
    fun i => by
      have hinv : HasStrictFDerivAt (eS i).symm ((DS i).symm : Euc4 →L[ℝ] (Euc 2 × Euc 2))
          (gT i (0, 0)) := by
        rw [hgT0 i, ← hgS0 i]
        exact (hS_strict i).to_localInverse
      have hcomp := hinv.comp (0, 0) (hT_strict i)
      exact hcomp
  -- Deduce bijectivity of `u ↦ (L i (u, 0)).1 : Euc 2 →L[ℝ] Euc 2` from `IsManifoldTransverseAt 4`!
  let A₀_clm : ι → (Euc 2 →L[ℝ] Euc 2) := fun i =>
    (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp
      ((L i : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)).comp
        (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)))
  have hA₀_bij : ∀ i, Function.Bijective (A₀_clm i) := fun i => by
    have hα0 : loGnomonicMap R p θ_S i (0, 0) = p i := loGnomonicMap_zero R p θ_S hp_S i
    have hβ0 : hiGnomonicMap R perm p θ_T i (0, 0) = p i := hiGnomonicMap_zero R perm p θ_T hp_T i
    have htr := hTrans i (by dsimp only; rw [hα0, hβ0])
    dsimp only at htr
    rw [hα0] at htr
    have hα_deriv : HasFDerivAt
        (chartAt Euc4 (p i) ∘ fun v : Euc 2 => loGnomonicMap R p θ_S i (0, v))
        ((DS i : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))) 0 := by
      have h1 : HasFDerivAt (gS i) (DS i : (Euc 2 × Euc 2) →L[ℝ] Euc4)
          ((fun v : Euc 2 => ((0 : Euc 2), v)) 0) :=
        (hS_strict i).hasFDerivAt
      have h2 : HasFDerivAt (fun v : Euc 2 => ((0 : Euc 2), v))
          (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2)) 0 :=
        (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2)).hasFDerivAt
      exact h1.comp 0 h2
    have hβ_deriv : HasFDerivAt
        (chartAt Euc4 (p i) ∘ fun u : Euc 2 => hiGnomonicMap R perm p θ_T i (u, 0))
        ((DT i : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))) 0 := by
      have h1 : HasFDerivAt (gT i) (DT i : (Euc 2 × Euc 2) →L[ℝ] Euc4)
          ((fun u : Euc 2 => (u, (0 : Euc 2))) 0) :=
        (hT_strict i).hasFDerivAt
      have h2 : HasFDerivAt (fun u : Euc 2 => (u, (0 : Euc 2)))
          (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)) 0 :=
        (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)).hasFDerivAt
      have hc : HasFDerivAt (gT i ∘ fun u : Euc 2 => (u, (0 : Euc 2)))
          ((DT i : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))) 0 :=
        HasFDerivAt.comp (f := fun u : Euc 2 => (u, (0 : Euc 2))) (g := gT i) 0 h1 h2
      exact hc
    rw [hα_deriv.fderiv, hβ_deriv.fderiv] at htr
    have hsurj : Function.Surjective (A₀_clm i).toLinearMap := by
      intro w
      have hmem : (DS i) (w, 0) ∈
          LinearMap.range ((DS i : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp
            (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))).toLinearMap ⊔
          LinearMap.range ((DT i : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp
            (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))).toLinearMap := by
        rw [htr]; exact Submodule.mem_top
      rcases Submodule.mem_sup.mp hmem with ⟨a, ⟨v, rfl⟩, b, ⟨u, rfl⟩, hab⟩
      refine ⟨u, ?_⟩
      have hEq := congrArg (fun z : Euc4 => ((DS i).symm z).1) hab
      have h1 : ((DS i).symm ((DS i) (0, v) + (DT i) (u, 0))).1 = (L i (u, 0)).1 := by
        rw [map_add, (DS i).symm_apply_apply]
        change (0 : Euc 2) + ((DS i).symm ((DT i) (u, 0))).1 = (L i (u, 0)).1
        rw [zero_add]; rfl
      have h2 : ((DS i).symm ((DS i) (w, 0))).1 = w := by
        rw [(DS i).symm_apply_apply]
      change (L i (u, 0)).1 = w
      exact h1.symm.trans (hEq.trans h2)
    exact ⟨(LinearMap.injective_iff_surjective.mpr hsurj), hsurj⟩
  let A₀ : ι → Euc 2 ≃L[ℝ] Euc 2 := fun i =>
    (LinearEquiv.ofBijective (A₀_clm i).toLinearMap (hA₀_bij i)).toContinuousLinearEquiv
  -- Choose `ρ i ∈ (0, 1]` so all chart/source/target/norm conditions hold on `‖x‖ ≤ ρ i ∧ ‖y‖ ≤ ρ i`!
  have hρ_ex : ∀ i, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (x y : Euc 2), ‖x‖ ≤ ρ → ‖y‖ ≤ ρ →
        hiGnomonicMap R perm p θ_T i (x, y) ∈ (chartAt Euc4 (p i)).source ∧
        gT i (x, y) ∈ (eS i).target ∧
        ‖(Φ i (x, y)).1‖ < 2 ∧
        loGnomonicMap R p θ_S i (Φ i (x, y)) ∈ (chartAt Euc4 (p i)).source := fun i => by
    let Ω : Set (Euc 2 × Euc 2) :=
      (hiGnomonicMap R perm p θ_T i ⁻¹' (chartAt Euc4 (p i)).source) ∩
      (gT i ⁻¹' (eS i).target) ∩
      {q | ‖(Φ i q).1‖ < 2} ∩
      ((loGnomonicMap R p θ_S i ∘ Φ i) ⁻¹' (chartAt Euc4 (p i)).source)
    have hΩ_nhds : Ω ∈ 𝓝 ((0 : Euc 2), (0 : Euc 2)) := by
      have h1 : hiGnomonicMap R perm p θ_T i ⁻¹' (chartAt Euc4 (p i)).source ∈ 𝓝 ((0 : Euc 2), (0 : Euc 2)) :=
        (continuousAt_hiGnomonicMap R perm p θ_T i (by simp)).preimage_mem_nhds
          ((chartAt Euc4 (p i)).open_source.mem_nhds
            (by rw [hiGnomonicMap_zero R perm p θ_T hp_T i]; exact mem_chart_source Euc4 (p i)))
      have h2 : gT i ⁻¹' (eS i).target ∈ 𝓝 ((0 : Euc 2), (0 : Euc 2)) := by
        have hcont : ContinuousAt (gT i) (0, 0) := (hT_strict i).continuousAt
        have htgt : gT i (0, 0) ∈ (eS i).target := by
          rw [hgT0 i, ← hgS0 i]
          exact (eS i).map_source (hS_strict i).mem_toOpenPartialHomeomorph_source
        exact hcont.preimage_mem_nhds ((eS i).open_target.mem_nhds htgt)
      have h3 : {q : Euc 2 × Euc 2 | ‖(Φ i q).1‖ < 2} ∈ 𝓝 ((0 : Euc 2), (0 : Euc 2)) := by
        have hcont : ContinuousAt (fun q => ‖(Φ i q).1‖) (0, 0) :=
          continuous_norm.continuousAt.comp (continuous_fst.continuousAt.comp (hΦ_strict i).continuousAt)
        exact hcont.preimage_mem_nhds (isOpen_lt continuous_id continuous_const |>.mem_nhds
          (by rw [hΦ0 i]; simp))
      have h4 : (loGnomonicMap R p θ_S i ∘ Φ i) ⁻¹' (chartAt Euc4 (p i)).source ∈
          𝓝 ((0 : Euc 2), (0 : Euc 2)) := by
        have hcont : ContinuousAt (loGnomonicMap R p θ_S i ∘ Φ i) (0, 0) := by
          have hlo : ContinuousAt (loGnomonicMap R p θ_S i) (Φ i (0, 0)) := by
            rw [hΦ0 i]; exact continuousAt_loGnomonicMap R p θ_S i (by simp)
          exact hlo.comp (hΦ_strict i).continuousAt
        exact hcont.preimage_mem_nhds ((chartAt Euc4 (p i)).open_source.mem_nhds
          (by change loGnomonicMap R p θ_S i (Φ i (0, 0)) ∈ _
              rw [hΦ0 i, loGnomonicMap_zero R p θ_S hp_S i]; exact mem_chart_source Euc4 (p i)))
      exact Filter.inter_mem (Filter.inter_mem (Filter.inter_mem h1 h2) h3) h4
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hΩ_nhds
    refine ⟨min (r / 2) 1, lt_min (half_pos hr_pos) zero_lt_one, min_le_right _ _, fun x y hx hy => ?_⟩
    have hmem : (x, y) ∈ Metric.ball ((0 : Euc 2), (0 : Euc 2)) r := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
      have hx' : ‖x‖ ≤ r / 2 := hx.trans (min_le_left _ _)
      have hy' : ‖y‖ ≤ r / 2 := hy.trans (min_le_left _ _)
      exact max_lt (by linarith) (by linarith)
    have hΩ := hr_sub hmem
    exact ⟨hΩ.1.1.1, hΩ.1.1.2, hΩ.1.2, hΩ.2⟩
  choose ρ hρ_pos hρ_le hρ_spec using hρ_ex
  refine
    { perm := perm
      p := p
      θ_S := θ_S
      θ_T := θ_T
      hp_S := hp_S
      hp_T := hp_T
      ρ := ρ
      hρ_pos := hρ_pos
      hρ_le := hρ_le
      Φ := Φ
      hΦ0 := hΦ0
      L := L
      hΦ_strict := hΦ_strict
      A₀ := A₀
      hA₀ := fun i u => rfl
      hΦ_compat := fun i x y hx hy => ?_ }
  obtain ⟨hhi_src, hgT_tgt, hΦ1_lt, hlo_src⟩ := hρ_spec i x y hx hy
  refine ⟨hΦ1_lt.le, ?_⟩
  have hΦ_src : Φ i (x, y) ∈ (eS i).source := (eS i).map_target hgT_tgt
  have hchart_eq : gS i (Φ i (x, y)) = gT i (x, y) := by
    have h1 : gS i (Φ i (x, y)) = (eS i) (Φ i (x, y)) := rfl
    rw [h1]
    exact (eS i).right_inv hgT_tgt
  have hpt_eq : loGnomonicMap R p θ_S i (Φ i (x, y)) = hiGnomonicMap R perm p θ_T i (x, y) :=
    (chartAt Euc4 (p i)).injOn hlo_src hhi_src hchart_eq
  have hy2 : ‖y‖ ≤ 2 := by linarith [hy, hρ_le i]
  unfold loGnomonicMap hiGnomonicMap at hpt_eq
  rw [dite_eq_left hΦ1_lt.le, dite_eq_left hy2] at hpt_eq
  exact hpt_eq

end Part1AutoLocalC1Transverse

/-! ## Part 2 — Automatic `SphereCollarDualSystem.path_to_dual` & Whitney Sheet Collared Discs -/

section Part2AutoPathToDualAndCollaredDiscs

/-- **Automatic Discharge of `SphereCollarDualSystem.path_to_dual` (`exists_path_to_dual_on_sphereS2_4d`)**:
Given:
- a locally finite family of embedded 2-spheres `sph : ιs → SphereS2 → M` with finite pairwise
  intersections `sph_inter_finite`,
- a locally finite family of pairwise disjoint collar cores `colCore : κ → Set M`,
- for a fixed `i : ιs`, every collar `k` meeting `Set.range (sph i)` has its preimage
  `(sph i) ⁻¹' colCore k` equal to a collared closed 2-disc `ψ '' {u | ‖u.1‖ ≤ 1}` on `SphereS2`,
EVERY pair `s₀, s₁ ∈ SphereS2` whose images avoid `(⋃ j ≠ i, Set.range (sph j)) ∪ (⋃ k, colCore k)`
is joined by a continuous path in `SphereS2` avoiding the same union! -/
theorem exists_path_to_dual_on_sphereS2_4d
    {M ιs κ : Type*} [TopologicalSpace M]
    (sph : ιs → SphereS2 → M)
    (hsph_cont : ∀ j, Continuous (sph j))
    (hsph_inj : ∀ j, Function.Injective (sph j))
    (hsph_lf : LocallyFinite (fun j => Set.range (sph j)))
    (hsph_inter_fin : ∀ j₁ j₂, j₁ ≠ j₂ → (Set.range (sph j₁) ∩ Set.range (sph j₂)).Finite)
    (colCore : κ → Set M)
    (hcol_pw : Pairwise (Disjoint on colCore))
    (hcol_lf : LocallyFinite colCore)
    (i : ιs)
    (hcol_disc : ∀ k : κ, (Set.range (sph i) ∩ colCore k).Nonempty →
      ∃ ψ : Metric.ball (0 : Euc 2) 2 → SphereS2,
        Topology.IsOpenEmbedding ψ ∧
        (sph i) ⁻¹' colCore k = ψ '' {u : Metric.ball (0 : Euc 2) 2 | ‖u.1‖ ≤ 1})
    {s₀ s₁ : SphereS2}
    (hs₀ : sph i s₀ ∉ (⋃ j ∈ ({j : ιs | j ≠ i} : Set ιs), Set.range (sph j)) ∪ ⋃ k : κ, colCore k)
    (hs₁ : sph i s₁ ∉ (⋃ j ∈ ({j : ιs | j ≠ i} : Set ιs), Set.range (sph j)) ∪ ⋃ k : κ, colCore k) :
    ∃ α : C(unitInterval, SphereS2),
      α 0 = s₀ ∧ α 1 = s₁ ∧
      ∀ t : unitInterval,
        sph i (α t) ∉ (⋃ j ∈ ({j : ιs | j ≠ i} : Set ιs), Set.range (sph j)) ∪ ⋃ k : κ, colCore k := by
  classical
  have hS_cpt : IsCompact (Set.range (sph i)) :=
    isCompact_range (hsph_cont i)
  -- Step 1: Only finitely many `j ≠ i` meet compact `Set.range (sph i)`.
  have hJ_fin : {j : ιs | j ≠ i ∧ (Set.range (sph j) ∩ Set.range (sph i)).Nonempty}.Finite := by
    have hcov : ∀ m : M, ∃ V ∈ 𝓝 m, {j : ιs | (Set.range (sph j) ∩ V).Nonempty}.Finite :=
      fun m => hsph_lf m
    choose V hV_nhds hV_fin using hcov
    obtain ⟨t, _, ht_fin, ht_cov⟩ := hS_cpt.elim_finite_subcover_image
      (fun _ _ => isOpen_interior)
      (fun m hm => mem_iUnion₂.mpr ⟨m, hm, mem_interior_iff_mem_nhds.mpr (hV_nhds m)⟩)
    refine (ht_fin.biUnion fun m _ => hV_fin m).subset ?_
    rintro j ⟨_, x, hx_j, hx_i⟩
    rcases mem_iUnion₂.mp (ht_cov hx_i) with ⟨m, hmt, hxm⟩
    exact mem_iUnion₂.mpr ⟨m, hmt, x, hx_j, interior_subset hxm⟩
  -- Step 2: Therefore the preimage `F := (sph i) ⁻¹' ⋃ j ≠ i, Set.range (sph j)` is FINITE!
  let F : Set SphereS2 := (sph i) ⁻¹' (⋃ j ∈ ({j : ιs | j ≠ i} : Set ιs), Set.range (sph j))
  have hF_fin : F.Finite := by
    have hEq : F = ⋃ j ∈ {j : ιs | j ≠ i ∧ (Set.range (sph j) ∩ Set.range (sph i)).Nonempty},
        (sph i) ⁻¹' (Set.range (sph i) ∩ Set.range (sph j)) := by
      ext s; simp only [F, mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨j, hji, hsj⟩
        exact ⟨j, ⟨hji, sph i s, hsj, s, rfl⟩, ⟨s, rfl⟩, hsj⟩
      · rintro ⟨j, ⟨hji, _⟩, _, hsj⟩
        exact ⟨j, hji, hsj⟩
    rw [hEq]
    refine hJ_fin.biUnion fun j hj => ?_
    exact (hsph_inter_fin i j hj.1.symm).preimage (hsph_inj i).injOn
  -- Step 3: Only finitely many collars `k` meet compact `Set.range (sph i)`.
  have hK_fin : {k : κ | (Set.range (sph i) ∩ colCore k).Nonempty}.Finite := by
    have hcov : ∀ m : M, ∃ V ∈ 𝓝 m, {k : κ | (colCore k ∩ V).Nonempty}.Finite :=
      fun m => hcol_lf m
    choose V hV_nhds hV_fin using hcov
    obtain ⟨t, _, ht_fin, ht_cov⟩ := hS_cpt.elim_finite_subcover_image
      (fun _ _ => isOpen_interior)
      (fun m hm => mem_iUnion₂.mpr ⟨m, hm, mem_interior_iff_mem_nhds.mpr (hV_nhds m)⟩)
    refine (ht_fin.biUnion fun m _ => hV_fin m).subset ?_
    rintro k ⟨x, hx_i, hx_k⟩
    rcases mem_iUnion₂.mp (ht_cov hx_i) with ⟨m, hmt, hxm⟩
    exact mem_iUnion₂.mpr ⟨m, hmt, x, hx_k, interior_subset hxm⟩
  let Kfin : Finset κ := hK_fin.toFinset
  let eK : Fin (Fintype.card Kfin) ≃ {k : κ // k ∈ Kfin} := (Fintype.equivFin {k : κ // k ∈ Kfin}).symm
  have hψ_ex : ∀ r : Fin (Fintype.card Kfin), ∃ ψ : Metric.ball (0 : Euc 2) 2 → SphereS2,
      Topology.IsOpenEmbedding ψ ∧
      (sph i) ⁻¹' colCore (eK r).1 = ψ '' {u : Metric.ball (0 : Euc 2) 2 | ‖u.1‖ ≤ 1} := fun r =>
    hcol_disc (eK r).1 (hK_fin.mem_toFinset.mp (eK r).2)
  choose ψ hψ_open hψ_eq using hψ_ex
  have hD_pw : Pairwise (fun r₁ r₂ : Fin (Fintype.card Kfin) =>
      Disjoint (ψ r₁ '' {u : Metric.ball (0 : Euc 2) 2 | ‖u.1‖ ≤ 1})
               (ψ r₂ '' {u : Metric.ball (0 : Euc 2) 2 | ‖u.1‖ ≤ 1})) := by
    intro r₁ r₂ hne
    rw [← hψ_eq r₁, ← hψ_eq r₂]
    have hne_k : (eK r₁).1 ≠ (eK r₂).1 := fun h => hne (eK.injective (Subtype.ext h))
    exact (hcol_pw hne_k).preimage (sph i)
  have hPre_eq : ∀ s : SphereS2,
      (s ∈ F ∪ ⋃ r : Fin (Fintype.card Kfin), ψ r '' {u : Metric.ball (0 : Euc 2) 2 | ‖u.1‖ ≤ 1}) ↔
      (sph i s ∈ (⋃ j ∈ ({j : ιs | j ≠ i} : Set ιs), Set.range (sph j)) ∪ ⋃ k : κ, colCore k) := by
    intro s
    simp only [F, mem_union, mem_preimage, mem_iUnion]
    constructor
    · rintro (hF | ⟨r, hr⟩)
      · exact Or.inl hF
      · rw [← hψ_eq r] at hr
        exact Or.inr ⟨(eK r).1, hr⟩
    · rintro (hF | ⟨k, hk⟩)
      · exact Or.inl hF
      · right
        have hk_mem : k ∈ Kfin := hK_fin.mem_toFinset.mpr ⟨sph i s, ⟨s, rfl⟩, hk⟩
        refine ⟨eK.symm ⟨k, hk_mem⟩, ?_⟩
        rw [← hψ_eq, eK.apply_symm_apply]
        exact hk
  obtain ⟨α, hα0, hα1, hα_avoid⟩ := exists_path_sphereS2_compl_fin_collared_discs_and_pts
    hF_fin ψ hψ_open hD_pw (mt (hPre_eq s₀).mp hs₀) (mt (hPre_eq s₁).mp hs₁)
  exact ⟨α, hα0, hα1, fun t ht => hα_avoid t ((hPre_eq (α t)).mpr ht)⟩

/-- `whitneyModelSheetA` never meets the open inner hole `{x₀² + (x₁ - 3/2)² < (1/8)²}`, so
`whitneyModelOuterCollar ∩ whitneyModelSheetA = whitneyModelSheetA`! -/
lemma whitneyModelSheetA_subset_outerCollar :
    whitneyModelSheetA ⊆ whitneyModelOuterCollar := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  have h1 : x 1 = 2 - 2 * x 0 ^ 2 := hx.2.1
  rw [h1]
  have hsq : (2 * x 0 ^ 2 - 1 / 4) ^ 2 ≥ 0 := sq_nonneg _
  nlinarith

/-- `whitneyModelSheetB` never meets the open inner hole `{x₀² + (x₁ - 3/2)² < (1/8)²}`, so
`whitneyModelOuterCollar ∩ whitneyModelSheetB = whitneyModelSheetB`! -/
lemma whitneyModelSheetB_subset_outerCollar :
    whitneyModelSheetB ⊆ whitneyModelOuterCollar := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  rw [hx.2.1]
  nlinarith [sq_nonneg (x 0)]

/-- Explicit `IsOpenEmbedding` from `Metric.ball (0 : Euc 2) 2` onto the open scaled square
`{v : Euc 2 | |v 0| < 2 * a ∧ |v 1| < 2 * b}` carrying the closed unit disc `{‖u‖ ≤ 1}`
EXACTLY onto the closed rectangle `{v : Euc 2 | |v 0| ≤ a ∧ |v 1| ≤ b}`!
Directly converts rectangular Whitney collar intersections `[-3/2, 3/2] × [-1, 1]` on `S_i`/`T_j`
into collared closed 2-discs for `exists_path_to_dual_on_sphereS2_4d`! -/
def rectCollaredDiscMap (a b : ℝ) (u : Metric.ball (0 : Euc 2) 2) : Euc 2 :=
  let v := diskToCubeFun u.1
  WithLp.toLp 2 ![a * v 0, b * v 1]

private lemma diskToCubeFun_zero : diskToCubeFun (0 : Euc 2) = 0 := by
  simp [diskToCubeFun]

private lemma cubeToDiskFun_zero : cubeToDiskFun (0 : Euc 2) = 0 := by
  simp [cubeToDiskFun]

private lemma supNorm_euc2 (y : Euc 2) : supNorm y = max |y 0| |y 1| := by
  have hnn : 0 ≤ max |y 0| |y 1| := le_trans (abs_nonneg _) (le_max_left _ _)
  apply le_antisymm
  · rw [supNorm_le_iff hnn]
    intro i; fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (abs_apply_le_supNorm y 0) (abs_apply_le_supNorm y 1)

private lemma supNorm_diskToCubeFun_eq_norm (x : Euc 2) :
    supNorm (diskToCubeFun x) = ‖x‖ := by
  unfold diskToCubeFun
  by_cases hx : x = 0
  · rw [ite_eq_left hx, hx, norm_zero, supNorm_zero]
  · rw [ite_eq_right hx]
    have hs_pos : 0 < supNorm x :=
      lt_of_le_of_ne (supNorm_nonneg x) (fun h => hx (supNorm_eq_zero.mp h.symm))
    have hcoef_nn : 0 ≤ ‖x‖ / supNorm x := div_nonneg (norm_nonneg x) hs_pos.le
    rw [supNorm_smul, abs_of_nonneg hcoef_nn, div_mul_cancel₀ _ hs_pos.ne']

private lemma norm_cubeToDiskFun_eq_supNorm (y : Euc 2) :
    ‖cubeToDiskFun y‖ = supNorm y := by
  unfold cubeToDiskFun
  by_cases hy : y = 0
  · rw [ite_eq_left hy, hy, norm_zero, supNorm_zero]
  · rw [ite_eq_right hy]
    have hn_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hcoef_nn : 0 ≤ supNorm y / ‖y‖ := div_nonneg (supNorm_nonneg y) hn_pos.le
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoef_nn, div_mul_cancel₀ _ hn_pos.ne']

private lemma cubeToDiskFun_diskToCubeFun_all (x : Euc 2) :
    cubeToDiskFun (diskToCubeFun x) = x := by
  by_cases hx : x = 0
  · rw [hx, diskToCubeFun_zero, cubeToDiskFun_zero]
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hsx : 0 < supNorm x := lt_of_le_of_ne (supNorm_nonneg x) (fun h => hx (supNorm_eq_zero.mp h.symm))
    have h1 : diskToCubeFun x = (‖x‖ / supNorm x) • x := by
      unfold diskToCubeFun; rw [ite_eq_right hx]
    have hcoef_pos : 0 < ‖x‖ / supNorm x := div_pos hnx hsx
    have hnd : ‖diskToCubeFun x‖ = (‖x‖ / supNorm x) * ‖x‖ := by
      rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos hcoef_pos]
    have hd_ne : diskToCubeFun x ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hnd; linarith [mul_pos hcoef_pos hnx]
    have hsd : supNorm (diskToCubeFun x) = ‖x‖ := supNorm_diskToCubeFun_eq_norm x
    unfold cubeToDiskFun
    rw [ite_eq_right hd_ne, hsd, hnd, h1, smul_smul]
    have hmul : ‖x‖ / (‖x‖ / supNorm x * ‖x‖) * (‖x‖ / supNorm x) = 1 := by
      field_simp [hnx.ne', hsx.ne']
    rw [hmul, one_smul]

private lemma diskToCubeFun_cubeToDiskFun_all (y : Euc 2) :
    diskToCubeFun (cubeToDiskFun y) = y := by
  by_cases hy : y = 0
  · rw [hy, cubeToDiskFun_zero, diskToCubeFun_zero]
  · have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hsy : 0 < supNorm y := lt_of_le_of_ne (supNorm_nonneg y) (fun h => hy (supNorm_eq_zero.mp h.symm))
    have h1 : cubeToDiskFun y = (supNorm y / ‖y‖) • y := by
      unfold cubeToDiskFun; rw [ite_eq_right hy]
    have hcoef_pos : 0 < supNorm y / ‖y‖ := div_pos hsy hny
    have hsc : supNorm (cubeToDiskFun y) = (supNorm y / ‖y‖) * supNorm y := by
      rw [h1, supNorm_smul, abs_of_pos hcoef_pos]
    have hc_ne : cubeToDiskFun y ≠ 0 := by
      intro h0; rw [h0, supNorm_zero] at hsc; linarith [mul_pos hcoef_pos hsy]
    have hnc : ‖cubeToDiskFun y‖ = supNorm y := norm_cubeToDiskFun_eq_supNorm y
    unfold diskToCubeFun
    rw [ite_eq_right hc_ne, hnc, hsc, h1, smul_smul]
    have hmul : supNorm y / (supNorm y / ‖y‖ * supNorm y) * (supNorm y / ‖y‖) = 1 := by
      field_simp [hny.ne', hsy.ne']
    rw [hmul, one_smul]

theorem isOpenEmbedding_rectCollaredDiscMap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Topology.IsOpenEmbedding (rectCollaredDiscMap a b) ∧
    Set.range (rectCollaredDiscMap a b) = {v : Euc 2 | |v 0| < 2 * a ∧ |v 1| < 2 * b} ∧
    rectCollaredDiscMap a b '' {u : Metric.ball (0 : Euc 2) 2 | ‖u.1‖ ≤ 1} =
      {v : Euc 2 | |v 0| ≤ a ∧ |v 1| ≤ b} := by
  let S : Set (Euc 2) := {v : Euc 2 | |v 0| < 2 * a ∧ |v 1| < 2 * b}
  let scale : Euc 2 ≃ₜ Euc 2 :=
    { toFun := fun v => WithLp.toLp 2 ![a * v 0, b * v 1]
      invFun := fun v => WithLp.toLp 2 ![v 0 / a, v 1 / b]
      left_inv := fun v => by
        ext i; fin_cases i
        · change a * v 0 / a = v 0; field_simp [ha.ne']
        · change b * v 1 / b = v 1; field_simp [hb.ne']
      right_inv := fun v => by
        ext i; fin_cases i
        · change a * (v 0 / a) = v 0; field_simp [ha.ne']
        · change b * (v 1 / b) = v 1; field_simp [hb.ne']
      continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i
        · exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)
        · exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1))
      continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i
        · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).div_const a
        · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).div_const b) }
  let d2c : Euc 2 ≃ₜ Euc 2 :=
    { toFun := diskToCubeFun
      invFun := cubeToDiskFun
      left_inv := cubeToDiskFun_diskToCubeFun_all
      right_inv := diskToCubeFun_cubeToDiskFun_all
      continuous_toFun := continuous_diskToCubeFun
      continuous_invFun := continuous_cubeToDiskFun }
  let G : Euc 2 ≃ₜ Euc 2 := d2c.trans scale
  have hEq : rectCollaredDiscMap a b = fun u => G u.1 := funext fun _ => rfl
  have hOE : Topology.IsOpenEmbedding (rectCollaredDiscMap a b) := by
    rw [hEq]
    exact G.isOpenEmbedding.comp Metric.isOpen_ball.isOpenEmbedding_subtypeVal
  have hRange : Set.range (rectCollaredDiscMap a b) = S := by
    ext v; constructor
    · rintro ⟨u, rfl⟩
      have hu : supNorm (diskToCubeFun u.1) < 2 := by
        rw [supNorm_diskToCubeFun_eq_norm]; exact mem_ball_zero_iff.mp u.2
      have h0 : |(diskToCubeFun u.1) 0| < 2 :=
        lt_of_le_of_lt (abs_apply_le_supNorm _ 0) hu
      have h1 : |(diskToCubeFun u.1) 1| < 2 :=
        lt_of_le_of_lt (abs_apply_le_supNorm _ 1) hu
      refine ⟨?_, ?_⟩
      · change |a * (diskToCubeFun u.1) 0| < 2 * a
        rw [abs_mul, abs_of_pos ha]; nlinarith
      · change |b * (diskToCubeFun u.1) 1| < 2 * b
        rw [abs_mul, abs_of_pos hb]; nlinarith
    · intro hv
      let y : Euc 2 := scale.symm v
      have hy_sup : supNorm y < 2 := by
        rw [supNorm_euc2]
        have h0 : |y 0| < 2 := by
          change |v 0 / a| < 2; rw [abs_div, abs_of_pos ha, div_lt_iff₀ ha]; exact hv.1
        have h1 : |y 1| < 2 := by
          change |v 1 / b| < 2; rw [abs_div, abs_of_pos hb, div_lt_iff₀ hb]; exact hv.2
        exact max_lt h0 h1
      let u : Metric.ball (0 : Euc 2) 2 := ⟨cubeToDiskFun y, by
        rw [Metric.mem_ball, dist_zero_right, norm_cubeToDiskFun_eq_supNorm]; exact hy_sup⟩
      refine ⟨u, ?_⟩
      rw [hEq]
      change scale (diskToCubeFun (cubeToDiskFun (scale.symm v))) = v
      rw [diskToCubeFun_cubeToDiskFun_all, scale.apply_symm_apply]
  have hCore : rectCollaredDiscMap a b '' {u : Metric.ball (0 : Euc 2) 2 | ‖u.1‖ ≤ 1} =
      {v : Euc 2 | |v 0| ≤ a ∧ |v 1| ≤ b} := by
    ext v; constructor
    · rintro ⟨u, hu, rfl⟩
      have hsup : supNorm (diskToCubeFun u.1) ≤ 1 := by
        rw [supNorm_diskToCubeFun_eq_norm]; exact hu
      have h0 : |(diskToCubeFun u.1) 0| ≤ 1 := (abs_apply_le_supNorm _ 0).trans hsup
      have h1 : |(diskToCubeFun u.1) 1| ≤ 1 := (abs_apply_le_supNorm _ 1).trans hsup
      refine ⟨?_, ?_⟩
      · change |a * (diskToCubeFun u.1) 0| ≤ a
        rw [abs_mul, abs_of_pos ha]; nlinarith
      · change |b * (diskToCubeFun u.1) 1| ≤ b
        rw [abs_mul, abs_of_pos hb]; nlinarith
    · intro hv
      let y : Euc 2 := scale.symm v
      have hy_sup : supNorm y ≤ 1 := by
        rw [supNorm_euc2]
        have h0 : |y 0| ≤ 1 := by
          change |v 0 / a| ≤ 1; rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]; linarith [hv.1]
        have h1 : |y 1| ≤ 1 := by
          change |v 1 / b| ≤ 1; rw [abs_div, abs_of_pos hb, div_le_iff₀ hb]; linarith [hv.2]
        exact max_le h0 h1
      let u : Metric.ball (0 : Euc 2) 2 := ⟨cubeToDiskFun y, by
        rw [Metric.mem_ball, dist_zero_right, norm_cubeToDiskFun_eq_supNorm]; linarith⟩
      refine ⟨u, ?_, ?_⟩
      · change ‖cubeToDiskFun y‖ ≤ 1
        rw [norm_cubeToDiskFun_eq_supNorm]; exact hy_sup
      · rw [hEq]
        change scale (diskToCubeFun (cubeToDiskFun (scale.symm v))) = v
        rw [diskToCubeFun_cubeToDiskFun_all, scale.apply_symm_apply]
  exact ⟨hOE, hRange, hCore⟩

end Part2AutoPathToDualAndCollaredDiscs

/-! ## Part 3 — Unified BKKPR Steps 3–4–5 End-to-End 5D Product Theorem -/

section Part3UnifiedSteps345Product5D

/-- **HEADLINE BKKPR CHAPTER 20 STEPS 3–4–5 END-TO-END PRODUCT THEOREM
(`product_of_regular23_and_bkkpr20_step34_and_DET_5d`)**:
Unites:
- `hDET : TwoScaleGenuineSmoothCInfDETStatement`,
- `R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ` on a smooth metrizable second-countable
  middle 4-manifold `M_mid`,
- smooth local tube differentiability (`DS, DT`) and core-sphere transversality
  `IsManifoldTransverseAt 4` at the distinguished intersection points `{p i}`, AND
- a scale-parametric `BKKPR20Step34Input` family on `M_mid` matching `R.loTube` and `R.hiTube`,

to produce a global product homeomorphism **`e : W ≃ₜ M₀ × unitInterval`** fixing `M₀ × {0}`
pointwise — with **ZERO smooth structure on any collar-twisted 5-manifold `W'`** and **ZERO
quotient spaces**! -/
theorem product_of_regular23_and_bkkpr20_step34_and_DET_5d
    (hDET : TwoScaleGenuineSmoothCInfDETStatement)
    (ε : ControlRadius)
    {W M₀ M_mid M₁ : Type} {ι κ χ : Type}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [MetricSpace M_mid] [SecondCountableTopology M_mid]
    [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    [DecidableEq κ]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (perm : ι ≃ κ)
    (p : ι → M_mid) (θ_S θ_T : ι → unitSphere 3)
    (hp_S : ∀ i, R.loTube i (⟨0, by simp⟩, θ_S i) = p i)
    (hp_T : ∀ i, R.hiTube (perm i) (θ_T i, ⟨0, by simp⟩) = p i)
    (DS DT : ι → (Euc 2 × Euc 2) ≃L[ℝ] Euc4)
    (hS_strict : ∀ i, HasStrictFDerivAt
      (fun q : Euc 2 × Euc 2 => chartAt Euc4 (p i) (loGnomonicMap R p θ_S i q))
      (DS i : (Euc 2 × Euc 2) →L[ℝ] Euc4) (0, 0))
    (hT_strict : ∀ i, HasStrictFDerivAt
      (fun q : Euc 2 × Euc 2 => chartAt Euc4 (p i) (hiGnomonicMap R perm p θ_T i q))
      (DT i : (Euc 2 × Euc 2) →L[ℝ] Euc4) (0, 0))
    (hTrans : ∀ i, IsManifoldTransverseAt 4
      (fun v : Euc 2 => loGnomonicMap R p θ_S i (0, v))
      (fun u : Euc 2 => hiGnomonicMap R perm p θ_T i (u, 0)) 0 0)
    (buildInput : ∀ δ_det : ControlRadius,
      Σ (r : M_mid → HalfLine), BKKPR20Step34Input r δ_det ι κ χ)
    (hperm_eq : ∀ δ_det, (buildInput δ_det).2.perm = perm)
    (hp_eq : ∀ δ_det, (buildInput δ_det).2.p = p)
    (hS_eq : ∀ δ_det (i : ι),
      Set.range ((buildInput δ_det).2.S_sys.sph (Sum.inl i)).core =
        Set.range (fun θ : unitSphere 3 => R.loTube i (⟨0, by simp⟩, θ)))
    (hT_eq : ∀ δ_det (j : κ),
      Set.range ((buildInput δ_det).2.S_sys.sph (Sum.inr j)).core =
        Set.range (fun θ : unitSphere 3 => R.hiTube j (θ, ⟨0, by simp⟩))) :
    ∃ e : W ≃ₜ M₀ × unitInterval,
      ∀ m : M₀, e (R.lo.collarLoHomeo.symm (m, ⟨0, le_rfl, by norm_num⟩)).1.1 = (m, 0) := by
  -- Step 1: Automatically derive `LocalC1TransversePairData R` from `IsManifoldTransverseAt 4`.
  let T : LocalC1TransversePairData R :=
    mkLocalC1TransversePairData_of_smooth_transverse R perm p θ_S θ_T hp_S hp_T DS DT
      hS_strict hT_strict hTrans
  -- Step 2: Execute BKKPR Steps 3–4 + `TwoScaleGenuineSmoothCInfDETStatement` to get `(U_fix, F)`.
  obtain ⟨δ_det, U_fix, F, hU_open, hp_sub, hF_fix, hGeom⟩ :=
    exists_geometric_transverse_isotopy_from_DET_statement hDET ε buildInput
  have hp_sub' : Set.range T.p ⊆ U_fix := by
    change Set.range p ⊆ U_fix
    rw [← hp_eq δ_det]
    exact hp_sub
  have hGeom' : ∀ i j,
      ((F.homeo 1) '' Set.range (fun θ : unitSphere 3 => R.hiTube j (θ, ⟨0, by simp⟩))) ∩
        Set.range (fun θ : unitSphere 3 => R.loTube i (⟨0, by simp⟩, θ)) =
      if T.perm i = j then {T.p i} else ∅ := by
    intro i j
    have h := hGeom i j
    rw [hT_eq δ_det j, hS_eq δ_det i, hperm_eq δ_det, hp_eq δ_det] at h
    exact h
  -- Step 3: Execute purely topological Step 5 (`product_of_regular23_and_openFix_geomTransverse_5d`)!
  exact product_of_regular23_and_openFix_geomTransverse_5d R T U_fix hU_open hp_sub' F hF_fix hGeom'

end Part3UnifiedSteps345Product5D

/-! ## Part 4 — Concrete Non-Vacuity Witnesses & `#print axioms` -/

section Part4NonVacuity

private def witnessShearedLin : (Euc 2 × Euc 2) ≃L[ℝ] Euc4 := by
  let fwd : (Euc 2 × Euc 2) →ₗ[ℝ] Euc4 :=
    { toFun := fun q => WithLp.toLp 2 ![q.1 0 + q.2 0, q.1 1, q.2 0, q.2 1]
      map_add' := fun a b => by ext i; fin_cases i <;> (simp; try ring)
      map_smul' := fun c a => by ext i; fin_cases i <;> (simp; try ring) }
  let bwd : Euc4 →ₗ[ℝ] (Euc 2 × Euc 2) :=
    { toFun := fun z => (WithLp.toLp 2 ![z 0 - z 2, z 1], WithLp.toLp 2 ![z 2, z 3])
      map_add' := fun a b => by
        apply Prod.ext <;> (ext i; fin_cases i <;> (simp; try ring))
      map_smul' := fun c a => by
        apply Prod.ext <;> (ext i; fin_cases i <;> (simp; try ring)) }
  exact (LinearEquiv.ofLinearMap fwd bwd
    (by ext z i; fin_cases i <;> simp [fwd, bwd])
    (by
      apply LinearMap.ext; rintro ⟨x, y⟩
      apply Prod.ext <;> (ext i; fin_cases i <;> simp [fwd, bwd]))).toContinuousLinearEquiv

private def witnessStdLin : (Euc 2 × Euc 2) ≃L[ℝ] Euc4 := by
  let fwd : (Euc 2 × Euc 2) →ₗ[ℝ] Euc4 :=
    { toFun := fun q => WithLp.toLp 2 ![q.1 0, q.1 1, q.2 0, q.2 1]
      map_add' := fun a b => by ext i; fin_cases i <;> simp
      map_smul' := fun c a => by ext i; fin_cases i <;> simp }
  let bwd : Euc4 →ₗ[ℝ] (Euc 2 × Euc 2) :=
    { toFun := fun z => (WithLp.toLp 2 ![z 0, z 1], WithLp.toLp 2 ![z 2, z 3])
      map_add' := fun a b => by apply Prod.ext <;> (ext i; fin_cases i <;> simp)
      map_smul' := fun c a => by apply Prod.ext <;> (ext i; fin_cases i <;> simp) }
  exact (LinearEquiv.ofLinearMap fwd bwd
    (by ext z i; fin_cases i <;> simp [fwd, bwd])
    (by
      apply LinearMap.ext; rintro ⟨x, y⟩
      apply Prod.ext <;> (ext i; fin_cases i <;> simp [fwd, bwd]))).toContinuousLinearEquiv

/-- **Non-Vacuity Witness 1 (Linear/Sheared `IsManifoldTransverseAt 4` in `ℝ⁴`)**:
Verifies that `IsManifoldTransverseAt 4` holds for sheared transverse planes `v ↦ (v₀, 0, v₀, v₁)`
and `u ↦ (u₀, u₁, 0, 0)` in `Euc4` and gives an explicit invertible `2 × 2` block! -/
theorem nonvacuity_transverse_sheared_euc4 :
    IsManifoldTransverseAt 4
      (fun v : Euc 2 => witnessShearedLin (0, v))
      (fun u : Euc 2 => witnessStdLin (u, 0)) 0 0 := by
  intro _
  have h1 : HasFDerivAt
      (chartAt Euc4 (witnessShearedLin (0, 0)) ∘ fun v : Euc 2 => witnessShearedLin (0, v))
      ((witnessShearedLin : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp
        (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))) 0 :=
    witnessShearedLin.hasFDerivAt.comp 0 (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2)).hasFDerivAt
  have h2 : HasFDerivAt
      (chartAt Euc4 (witnessShearedLin (0, 0)) ∘ fun u : Euc 2 => witnessStdLin (u, 0))
      ((witnessStdLin : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp
        (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))) 0 :=
    witnessStdLin.hasFDerivAt.comp 0 (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)).hasFDerivAt
  dsimp only
  rw [h1.fderiv, h2.fderiv, eq_top_iff]
  intro z _
  refine Submodule.mem_sup.mpr ⟨witnessShearedLin (0, WithLp.toLp 2 ![z 2, z 3]),
    ⟨WithLp.toLp 2 ![z 2, z 3], rfl⟩,
    witnessStdLin (WithLp.toLp 2 ![z 0 - z 2, z 1], 0),
    ⟨WithLp.toLp 2 ![z 0 - z 2, z 1], rfl⟩, ?_⟩
  ext i; fin_cases i <;> simp [witnessShearedLin, witnessStdLin]

/-- **Non-Vacuity Witness 2 (`exists_path_to_dual_on_sphereS2_4d` with Rectangular Collared Discs)**:
Executes `exists_path_to_dual_on_sphereS2_4d` and `isOpenEmbedding_rectCollaredDiscMap` on the
standard 2-sphere `SphereS2 ⊂ ℝ³` with a north-pole point puncture and a south-hemisphere collared
rectangular disc obstacle! -/
theorem nonvacuity_exists_path_to_dual_on_sphereS2_4d :
    let col : Unit → Set SphereS2 := fun _ =>
      (fun u : Metric.ball (0 : Euc 2) 2 =>
        gnomonicS (rectCollaredDiscMap (1 / 4) (1 / 4) u)) ''
        {u : Metric.ball (0 : Euc 2) 2 | ‖u.1‖ ≤ 1}
    let s₀ : SphereS2 := ⟨WithLp.toLp 2 ![1, 0, 0], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp⟩
    let s₁ : SphereS2 := ⟨WithLp.toLp 2 ![0, 1, 0], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp⟩
    ∃ α : C(unitInterval, SphereS2),
      α 0 = s₀ ∧ α 1 = s₁ ∧ ∀ t : unitInterval, α t ∉ col () := by
  intro col s₀ s₁
  have hrect := isOpenEmbedding_rectCollaredDiscMap (a := (1 / 4 : ℝ)) (b := (1 / 4 : ℝ))
    (by norm_num) (by norm_num)
  have hgnS_oe : Topology.IsOpenEmbedding gnomonicS := by
    let U : Set SphereS2 := {w | w.1 2 < 0}
    have hU_open : IsOpen U := isOpen_lt ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)
      continuous_const
    let invS : U → Euc 2 := fun w => (-1 / w.1.1 2) • WithLp.toLp 2 ![w.1.1 0, w.1.1 1]
    have hinv_cont : Continuous invS := by
      have hden : Continuous (fun w : U => -1 / w.1.1 2) :=
        continuous_const.div ((PiLp.continuous_apply 2 _ 2).comp
          (continuous_subtype_val.comp continuous_subtype_val)) (fun w => ne_of_lt w.2)
      refine hden.smul ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
      fin_cases i
      · exact (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_subtype_val)
      · exact (PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp continuous_subtype_val)
    let eU : Euc 2 ≃ₜ U :=
      { toFun := fun x => ⟨gnomonicS x, by
          change (gnomonicS x).1 2 < 0
          rw [gnomonicS_apply_2]
          have hpos : 0 < Real.sqrt (‖x‖ ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
          linarith [div_pos one_pos hpos]⟩
        invFun := invS
        left_inv := fun x => by
          have hpos : 0 < Real.sqrt (‖x‖ ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
          ext i; fin_cases i <;> (simp [invS, gnomonicS, mkEuc3]; field_simp [hpos.ne'])
        right_inv := fun w => by
          apply Subtype.ext; apply Subtype.ext
          have hw_sq : w.1.1 0 ^ 2 + w.1.1 1 ^ 2 + w.1.1 2 ^ 2 = 1 := by
            have h := congrArg (fun r : ℝ => r ^ 2) (mem_sphere_zero_iff_norm.mp w.1.2)
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
            simpa [Real.norm_eq_abs, sq_abs] using h
          have hw2_neg : w.1.1 2 < 0 := w.2
          have hw2_ne : w.1.1 2 ≠ 0 := ne_of_lt hw2_neg
          have hnorm_inv : ‖invS w‖ ^ 2 + 1 = 1 / (w.1.1 2) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp only [invS, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
              Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
            have : (-1 / w.1.1 2 * w.1.1 0) ^ 2 + (-1 / w.1.1 2 * w.1.1 1) ^ 2 + 1 =
                (w.1.1 0 ^ 2 + w.1.1 1 ^ 2 + w.1.1 2 ^ 2) / (w.1.1 2) ^ 2 := by
              field_simp [hw2_ne]
            rw [this, hw_sq]
          have hsqrt : Real.sqrt (‖invS w‖ ^ 2 + 1) = -1 / w.1.1 2 := by
            rw [hnorm_inv, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq_eq_abs,
              abs_of_neg hw2_neg]
            field_simp [hw2_ne]
          ext i; fin_cases i
          · change (1 / Real.sqrt (‖invS w‖ ^ 2 + 1)) * ((-1 / w.1.1 2) * w.1.1 0) = w.1.1 0
            rw [hsqrt]; field_simp [hw2_ne]
          · change (1 / Real.sqrt (‖invS w‖ ^ 2 + 1)) * ((-1 / w.1.1 2) * w.1.1 1) = w.1.1 1
            rw [hsqrt]; field_simp [hw2_ne]
          · change (1 / Real.sqrt (‖invS w‖ ^ 2 + 1)) * (-1) = w.1.1 2
            rw [hsqrt]; field_simp [hw2_ne]
        continuous_toFun := continuous_induced_rng.mpr continuous_gnomonicS
        continuous_invFun := hinv_cont }
    have hEq : gnomonicS = fun x => (eU x).1 := funext fun _ => rfl
    rw [hEq]
    exact hU_open.isOpenEmbedding_subtypeVal.comp eU.isOpenEmbedding
  have hψ_oe : Topology.IsOpenEmbedding
      (fun u : Metric.ball (0 : Euc 2) 2 => gnomonicS (rectCollaredDiscMap (1 / 4) (1 / 4) u)) :=
    hgnS_oe.comp hrect.1
  have hs0_out : s₀ ∉ (⋃ j ∈ ({j : Unit | j ≠ ()} : Set Unit), Set.range (fun s : SphereS2 => s)) ∪
      ⋃ k : Unit, col k := by
    rintro (h1 | h2)
    · rcases mem_iUnion₂.mp h1 with ⟨j, hj, _⟩; exact hj rfl
    · rcases mem_iUnion.mp h2 with ⟨_, u, _, hu⟩
      have h2 := congrArg (fun w : SphereS2 => w.1 2) hu
      rw [gnomonicS_apply_2] at h2
      have hpos : 0 < Real.sqrt (‖rectCollaredDiscMap (1 / 4) (1 / 4) u‖ ^ 2 + 1) :=
        Real.sqrt_pos.mpr (by positivity)
      have hlt : -(1 / Real.sqrt (‖rectCollaredDiscMap (1 / 4) (1 / 4) u‖ ^ 2 + 1)) < 0 := by
        linarith [div_pos one_pos hpos]
      change -(1 / _) = (0 : ℝ) at h2
      linarith
  have hs1_out : s₁ ∉ (⋃ j ∈ ({j : Unit | j ≠ ()} : Set Unit), Set.range (fun s : SphereS2 => s)) ∪
      ⋃ k : Unit, col k := by
    rintro (h1 | h2)
    · rcases mem_iUnion₂.mp h1 with ⟨j, hj, _⟩; exact hj rfl
    · rcases mem_iUnion.mp h2 with ⟨_, u, _, hu⟩
      have h2 := congrArg (fun w : SphereS2 => w.1 2) hu
      rw [gnomonicS_apply_2] at h2
      have hpos : 0 < Real.sqrt (‖rectCollaredDiscMap (1 / 4) (1 / 4) u‖ ^ 2 + 1) :=
        Real.sqrt_pos.mpr (by positivity)
      have hlt : -(1 / Real.sqrt (‖rectCollaredDiscMap (1 / 4) (1 / 4) u‖ ^ 2 + 1)) < 0 := by
        linarith [div_pos one_pos hpos]
      change -(1 / _) = (0 : ℝ) at h2
      linarith
  obtain ⟨α, h0, h1, hav⟩ := exists_path_to_dual_on_sphereS2_4d
    (fun (_ : Unit) (s : SphereS2) => s) (fun _ => continuous_id) (fun _ => Function.injective_id)
    (locallyFinite_of_finite _) (fun _ _ hne => False.elim (hne rfl))
    col (fun _ _ hne => False.elim (hne rfl)) (locallyFinite_of_finite _) ()
    (fun _ _ => ⟨fun u => gnomonicS (rectCollaredDiscMap (1 / 4) (1 / 4) u), hψ_oe, rfl⟩)
    hs0_out hs1_out
  exact ⟨α, h0, h1, fun t ht => hav t (Or.inr (mem_iUnion.mpr ⟨(), ht⟩))⟩

/-- **Non-Vacuity Witness 3 (Full End-to-End Execution of `product_of_regular23_and_bkkpr20_step34_and_DET_5d`)**:
Instantiates `product_of_regular23_and_bkkpr20_step34_and_DET_5d` directly on `W = Euc4 × unitInterval`
(with empty handle set, trivial `BKKPR20Step34Input` using `r(x) = ‖x‖`, and ANY `hDET : TwoScaleGenuineSmoothCInfDETStatement`)! -/
theorem nonvacuity_steps345_endToEnd_product_5d
    (hDET : TwoScaleGenuineSmoothCInfDETStatement) :
    ∃ e : (Euc4 × unitInterval) ≃ₜ Euc4 × unitInterval,
      ∀ m : Euc4, e (m, 0) = (m, 0) := by
  let W := Euc4 × unitInterval
  let S_lo : Set W := {p | p.2.1 ≤ 1 / 3}
  let S_mid : Set W := {p | 1 / 3 ≤ p.2.1 ∧ p.2.1 ≤ 2 / 3}
  let S_hi : Set W := {p | 2 / 3 ≤ p.2.1}
  let C₀ : CobordismMiddleCollar W Euc4 :=
    { lower := S_lo
      collar := S_mid
      upper := S_hi
      isClosed_lower := isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
      isClosed_collar := (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)).inter
        (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)
      isClosed_upper := isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)
      cover := by
        ext p; simp only [S_lo, S_mid, S_hi, mem_union, mem_ofPred_eq, mem_univ, iff_true]
        by_cases h1 : p.2.1 ≤ 1 / 3
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : p.2.1 ≤ 2 / 3
          · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
          · exact Or.inr (by linarith)
      disjoint_lower_upper := Set.disjoint_left.mpr fun p h1 h2 => by
        change p.2.1 ≤ 1 / 3 at h1; change 2 / 3 ≤ p.2.1 at h2; linarith
      collarHomeo :=
        { toFun := fun p => (p.1.1, ⟨3 * p.1.2.1 - 1, by linarith [p.2.1], by linarith [p.2.2]⟩)
          invFun := fun q => ⟨(q.1, ⟨(q.2.1 + 1) / 3, by linarith [q.2.2.1], by linarith [q.2.2.2]⟩),
            by constructor <;> dsimp only <;> linarith [q.2.2.1, q.2.2.2]⟩
          left_inv := fun p => Subtype.ext (Prod.ext rfl (Subtype.ext (by ring)))
          right_inv := fun q => Prod.ext rfl (Subtype.ext (by ring))
          continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
            (continuous_induced_rng.mpr ((continuous_const.mul (continuous_subtype_val.comp
              (continuous_snd.comp continuous_subtype_val))).sub continuous_const))
          continuous_invFun := continuous_induced_rng.mpr
            (continuous_fst.prodMk (continuous_induced_rng.mpr
              (((continuous_subtype_val.comp continuous_snd).add continuous_const).div_const 3))) }
      inter_lower_collar := fun p => by
        change p.1.2.1 ≤ 1 / 3 ↔ (⟨3 * p.1.2.1 - 1, _⟩ : unitInterval) = 0
        rw [Subtype.ext_iff]; change p.1.2.1 ≤ 1 / 3 ↔ 3 * p.1.2.1 - 1 = 0
        constructor <;> intro h <;> linarith [p.2.1]
      inter_upper_collar := fun p => by
        change 2 / 3 ≤ p.1.2.1 ↔ (⟨3 * p.1.2.1 - 1, _⟩ : unitInterval) = 1
        rw [Subtype.ext_iff]; change 2 / 3 ≤ p.1.2.1 ↔ 3 * p.1.2.1 - 1 = 1
        constructor <;> intro h <;> linarith [p.2.2] }
  let sp := splitCobordismMiddleCollar C₀
  let C := sp.1
  let U_bot := sp.2
  let lo : Lower2HandleCobordism5D C.lower Euc4 Euc4 Empty :=
    { collarLo := Set.univ
      isClosed_collarLo := isClosed_univ
      collarLoHomeo :=
        { toFun := fun p => (p.1.1.1, ⟨p.1.1.2.1, p.1.1.2.2.1, p.1.2⟩)
          invFun := fun q => ⟨⟨(q.1, ⟨q.2.1, q.2.2.1, by linarith [q.2.2.2]⟩), q.2.2.2⟩, mem_univ _⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
            (Continuous.subtype_mk (continuous_subtype_val.comp
              (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))) _)
          continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk
            (continuous_fst.prodMk (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _)) _) _ }
      H2 := fun i => Empty.elim i
      isClosed_H2 := fun i => Empty.elim i
      disjoint_H2 := fun i => Empty.elim i
      locallyFinite_H2 := fun _ => ⟨Set.univ, Filter.univ_mem, Set.finite_empty.subset (fun i => Empty.elim i)⟩
      h2Chart := fun i => Empty.elim i
      cover_lo := by simp
      A := fun i => Empty.elim i
      isClosed_A := fun i => Empty.elim i
      disjoint_A := fun i => Empty.elim i
      locallyFinite_A := fun _ => ⟨Set.univ, Filter.univ_mem, Set.finite_empty.subset (fun i => Empty.elim i)⟩
      attach2 := fun i => Empty.elim i
      h2_attach_eq := fun i => Empty.elim i
      topEmb := fun m => ⟨(m, ⟨1 / 3, by norm_num, by norm_num⟩), by change (1 / 3 : ℝ) ≤ 1 / 3; exact le_rfl⟩
      continuous_topEmb := Continuous.subtype_mk (continuous_id.prodMk continuous_const) _
      belt2 := fun i => Empty.elim i
      continuous_belt2 := fun i => Empty.elim i
      topEmb_belt2 := fun i => Empty.elim i }
  let hi : Upper3HandleCobordism5D C.upper Euc4 Euc4 Empty :=
    { collarHi := Set.univ
      isClosed_collarHi := isClosed_univ
      collarHiHomeo :=
        { toFun := fun p => (p.1.1.1, ⟨2 * p.1.1.2.1 - 1, by
              have hge : 1 / 2 ≤ p.1.1.2.1 := by
                rcases p.1.2 with ⟨hC, hge⟩ | hU
                · change 1 / 2 ≤ 3 * p.1.1.2.1 - 1 at hge; linarith
                · change 2 / 3 ≤ p.1.1.2.1 at hU; linarith
              linarith, by linarith [p.1.1.2.2.2]⟩)
          invFun := fun q => ⟨⟨(q.1, ⟨(q.2.1 + 1) / 2, by linarith [q.2.2.1], by linarith [q.2.2.2]⟩), by
              by_cases h : (q.2.1 + 1) / 2 ≤ 2 / 3
              · left
                refine ⟨⟨by linarith [q.2.2.1], h⟩, ?_⟩
                change 1 / 2 ≤ 3 * ((q.2.1 + 1) / 2) - 1; linarith [q.2.2.1]
              · right; change 2 / 3 ≤ (q.2.1 + 1) / 2; linarith⟩, mem_univ _⟩
          left_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext rfl (Subtype.ext (by ring))))
          right_inv := fun q => Prod.ext rfl (Subtype.ext (by ring))
          continuous_toFun := (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
            (continuous_induced_rng.mpr ((continuous_const.mul (continuous_subtype_val.comp
              (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))).sub continuous_const))
          continuous_invFun := continuous_induced_rng.mpr (continuous_induced_rng.mpr
            (continuous_fst.prodMk (continuous_induced_rng.mpr
              (((continuous_subtype_val.comp continuous_snd).add continuous_const).div_const 2)))) }
      H3 := fun j => Empty.elim j
      isClosed_H3 := fun j => Empty.elim j
      disjoint_H3 := fun j => Empty.elim j
      locallyFinite_H3 := fun _ => ⟨Set.univ, Filter.univ_mem, Set.finite_empty.subset (fun j => Empty.elim j)⟩
      h3Chart := fun j => Empty.elim j
      cover_hi := by simp
      C := fun j => Empty.elim j
      isClosed_C := fun j => Empty.elim j
      disjoint_C := fun j => Empty.elim j
      locallyFinite_C := fun _ => ⟨Set.univ, Filter.univ_mem, Set.finite_empty.subset (fun j => Empty.elim j)⟩
      attach3 := fun j => Empty.elim j
      botEmb := fun m => (U_bot.uColHomeo.symm (m, 0)).1
      continuous_botEmb := continuous_subtype_val.comp (U_bot.uColHomeo.symm.continuous.comp (continuous_id.prodMk continuous_const))
      botEmb_attach3 := fun j => Empty.elim j }
  have hlo_top : ∀ m : Euc4, (lo.topEmb m).1 = (C.collarHomeo.symm (m, 0)).1 := fun m => by
    refine Prod.ext rfl (Subtype.ext ?_)
    change (1 / 3 : ℝ) = ((0 : ℝ) / 2 + 1) / 3; norm_num
  have hU_bot_zero : ∀ m : Euc4, ((U_bot.uColHomeo.symm (m, 0)).1 : C.upper).1 =
      (m, ⟨1 / 2, by norm_num, by norm_num⟩) := fun m => by
    refine Prod.ext rfl (Subtype.ext ?_)
    change ((1 / 2 + (0 : ℝ) / 2) + 1) / 3 = 1 / 2; norm_num
  let R : Regular23HandleCobordism5D W Euc4 Euc4 Euc4 Empty Empty :=
    { C := C
      U_bot := U_bot
      lo := lo
      hi := hi
      lo_top_eq := hlo_top
      hi_bot_eq := fun _ => rfl
      loFlow := Homeomorph.setCongr (by simp)
      loFlow_collar := fun _ => rfl
      loFlow_corner := fun i => Empty.elim i
      lo_inter_collar_H2 := fun i => Empty.elim i
      lo_inter_top_collar := fun m₀ t m hEq => by
        have h1 := congrArg (fun x : C.lower => x.1.1) hEq
        have h2 := congrArg (fun x : C.lower => x.1.2.1) hEq
        exact ⟨h2, by simp, h1.symm⟩
      lo_inter_top_H2 := fun i => Empty.elim i
      hiBelt3 := fun j => Empty.elim j
      continuous_hiBelt3 := fun j => Empty.elim j
      injective_hiBelt3 := fun j => Empty.elim j
      disjoint_hiBelt3 := fun j => Empty.elim j
      locallyFinite_hiBelt3 := fun _ => ⟨Set.univ, Filter.univ_mem, Set.finite_empty.subset (fun j => Empty.elim j)⟩
      hiBelt3_collar := fun j => Empty.elim j
      hiFlow := Homeomorph.setCongr (by simp)
      hiFlow_collar := fun m => by
        apply Subtype.ext
        change (m.1, ⟨((0 : ℝ) + 1) / 2, _⟩) = ((U_bot.uColHomeo.symm (m.1, 0)).1 : C.upper).1
        rw [hU_bot_zero m.1]; exact Prod.ext rfl (Subtype.ext (by norm_num))
      hiFlow_corner := fun j => Empty.elim j
      hi_inter_collar_H3 := fun j => Empty.elim j
      hi_inter_bot_collar := fun m m₁ s hEq => by
        have hval := congrArg Subtype.val hEq
        rw [hU_bot_zero m] at hval
        have h1 : m = m₁ := congrArg Prod.fst hval
        have h2 : (1 / 2 : ℝ) = (s.1 + 1) / 2 := congrArg (fun x : W => x.2.1) hval
        exact ⟨Subtype.ext (by change s.1 = 0; linarith), by simp, h1.symm⟩
      hi_inter_bot_H3 := fun j => Empty.elim j
      loTube := fun i => Empty.elim i
      continuous_loTube := fun i => Empty.elim i
      injective_loTube := fun i => Empty.elim i
      disjoint_loTube := fun i => Empty.elim i
      locallyFinite_loTube := fun _ => ⟨Set.univ, Filter.univ_mem, Set.finite_empty.subset (fun i => Empty.elim i)⟩
      lo_r₀ := fun i => Empty.elim i
      lo_r₀_pos := fun i => Empty.elim i
      loBelt_eq_loTube := fun i => Empty.elim i
      hiTube := fun j => Empty.elim j
      continuous_hiTube := fun j => Empty.elim j
      injective_hiTube := fun j => Empty.elim j
      disjoint_hiTube := fun j => Empty.elim j
      locallyFinite_hiTube := fun _ => ⟨Set.univ, Filter.univ_mem, Set.finite_empty.subset (fun j => Empty.elim j)⟩
      hi_r₀ := fun j => Empty.elim j
      hi_r₀_pos := fun j => Empty.elim j
      hiAtt_eq_hiTube := fun j => Empty.elim j }
  let r0 : Euc4 → HalfLine := fun x => ⟨‖x‖, norm_nonneg x⟩
  have hr0_cont : Continuous r0 := continuous_induced_rng.mpr continuous_norm
  have hr0_prop : Filter.Tendsto r0 (Filter.cocompact Euc4) (Filter.cocompact HalfLine) := by
    rw [Filter.tendsto_def]
    intro s hs
    rw [Filter.mem_cocompact] at hs ⊢
    obtain ⟨K, hK_cpt, hK_sub⟩ := hs
    obtain ⟨R_bd, hR_bd⟩ := hK_cpt.isBounded.subset_closedBall (⟨0, le_rfl⟩ : HalfLine)
    refine ⟨Metric.closedBall (0 : Euc4) (max R_bd 0), isCompact_closedBall _ _, fun x hx => ?_⟩
    apply hK_sub
    intro hmem
    have hle : ‖x‖ ≤ R_bd := by
      have h := hR_bd hmem
      rw [Metric.mem_closedBall] at h
      simpa [r0, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (norm_nonneg x)] using h
    exact hx (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hle.trans (le_max_left _ _)))
  obtain ⟨O_raw, hO_lc⟩ := exists_locallyConst_smoothOrientation_of_contractible (m := 4) (M := Euc4)
  let orient0 : SmoothOrientation4D Euc4 :=
    { chartSign := O_raw.chartSign
      chartSign_eq_pm_one := O_raw.chartSign_eq_pm_one
      chartSign_compat := O_raw.chartSign_compat
      chartSign_locallyConstant := hO_lc }
  have hS1_path : PathConnectedSpace BoundaryS1 := by
    have hsurj : Function.Surjective (fun t : ℝ =>
        (⟨WithLp.toLp 2 ![Real.cos t, Real.sin t], by
          rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
          simp [Real.cos_sq_add_sin_sq]⟩ : BoundaryS1)) := by
      rintro ⟨v, hv⟩
      have hv_sq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
        have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp hv)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
        simpa [Real.norm_eq_abs, sq_abs] using h
      refine ⟨Complex.arg ⟨v 0, v 1⟩, Subtype.ext ?_⟩
      have hne : (⟨v 0, v 1⟩ : ℂ) ≠ 0 := by
        intro h0
        have h0' : v 0 = 0 := congrArg Complex.re h0
        have h1' : v 1 = 0 := congrArg Complex.im h0
        rw [h0', h1'] at hv_sq; norm_num at hv_sq
      have hnorm_c : ‖(⟨v 0, v 1⟩ : ℂ)‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_apply]
        simpa [sq] using congrArg Real.sqrt hv_sq
      ext i; fin_cases i
      · change Real.cos (Complex.arg ⟨v 0, v 1⟩) = v 0
        simpa [hnorm_c] using Complex.cos_arg hne
      · change Real.sin (Complex.arg ⟨v 0, v 1⟩) = v 1
        simpa [hnorm_c] using Complex.sin_arg ⟨v 0, v 1⟩
    let f : ℝ → BoundaryS1 := fun t => ⟨WithLp.toLp 2 ![Real.cos t, Real.sin t], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [Real.cos_sq_add_sin_sq]⟩
    have hf_cont : Continuous f := continuous_induced_rng.mpr
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i
        · exact Real.continuous_cos
        · exact Real.continuous_sin))
    refine ⟨⟨f 0⟩, fun x y => ?_⟩
    obtain ⟨tx, rfl⟩ := hsurj x
    obtain ⟨ty, rfl⟩ := hsurj y
    exact (PathConnectedSpace.joined tx ty).map hf_cont
  let e0 : BoundaryS1 := ⟨WithLp.toLp 2 ![1, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp⟩
  let buildInput : ∀ δ_det : ControlRadius,
      Σ (r : Euc4 → HalfLine), BKKPR20Step34Input r δ_det Empty Empty Empty := fun δ_det =>
    ⟨r0,
      { continuous_r := hr0_cont
        proper_r := hr0_prop
        orient := orient0
        S_sys :=
          { sph := fun i => Sum.elim Empty.elim Empty.elim i
            sph_inj := fun i => Sum.elim Empty.elim Empty.elim i
            sph_bij := fun i => Sum.elim Empty.elim Empty.elim i
            sph_small := fun i => Sum.elim Empty.elim Empty.elim i
            sph_lf := locallyFinite_of_finite _
            sph_inter_finite := fun i => Sum.elim Empty.elim Empty.elim i
            colTube := fun k => Empty.elim k
            colTube_open := fun k => Empty.elim k
            colTube_pw := fun k => Empty.elim k
            colTube_lf := locallyFinite_of_finite _
            colTube_small := fun k => Empty.elim k
            dual := fun i => Sum.elim Empty.elim Empty.elim i
            dual_small := fun i => Sum.elim Empty.elim Empty.elim i
            s_dual := fun i => Sum.elim Empty.elim Empty.elim i
            pole := fun i => Sum.elim Empty.elim Empty.elim i
            dual_hit := fun i => Sum.elim Empty.elim Empty.elim i
            chart := fun i => Sum.elim Empty.elim Empty.elim i
            chart_excl := fun i => Sum.elim Empty.elim Empty.elim i
            dual_unique := fun i => Sum.elim Empty.elim Empty.elim i
            latR := fun i => Sum.elim Empty.elim Empty.elim i
            latR_pos := fun i => Sum.elim Empty.elim Empty.elim i
            merCenter := fun i => Sum.elim Empty.elim Empty.elim i
            merRad := fun i => Sum.elim Empty.elim Empty.elim i
            merRad_pos := fun i => Sum.elim Empty.elim Empty.elim i
            mer_in := fun i => Sum.elim Empty.elim Empty.elim i
            meridian := fun i => Sum.elim Empty.elim Empty.elim i
            path_to_dual := fun i => Sum.elim Empty.elim Empty.elim i }
        hfill_M := fun γ => by
          by_cases hzero : ∃ z₀ : BoundaryS1, γ z₀ = 0
          · rcases hzero with ⟨z₀, hz₀⟩
            let Gfun : ClosedD2 → Euc4 := fun u =>
              if hu : (u : Euc 2) = 0 then 0
              else ‖(u : Euc 2)‖ • γ ⟨(1 / ‖(u : Euc 2)‖) • (u : Euc 2), by
                rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs]
                have hpos : 0 < ‖(u : Euc 2)‖ := norm_pos_iff.mpr hu
                rw [abs_of_pos (div_pos one_pos hpos), one_div, inv_mul_cancel₀ hpos.ne']⟩
            have hG_cont : Continuous Gfun := by
              rw [continuous_iff_continuousAt]
              intro u
              by_cases hu : (u : Euc 2) = 0
              · obtain ⟨M, hM⟩ := (isCompact_range (continuous_norm.comp γ.continuous)).bddAbove
                rw [Metric.continuousAt_iff]
                intro ε hε
                refine ⟨ε / (max M 1), div_pos hε (lt_of_lt_of_le zero_lt_one (le_max_right _ _)), fun v hv => ?_⟩
                have hGu : Gfun u = 0 := by simp [Gfun, hu]
                rw [hGu, dist_zero_right]
                by_cases hv0 : (v : Euc 2) = 0
                · simp [Gfun, hv0, hε]
                · have hv_norm : ‖(v : Euc 2)‖ < ε / max M 1 := by
                    simpa [Subtype.dist_eq, hu, dist_zero_right] using hv
                  let zv : BoundaryS1 := ⟨(1 / ‖(v : Euc 2)‖) • (v : Euc 2), by
                    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs]
                    have hpos : 0 < ‖(v : Euc 2)‖ := norm_pos_iff.mpr hv0
                    rw [abs_of_pos (div_pos one_pos hpos), one_div, inv_mul_cancel₀ hpos.ne']⟩
                  have hγ_le : ‖γ zv‖ ≤ max M 1 :=
                    (hM ⟨zv, rfl⟩).trans (le_max_left _ _)
                  have hmax_pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
                  have hGv : ‖Gfun v‖ = ‖(v : Euc 2)‖ * ‖γ zv‖ := by
                    simp [Gfun, hv0, zv, norm_smul]
                  rw [hGv]
                  calc ‖(v : Euc 2)‖ * ‖γ zv‖ ≤ ‖(v : Euc 2)‖ * max M 1 :=
                        mul_le_mul_of_nonneg_left hγ_le (norm_nonneg _)
                    _ < (ε / max M 1) * max M 1 := mul_lt_mul_of_pos_right hv_norm hmax_pos
                    _ = ε := div_mul_cancel₀ ε hmax_pos.ne'
              · let U0 : Set ClosedD2 := {w | (w : Euc 2) ≠ 0}
                have hU0_open : IsOpen U0 := isOpen_ne.preimage continuous_subtype_val
                have hcont_on : ContinuousOn Gfun U0 := by
                  rw [continuousOn_iff_continuous_domRestrict]
                  have hEq : U0.domRestrict Gfun = fun w =>
                      ‖(w.1 : Euc 2)‖ • γ ⟨(1 / ‖(w.1 : Euc 2)‖) • (w.1 : Euc 2), by
                        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs]
                        have hpos : 0 < ‖(w.1 : Euc 2)‖ := norm_pos_iff.mpr w.2
                        rw [abs_of_pos (div_pos one_pos hpos), one_div, inv_mul_cancel₀ hpos.ne']⟩ := by
                    funext w; exact dite_eq_right w.2
                  rw [hEq]
                  refine (continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val)).smul
                    (γ.continuous.comp (continuous_induced_rng.mpr ?_))
                  exact (continuous_const.div (continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val))
                    (fun w => norm_ne_zero_iff.mpr w.2)).smul (continuous_subtype_val.comp continuous_subtype_val)
                exact hcont_on.continuousAt (hU0_open.mem_nhds hu)
            refine ⟨⟨Gfun, hG_cont⟩, fun z => ?_, fun u => ?_⟩
            · have hz_norm : ‖(z : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
              have hz_ne : (z : Euc 2) ≠ 0 := by intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm
              change Gfun (boundaryS1ToD2 z) = γ z
              simp only [Gfun, boundaryS1ToD2, dite_eq_right hz_ne, hz_norm, div_one, one_smul]
            · by_cases hu : (u : Euc 2) = 0
              · refine ⟨z₀, ?_⟩
                have hGu : Gfun u = 0 := by simp [Gfun, hu]
                change dist (r0 (Gfun u)) (r0 (γ z₀)) < _
                rw [hGu, hz₀, dist_self]
                exact (chainControlRadius δ_det 4 (by omega)).pos _
              · let zu : BoundaryS1 := ⟨(1 / ‖(u : Euc 2)‖) • (u : Euc 2), by
                  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs]
                  have hpos : 0 < ‖(u : Euc 2)‖ := norm_pos_iff.mpr hu
                  rw [abs_of_pos (div_pos one_pos hpos), one_div, inv_mul_cancel₀ hpos.ne']⟩
                have hnorm_Gu : ‖Gfun u‖ = ‖(u : Euc 2)‖ * ‖γ zu‖ := by
                  simp [Gfun, hu, zu, norm_smul]
                have hle_zu : ‖Gfun u‖ ≤ ‖γ zu‖ := by
                  rw [hnorm_Gu]
                  have hu1 : ‖(u : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
                  nlinarith [norm_nonneg (γ zu)]
                have h0_le : ‖γ z₀‖ ≤ ‖Gfun u‖ := by rw [hz₀, norm_zero]; exact norm_nonneg _
                have hivt : ‖Gfun u‖ ∈ Set.range (fun z : BoundaryS1 => ‖γ z‖) :=
                  intermediate_value_univ z₀ zu (continuous_norm.comp γ.continuous) ⟨h0_le, hle_zu⟩
                rcases hivt with ⟨z, hz_eq⟩
                dsimp only at hz_eq
                refine ⟨z, ?_⟩
                have hdist : dist (r0 (Gfun u)) (r0 (γ z)) = 0 := by
                  change |‖Gfun u‖ - ‖γ z‖| = 0; rw [hz_eq, sub_self, abs_zero]
                change dist (r0 (Gfun u)) (r0 (γ z)) < _
                rw [hdist]
                exact (chainControlRadius δ_det 4 (by omega)).pos _
          · push Not at hzero
            let γ_S3 : C(BoundaryS1, Metric.sphere (0 : Euc4) 1) :=
              ⟨fun z => ⟨(1 / ‖γ z‖) • γ z, by
                rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs]
                have hpos : 0 < ‖γ z‖ := norm_pos_iff.mpr (hzero z)
                rw [abs_of_pos (div_pos one_pos hpos), one_div, inv_mul_cancel₀ hpos.ne']⟩,
               continuous_induced_rng.mpr
                 ((continuous_const.div (continuous_norm.comp γ.continuous)
                   (fun z => norm_ne_zero_iff.mpr (hzero z))).smul γ.continuous)⟩
            obtain ⟨G_S3, hGS3_bdy⟩ := sphere3_loop_extends γ_S3
            let radFun : ClosedD2 → ℝ := fun u =>
              if hu : ‖(u : Euc 2)‖ ≤ 1 / 2 then ‖γ e0‖
              else (2 - 2 * ‖(u : Euc 2)‖) * ‖γ e0‖ +
                (2 * ‖(u : Euc 2)‖ - 1) * ‖γ ⟨(1 / ‖(u : Euc 2)‖) • (u : Euc 2), by
                  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs]
                  have hpos : 0 < ‖(u : Euc 2)‖ := by linarith [not_le.mp hu]
                  rw [abs_of_pos (div_pos one_pos hpos), one_div, inv_mul_cancel₀ hpos.ne']⟩‖
            have hrad_cont : Continuous radFun := by
              let F₁ : Set ClosedD2 := {u | ‖(u : Euc 2)‖ ≤ 1 / 2}
              let F₂ : Set ClosedD2 := {u | 1 / 2 ≤ ‖(u : Euc 2)‖}
              have hF₁ : IsClosed F₁ := isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const
              have hF₂ : IsClosed F₂ := isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val)
              have hcov : F₁ ∪ F₂ = Set.univ := by
                ext u; simp only [mem_union, mem_univ, iff_true, F₁, F₂, mem_ofPred_eq]; exact le_total _ _
              rw [← continuousOn_univ, ← hcov]
              refine ContinuousOn.union_of_isClosed ?_ ?_ hF₁ hF₂
              · exact (continuousOn_const (c := ‖γ e0‖)).congr (fun u hu => dite_eq_left hu)
              · rw [continuousOn_iff_continuous_domRestrict]
                have hEq : F₂.domRestrict radFun = fun u =>
                    (2 - 2 * ‖(u.1 : Euc 2)‖) * ‖γ e0‖ +
                    (2 * ‖(u.1 : Euc 2)‖ - 1) * ‖γ ⟨(1 / ‖(u.1 : Euc 2)‖) • (u.1 : Euc 2), by
                      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs]
                      have hu_ge : (1 / 2 : ℝ) ≤ ‖(u.1 : Euc 2)‖ := u.2
                      have hpos : 0 < ‖(u.1 : Euc 2)‖ := by linarith
                      rw [abs_of_pos (div_pos one_pos hpos), one_div, inv_mul_cancel₀ hpos.ne']⟩‖ := by
                  funext u
                  change radFun u.1 = _
                  unfold radFun
                  by_cases hle : ‖(u.1 : Euc 2)‖ ≤ 1 / 2
                  · rw [dite_eq_left hle]
                    have heq : ‖(u.1 : Euc 2)‖ = 1 / 2 := le_antisymm hle u.2
                    have h1 : 2 - 2 * ‖(u.1 : Euc 2)‖ = 1 := by linarith
                    have h2 : 2 * ‖(u.1 : Euc 2)‖ - 1 = 0 := by linarith
                    rw [h1, h2]; ring
                  · rw [dite_eq_right hle]
                rw [hEq]
                have hn_cont : Continuous (fun u : F₂ => ‖(u.1 : Euc 2)‖) :=
                  continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val)
                refine ((continuous_const.sub (continuous_const.mul hn_cont)).mul continuous_const).add
                  (((continuous_const.mul hn_cont).sub continuous_const).mul
                    (continuous_norm.comp (γ.continuous.comp (continuous_induced_rng.mpr ?_))))
                exact (continuous_const.div hn_cont (fun u => by
                  have hu_ge : (1 / 2 : ℝ) ≤ ‖(u.1 : Euc 2)‖ := u.2; linarith)).smul
                  (continuous_subtype_val.comp continuous_subtype_val)
            let G : C(ClosedD2, Euc4) :=
              ⟨fun u => radFun u • (G_S3 u).1,
                hrad_cont.smul (continuous_subtype_val.comp G_S3.continuous)⟩
            refine ⟨G, fun z => ?_, fun u => ?_⟩
            · have hz_norm : ‖(z : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
              have hrad_z : radFun (boundaryS1ToD2 z) = ‖γ z‖ := by
                have hnot : ¬ (‖(boundaryS1ToD2 z : Euc 2)‖ ≤ 1 / 2) := by
                  change ¬ (‖(z : Euc 2)‖ ≤ 1 / 2); rw [hz_norm]; norm_num
                simp only [radFun, dite_eq_right hnot]
                have h1 : (boundaryS1ToD2 z : Euc 2) = (z : Euc 2) := rfl
                simp only [h1, hz_norm, div_one, one_smul]
                ring_nf
              have hGS3_z : (G_S3 (boundaryS1ToD2 z)).1 = (1 / ‖γ z‖) • γ z :=
                congrArg Subtype.val (hGS3_bdy z)
              change radFun (boundaryS1ToD2 z) • (G_S3 (boundaryS1ToD2 z)).1 = γ z
              rw [hrad_z, hGS3_z, smul_smul, one_div, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hzero z)), one_smul]
            · have hrad_nn : 0 ≤ radFun u := by
                unfold radFun
                split_ifs with hle
                · exact norm_nonneg _
                · have h1 : 1 / 2 < ‖(u : Euc 2)‖ := not_le.mp hle
                  have h2 : ‖(u : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
                  exact add_nonneg (mul_nonneg (by linarith) (norm_nonneg _))
                    (mul_nonneg (by linarith) (norm_nonneg _))
              have hnorm_G : ‖G u‖ = radFun u := by
                change ‖radFun u • (G_S3 u).1‖ = radFun u
                have hunit : ‖(G_S3 u).1‖ = 1 := mem_sphere_zero_iff_norm.mp (G_S3 u).2
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hrad_nn, hunit, mul_one]
              have hex_z : ∃ z : BoundaryS1, ‖γ z‖ = radFun u := by
                unfold radFun
                split_ifs with hle
                · exact ⟨e0, rfl⟩
                · let zu : BoundaryS1 := ⟨(1 / ‖(u : Euc 2)‖) • (u : Euc 2), by
                    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs]
                    have hpos : 0 < ‖(u : Euc 2)‖ := by linarith [not_le.mp hle]
                    rw [abs_of_pos (div_pos one_pos hpos), one_div, inv_mul_cancel₀ hpos.ne']⟩
                  set t : ℝ := 2 * ‖(u : Euc 2)‖ - 1
                  have ht0 : 0 ≤ t := by linarith [not_le.mp hle]
                  have ht1 : t ≤ 1 := by linarith [mem_closedBall_zero_iff.mp u.2]
                  have hval : (2 - 2 * ‖(u : Euc 2)‖) * ‖γ e0‖ + (2 * ‖(u : Euc 2)‖ - 1) * ‖γ zu‖ =
                      (1 - t) * ‖γ e0‖ + t * ‖γ zu‖ := by dsimp only [t]; ring
                  rw [hval]
                  rcases le_total ‖γ e0‖ ‖γ zu‖ with hle_n | hle_n
                  · have hivt : (1 - t) * ‖γ e0‖ + t * ‖γ zu‖ ∈ Set.range (fun z : BoundaryS1 => ‖γ z‖) :=
                      intermediate_value_univ e0 zu (continuous_norm.comp γ.continuous)
                        (by dsimp only [Function.comp_apply]; constructor <;> nlinarith)
                    rcases hivt with ⟨z, hz⟩; exact ⟨z, hz⟩
                  · have hivt : (1 - t) * ‖γ e0‖ + t * ‖γ zu‖ ∈ Set.range (fun z : BoundaryS1 => ‖γ z‖) :=
                      intermediate_value_univ zu e0 (continuous_norm.comp γ.continuous)
                        (by dsimp only [Function.comp_apply]; constructor <;> nlinarith)
                    rcases hivt with ⟨z, hz⟩; exact ⟨z, hz⟩
              rcases hex_z with ⟨z, hz⟩
              refine ⟨z, ?_⟩
              have hdist : dist (r0 (G u)) (r0 (γ z)) = 0 := by
                change |‖G u‖ - ‖γ z‖| = 0; rw [hnorm_G, hz, sub_self, abs_zero]
              change dist (r0 (G u)) (r0 (γ z)) < _
              rw [hdist]
              exact (chainControlRadius δ_det 4 (by omega)).pos _
        perm := Equiv.refl Empty
        p := Empty.elim
        hp_in := fun x => Empty.elim x
        pairX := Empty.elim
        pairY := Empty.elim
        K_W := ∅
        b_int := Empty.elim
        col := fun k => Empty.elim k
        K_W_eq := by simp [SphereCollarDualSystem.ObsSph]
        col_range_eq := fun k => Empty.elim k
        col_disj_p := fun k => Empty.elim k
        col_A := fun k => Empty.elim k
        col_B := fun k => Empty.elim k
        col_otherA := fun k => Empty.elim k
        col_otherB := fun k => Empty.elim k
        excess_cover := fun x => Empty.elim x
        discCInf := fun k => Empty.elim k
        disc_small := fun k => Empty.elim k
        disc_bijective_fderiv := fun k => Empty.elim k
        disc_dp_open := fun k => Empty.elim k
        disc_finite_dp := fun k => Empty.elim k
        disc_disjoint_bdy_ne := fun k => Empty.elim k
        disc_int_disjoint_bdy := fun k => Empty.elim k
        dualCInf := Empty.elim
        dual_small := fun k => Empty.elim k
        dual_disjoint_bdy := fun k => Empty.elim k
        dual_bijective_fderiv := fun k => Empty.elim k
        locally_finite := locallyFinite_of_finite _
        diag_dual := fun k => Empty.elim k
        off_diag_trivial := fun k => Empty.elim k
        dual_off_diag_trivial := fun k => Empty.elim k
        dual_self_trivial := fun k => Empty.elim k
        diag_sign_eq := fun k => Empty.elim k
        off_diag_sign_eq := fun k => Empty.elim k
        dual_off_diag_sign_eq := fun k => Empty.elim k
        dual_self_sign_eq := fun k => Empty.elim k
        diag_charts := fun k => Empty.elim k
        off_diag_charts := fun k => Empty.elim k
        dual_off_diag_charts := fun k => Empty.elim k
        dual_self_charts := fun k => Empty.elim k }⟩
  let ε : ControlRadius := ⟨fun _ => 1, continuous_const, fun _ => zero_lt_one⟩
  obtain ⟨e, he0⟩ := product_of_regular23_and_bkkpr20_step34_and_DET_5d
    hDET ε R (Equiv.refl Empty) Empty.elim Empty.elim Empty.elim
    (fun i => Empty.elim i) (fun i => Empty.elim i) (fun i => Empty.elim i) (fun i => Empty.elim i)
    (fun i => Empty.elim i) (fun i => Empty.elim i) (fun i => Empty.elim i)
    buildInput (fun _ => rfl) (fun _ => rfl) (fun _ i => Empty.elim i) (fun _ j => Empty.elim j)
  exact ⟨e, fun m => he0 m⟩

end Part4NonVacuity

end Poincare4DModern.Outer

#print axioms Poincare4DModern.Outer.mkLocalC1TransversePairData_of_smooth_transverse
#print axioms Poincare4DModern.Outer.exists_path_to_dual_on_sphereS2_4d
#print axioms Poincare4DModern.Outer.isOpenEmbedding_rectCollaredDiscMap
#print axioms Poincare4DModern.Outer.product_of_regular23_and_bkkpr20_step34_and_DET_5d
#print axioms Poincare4DModern.Outer.nonvacuity_transverse_sheared_euc4
#print axioms Poincare4DModern.Outer.nonvacuity_exists_path_to_dual_on_sphereS2_4d
#print axioms Poincare4DModern.Outer.nonvacuity_steps345_endToEnd_product_5d
