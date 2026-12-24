import Submission.P4D.Port436
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Submission.P4D.Poincare4DModern.Core.SmoothCInfDET
import Submission.P4D.Poincare4DModern.Core.Smooth4DSurgeryMoves
import Submission.P4D.Poincare4DModern.DiffTop.TubularAndMorse
import Submission.P4D.Poincare4DModern.DiffTop.SardTransversality

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# `C^∞` Transverse Crossing Straightening Charts & Global `CInfFramedDisc` Builder on Smooth 4-Manifolds
(Hirsch *Differential Topology*; Behrens–Kalmár–Kim–Powell–Ray 2021, Chapters 11, 15, 16, 20)

This module closes two foundational differential-topological links needed by both the 4D Disc
Embedding pipeline (Pillar 1) and the 5D middle-level Whitney cancellation pipeline (Pillar 2):

1. **Part 1 — Exact `C^∞` Transverse Crossing Straightening (`exists_maxSmoothTransverseChart_of_manifold_transverse`)**:
   - Defines `MaxSmoothChart4D M K` and `MaxSmoothTransverseChart r δ K A B p` using the full
     smooth maximal atlas `IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M` (with canonical embedding
     `SmoothChart4D.toMax`).
   - Given ANY two `C^∞` maps `g₁, g₂ : Euc 2 → M` meeting transversely at `g₁ x₁ = g₂ x₂ = p ∈ M \ K`
     in ANY smooth metrizable 4-manifold `M` (with continuous control `r : M → HalfLine` and
     `δ : ControlRadius`), applies the `C^∞` Inverse Function Theorem (`ContDiffAt.toOpenPartialHomeomorph`)
     to the explicit map
     `Ψ(z) := (e₀ ∘ g₁)(x₁ + projLeft z) + (e₀ ∘ g₂)(x₂ + projRight z) - e₀ p`
     to unconditionally construct a `C^∞` maximal-atlas straightening chart `C : MaxSmoothChart4D M K`
     with `C.scaledEmbed 0 = p`, `4 * C.scale < C.radius`, `HasControlDiameter r δ C.imgBall`,
     `C.scaledEmbed '' (PlaneA ∩ closedBall 0 1) ⊆ g₁ '' U₁`, and
     `C.scaledEmbed '' (PlaneB ∩ closedBall 0 1) ⊆ g₂ '' U₂`!

2. **Part 2 — Global `C^∞` Radial Handle Extension & `CInfFramedDisc` Builder**:
   - Constructs the explicit globally `C^∞` radial squashing map
     `radialHandleSquash R (z) = (1 / √(1 + φ(‖z‖²) * (‖z‖² / b))) • z` (`√2 < R`), proved:
     - `ContDiff ℝ ∞ (radialHandleSquash R hR)`,
     - `radialHandleSquash R hR (handleToEuc4 p) = handleToEuc4 p` for EVERY `p : StandardHandle`,
     - `∀ z : Euc4, radialHandleSquash R hR z ∈ Metric.ball 0 R`!
   - Proves **`cinfFramedDisc_of_bijective_normalExp_manifold`**: ANY `C^∞` map `E : Euc 4 → M` on an
     open neighborhood `Ω ⊇ Metric.closedBall 0 R` (`√2 < R`) of `handleToEuc4 '' StandardHandle`
     that avoids `K`, agrees with `b : FramedDiskBoundary M K` on `attachingRegion`, and has
     bijective chart differential at every point of `handleToEuc4 '' StandardHandle` yields a
     **GENUINE `CInfFramedDisc b`** (with global `C^∞` `extMap : Euc 4 → M` and Inverse Function
     Theorem `locally_injective` on `StandardHandle`)!

3. **Part 3 — Concrete Non-Vacuity Witness on Curved Paraboloid Sheets in `ℝ⁴`**:
   - Straightens the two genuinely nonlinear `C^∞` paraboloid sheets `(u, v) ↦ (u, v, u², v²)` and
     `(u, v) ↦ (u², v², u, v)` meeting transversely at `0 ∈ ℝ⁴` via a genuine nonlinear `C^∞`
     maximal-atlas chart!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

/-! ## Part 1 — Maximal-Atlas `C^∞` Charts & Transverse Crossing Straightening -/

section MaxSmoothTransverseCharts

/-- A smooth local 4D chart on `M \ K` belonging to the full `C^∞` maximal atlas
`IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M`. Unlike a base-atlas chart, this includes arbitrary
nonlinear `C^∞` local coordinate straightenings (e.g., straightening two curved transverse surfaces
onto `PlaneA` and `PlaneB`). -/
structure MaxSmoothChart4D (M : Type) [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] (K : Set M) where
  e : OpenPartialHomeomorph M Euc4
  e_mem_maximalAtlas : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M
  center : Euc4
  radius : ℝ
  radius_pos : 0 < radius
  scale : ℝ
  scale_pos : 0 < scale
  closedBall_subset_target : Metric.closedBall center radius ⊆ e.target
  disjoint_K : Disjoint (e.symm '' Metric.closedBall center radius) K

namespace MaxSmoothChart4D

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}

/-- Canonical upgrade of any base-atlas `SmoothChart4D` to `MaxSmoothChart4D`. -/
def ofSmoothChart4D (C : SmoothChart4D M K) : MaxSmoothChart4D M K where
  e := C.e
  e_mem_maximalAtlas := C.e_mem_atlas
  center := C.center
  radius := C.radius
  radius_pos := C.radius_pos
  scale := C.scale
  scale_pos := C.scale_pos
  closedBall_subset_target := C.closedBall_subset_target
  disjoint_K := C.disjoint_K

/-- Canonical conversion from `MaxSmoothChart4D` back to `SmoothChart4D` (now using the full
`C^∞` maximal atlas!). -/
def toSmoothChart4D (C : MaxSmoothChart4D M K) : SmoothChart4D M K where
  e := C.e
  e_mem_atlas := C.e_mem_maximalAtlas
  center := C.center
  radius := C.radius
  radius_pos := C.radius_pos
  scale := C.scale
  scale_pos := C.scale_pos
  closedBall_subset_target := C.closedBall_subset_target
  disjoint_K := C.disjoint_K

def imgBall (C : MaxSmoothChart4D M K) : Set M :=
  C.e.symm '' Metric.closedBall C.center C.radius

def imgOpenBall (C : MaxSmoothChart4D M K) : Set M :=
  C.e.symm '' Metric.ball C.center C.radius

def scaledAffine (C : MaxSmoothChart4D M K) (z : Euc4) : Euc4 :=
  C.center + C.scale • z

def scaledEmbed (C : MaxSmoothChart4D M K) (z : Euc4) : M :=
  C.e.symm (C.scaledAffine z)

@[simp] lemma scaledEmbed_zero (C : MaxSmoothChart4D M K) :
    C.scaledEmbed 0 = C.e.symm C.center := by
  simp [scaledEmbed, scaledAffine]

lemma isCompact_imgBall (C : MaxSmoothChart4D M K) : IsCompact C.imgBall :=
  (isCompact_closedBall C.center C.radius).image_of_continuousOn
    (C.e.continuousOn_symm.mono C.closedBall_subset_target)

lemma contMDiffOn_symm (C : MaxSmoothChart4D M K) :
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e.symm C.e.target :=
  contMDiffOn_symm_of_mem_maximalAtlas C.e_mem_maximalAtlas

lemma contMDiffOn_scaledEmbed (C : MaxSmoothChart4D M K) {R : ℝ}
    (hR : R * C.scale ≤ C.radius) :
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.scaledEmbed (Metric.closedBall (0 : Euc4) R) := by
  have haff : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.scaledAffine := by
    unfold scaledAffine
    exact (contDiff_const.add
      ((contDiff_const : ContDiff ℝ ∞ (fun _ : Euc4 => C.scale)).smul contDiff_id)).contMDiff
  refine C.contMDiffOn_symm.comp haff.contMDiffOn ?_
  intro z hz
  apply C.closedBall_subset_target
  rw [Metric.mem_closedBall, scaledAffine, dist_eq_norm, add_sub_cancel_left,
    norm_smul, Real.norm_eq_abs, abs_of_pos C.scale_pos]
  have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
  nlinarith [C.scale_pos]

end MaxSmoothChart4D

/-- A maximal-atlas `C^∞` transverse crossing chart centered at `p ∈ A ∩ B` straightening two
transverse smooth 2D sheets `A, B ⊆ M \ K` onto `PlaneA` and `PlaneB`, with `4 * scale < radius`
and `HasControlDiameter r δ imgBall`! -/
structure MaxSmoothTransverseChart {M : Type} [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (r : M → HalfLine) (δ : ControlRadius) (K : Set M)
    (A B : Set M) (p : M) where
  chart : MaxSmoothChart4D M K
  center_eq : chart.scaledEmbed 0 = p
  scale_four : 4 * chart.scale < chart.radius
  imgBall_small : HasControlDiameter r δ chart.imgBall
  planeA_subset : chart.scaledEmbed '' (PlaneA ∩ Metric.closedBall (0 : Euc4) 1) ⊆ A
  planeB_subset : chart.scaledEmbed '' (PlaneB ∩ Metric.closedBall (0 : Euc4) 1) ⊆ B

/-- Direct conversion of any `MaxSmoothTransverseChart` into a literal `SmoothTransverseChart`! -/
def MaxSmoothTransverseChart.toSmoothTransverseChart
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ : ControlRadius} {K A B : Set M} {p : M}
    (T : MaxSmoothTransverseChart r δ K A B p) :
    SmoothTransverseChart r δ K A B p where
  chart := T.chart.toSmoothChart4D
  center_eq := T.center_eq
  scale_four := T.scale_four
  imgBall_small := T.imgBall_small
  planeA_subset := T.planeA_subset
  planeB_subset := T.planeB_subset

/-- Helper: `projLeft (rfl : 2 + 2 = 4)` vanishes on `PlaneB`, and `projRight` vanishes on `PlaneA`. -/
private lemma projRight_eq_zero_of_mem_planeA {z : Euc4} (hz : z ∈ PlaneA) :
    projRight (rfl : 2 + 2 = 4) z = 0 := by
  ext i
  fin_cases i
  · exact hz.1
  · exact hz.2

private lemma projLeft_eq_zero_of_mem_planeB {z : Euc4} (hz : z ∈ PlaneB) :
    projLeft (rfl : 2 + 2 = 4) z = 0 := by
  ext i
  fin_cases i
  · exact hz.1
  · exact hz.2

private lemma norm_projLeft_le_4 (z : Euc4) : ‖projLeft (rfl : 2 + 2 = 4) z‖ ≤ ‖z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_two, Fin.sum_univ_four]
  have h0 : ‖projLeft (rfl : 2 + 2 = 4) z 0‖ ^ 2 = ‖z 0‖ ^ 2 := rfl
  have h1 : ‖projLeft (rfl : 2 + 2 = 4) z 1‖ ^ 2 = ‖z 1‖ ^ 2 := rfl
  rw [h0, h1]
  linarith [sq_nonneg ‖z 2‖, sq_nonneg ‖z 3‖]

private lemma norm_projRight_le_4 (z : Euc4) : ‖projRight (rfl : 2 + 2 = 4) z‖ ≤ ‖z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_two, Fin.sum_univ_four]
  have h0 : ‖projRight (rfl : 2 + 2 = 4) z 0‖ ^ 2 = ‖z 2‖ ^ 2 := rfl
  have h1 : ‖projRight (rfl : 2 + 2 = 4) z 1‖ ^ 2 = ‖z 3‖ ^ 2 := rfl
  rw [h0, h1]
  linarith [sq_nonneg ‖z 0‖, sq_nonneg ‖z 1‖]

/-- **Core Euclidean `C^∞` Transverse Crossing Straightening Theorem**:
Given ANY two `C^∞` maps `g₁, g₂ : Euc 2 → Euc 4` on open sets `U₁, U₂`, points `x₁ ∈ U₁`, `x₂ ∈ U₂`
with `g₁ x₁ = g₂ x₂ = p₀` and `IsTransverseAt g₁ g₂ x₁ x₂`, and ANY open neighborhood `W ⊆ Euc 4`
of `p₀`, constructs a `C^∞` diffeomorphism `ph : OpenPartialHomeomorph Euc4 Euc4` (`ContDiffOn ∞`
on BOTH `ph.source` and `ph.target`) and a radius `R > 0` such that:
1. `Metric.closedBall 0 R ⊆ ph.source`, `ph 0 = p₀`, and `ph '' Metric.closedBall 0 R ⊆ W`,
2. For every `z ∈ Metric.closedBall 0 R ∩ PlaneA`, `ph z = g₁ (x₁ + projLeft z)` with
   `x₁ + projLeft z ∈ U₁`,
3. For every `z ∈ Metric.closedBall 0 R ∩ PlaneB`, `ph z = g₂ (x₂ + projRight z)` with
   `x₂ + projRight z ∈ U₂`! -/
theorem exists_euc4_smooth_transverse_straightening
    {U₁ U₂ : Set (Euc 2)} {g₁ g₂ : Euc 2 → Euc 4}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hg₁ : ContDiffOn ℝ ∞ g₁ U₁) (hg₂ : ContDiffOn ℝ ∞ g₂ U₂)
    {x₁ x₂ : Euc 2} (hx₁ : x₁ ∈ U₁) (hx₂ : x₂ ∈ U₂)
    (hEq : g₁ x₁ = g₂ x₂) (htrans : IsTransverseAt g₁ g₂ x₁ x₂)
    {W : Set Euc4} (hW : IsOpen W) (hpW : g₁ x₁ ∈ W) :
    ∃ (ph : OpenPartialHomeomorph Euc4 Euc4) (R : ℝ),
      0 < R ∧
      ContDiffOn ℝ ∞ ph ph.source ∧
      ContDiffOn ℝ ∞ ph.symm ph.target ∧
      Metric.closedBall (0 : Euc4) R ⊆ ph.source ∧
      ph 0 = g₁ x₁ ∧
      ph '' Metric.closedBall (0 : Euc4) R ⊆ W ∧
      (∀ z ∈ Metric.closedBall (0 : Euc4) R, z ∈ PlaneA →
        x₁ + projLeft (rfl : 2 + 2 = 4) z ∈ U₁ ∧ ph z = g₁ (x₁ + projLeft (rfl : 2 + 2 = 4) z)) ∧
      (∀ z ∈ Metric.closedBall (0 : Euc4) R, z ∈ PlaneB →
        x₂ + projRight (rfl : 2 + 2 = 4) z ∈ U₂ ∧ ph z = g₂ (x₂ + projRight (rfl : 2 + 2 = 4) z)) := by
  let p₀ : Euc4 := g₁ x₁
  let pL : Euc4 →L[ℝ] Euc 2 := projLeft (rfl : 2 + 2 = 4)
  let pR : Euc4 →L[ℝ] Euc 2 := projRight (rfl : 2 + 2 = 4)
  let Ω : Set Euc4 := {z | x₁ + pL z ∈ U₁ ∧ x₂ + pR z ∈ U₂}
  have hΩ_open : IsOpen Ω :=
    (hU₁.preimage (continuous_const.add pL.continuous)).inter
      (hU₂.preimage (continuous_const.add pR.continuous))
  have h0Ω : (0 : Euc4) ∈ Ω := by
    change x₁ + pL 0 ∈ U₁ ∧ x₂ + pR 0 ∈ U₂
    simp [hx₁, hx₂]
  let Ψ : Euc4 → Euc4 := fun z => g₁ (x₁ + pL z) + g₂ (x₂ + pR z) - p₀
  have hΨ_cd : ContDiffOn ℝ ∞ Ψ Ω := by
    have h1 : ContDiffOn ℝ ∞ (fun z : Euc4 => g₁ (x₁ + pL z)) Ω :=
      hg₁.comp (contDiff_const.add pL.contDiff).contDiffOn (fun _ hz => hz.1)
    have h2 : ContDiffOn ℝ ∞ (fun z : Euc4 => g₂ (x₂ + pR z)) Ω :=
      hg₂.comp (contDiff_const.add pR.contDiff).contDiffOn (fun _ hz => hz.2)
    exact (h1.add h2).sub contDiffOn_const
  have hΨ_at : ContDiffAt ℝ ∞ Ψ 0 := hΨ_cd.contDiffAt (hΩ_open.mem_nhds h0Ω)
  have hg₁_d : DifferentiableAt ℝ g₁ x₁ :=
    (hg₁.contDiffAt (hU₁.mem_nhds hx₁)).differentiableAt (by simp)
  have hg₂_d : DifferentiableAt ℝ g₂ x₂ :=
    (hg₂.contDiffAt (hU₂.mem_nhds hx₂)).differentiableAt (by simp)
  let A : Euc4 →L[ℝ] Euc4 := transverseDiffMap (rfl : 2 + 2 = 4) g₁ g₂ x₁ x₂
  have hΨ_fdA : HasFDerivAt Ψ A 0 := by
    have h1 : HasFDerivAt (fun z : Euc4 => g₁ (x₁ + pL z)) ((fderiv ℝ g₁ x₁).comp pL) 0 := by
      have hlin : HasFDerivAt (fun z : Euc4 => x₁ + pL z) pL 0 := by
        simpa using (hasFDerivAt_const x₁ (0 : Euc4)).fun_add pL.hasFDerivAt
      have hfd1 : HasFDerivAt g₁ (fderiv ℝ g₁ x₁) ((fun z : Euc4 => x₁ + pL z) 0) := by
        change HasFDerivAt g₁ (fderiv ℝ g₁ x₁) (x₁ + pL 0)
        rw [map_zero, add_zero]; exact hg₁_d.hasFDerivAt
      exact hfd1.comp (0 : Euc4) hlin
    have h2 : HasFDerivAt (fun z : Euc4 => g₂ (x₂ + pR z)) ((fderiv ℝ g₂ x₂).comp pR) 0 := by
      have hlin : HasFDerivAt (fun z : Euc4 => x₂ + pR z) pR 0 := by
        simpa using (hasFDerivAt_const x₂ (0 : Euc4)).fun_add pR.hasFDerivAt
      have hfd2 : HasFDerivAt g₂ (fderiv ℝ g₂ x₂) ((fun z : Euc4 => x₂ + pR z) 0) := by
        change HasFDerivAt g₂ (fderiv ℝ g₂ x₂) (x₂ + pR 0)
        rw [map_zero, add_zero]; exact hg₂_d.hasFDerivAt
      exact hfd2.comp (0 : Euc4) hlin
    have hsub : HasFDerivAt Ψ ((fderiv ℝ g₁ x₁).comp pL + (fderiv ℝ g₂ x₂).comp pR - 0) 0 :=
      (h1.fun_add h2).fun_sub (hasFDerivAt_const p₀ (0 : Euc4))
    simpa [A, transverseDiffMap, pL, pR] using hsub
  have hA_det : LinearMap.det A.toLinearMap ≠ 0 := by
    rw [det_ne_zero_iff_range_eq_top]
    unfold A transverseDiffMap
    rw [range_add_comp_proj]
    exact htrans hEq
  let L : Euc4 ≃L[ℝ] Euc4 := continuousLinearEquivOfDetNeZero A hA_det
  have hΨ_fdL : HasFDerivAt Ψ (L : Euc4 →L[ℝ] Euc4) 0 := by
    simpa [L] using hΨ_fdA
  -- Apply Mathlib's `C^∞` Inverse Function Theorem!
  let ph₀ : OpenPartialHomeomorph Euc4 Euc4 :=
    hΨ_at.toOpenPartialHomeomorph Ψ hΨ_fdL (by simp)
  have hΨ_df_cont : ContinuousOn (fderiv ℝ Ψ) Ω :=
    (hΨ_cd.fderiv_of_isOpen hΩ_open (m := 0) (by simp)).continuousOn
  let U_reg : Set Euc4 := {z ∈ Ω | Function.Bijective (fderiv ℝ Ψ z)}
  have hU_reg_open : IsOpen U_reg := isOpen_bijective_clm_on hΩ_open hΨ_df_cont
  let V : Set Euc4 := ph₀.source ∩ U_reg
  have hV_open : IsOpen V := ph₀.open_source.inter hU_reg_open
  have h0V : (0 : Euc4) ∈ V :=
    ⟨hΨ_at.mem_toOpenPartialHomeomorph_source hΨ_fdL (by simp),
      h0Ω, by rw [hΨ_fdL.fderiv]; exact L.bijective⟩
  let ph : OpenPartialHomeomorph Euc4 Euc4 := ph₀.restrOpen V hV_open
  have hph_src : ph.source = V := Set.inter_eq_right.mpr Set.inter_subset_left
  have hph_sub_Ω : ph.source ⊆ Ω := by
    rw [hph_src]; exact fun _ hz => hz.2.1
  have hph_apply : ∀ z, ph z = Ψ z := fun _ => rfl
  have hph_cd : ContDiffOn ℝ ∞ ph ph.source := hΨ_cd.mono hph_sub_Ω
  have hph_symm_cd : ContDiffOn ℝ ∞ ph.symm ph.target := by
    intro y hy
    have hz_src : ph.symm y ∈ ph.source := ph.map_target hy
    rw [hph_src] at hz_src
    have hz_cd : ContDiffAt ℝ ∞ ph (ph.symm y) :=
      hΨ_cd.contDiffAt (hΩ_open.mem_nhds hz_src.2.1)
    let Lz : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ Ψ (ph.symm y)).toLinearMap hz_src.2.2).toContinuousLinearEquiv
    have hLz_fd : HasFDerivAt ph (Lz : Euc4 →L[ℝ] Euc4) (ph.symm y) := by
      have hLeq : (Lz : Euc4 →L[ℝ] Euc4) = fderiv ℝ Ψ (ph.symm y) :=
        ContinuousLinearMap.ext fun _ => rfl
      rw [hLeq]
      exact (hz_cd.differentiableAt (by simp)).hasFDerivAt
    exact (ph.contDiffAt_symm hy hLz_fd hz_cd).contDiffWithinAt
  have hph0 : ph 0 = p₀ := by
    change g₁ (x₁ + pL 0) + g₂ (x₂ + pR 0) - p₀ = p₀
    rw [map_zero, map_zero, add_zero, add_zero, ← hEq]
    abel
  -- Choose `R > 0` so `closedBall 0 R ⊆ V ∩ ph⁻¹(W)`!
  let O_good : Set Euc4 := V ∩ ph ⁻¹' W
  have hO_good_open : IsOpen O_good := by
    have h := ph.continuousOn_toFun.isOpen_inter_preimage ph.open_source hW
    rwa [hph_src] at h
  have h0_good : (0 : Euc4) ∈ O_good := ⟨h0V, by change ph 0 ∈ W; rw [hph0]; exact hpW⟩
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hO_good_open 0 h0_good
  refine ⟨ph, ρ / 2, half_pos hρ_pos, hph_cd, hph_symm_cd, ?_, hph0, ?_, ?_, ?_⟩
  · rw [hph_src]
    intro z hz
    exact (hρ_sub (Metric.closedBall_subset_ball (by linarith) hz)).1
  · rintro _ ⟨z, hz, rfl⟩
    exact (hρ_sub (Metric.closedBall_subset_ball (by linarith) hz)).2
  · intro z hz hzA
    have hzΩ : z ∈ Ω := (hρ_sub (Metric.closedBall_subset_ball (by linarith) hz)).1.2.1
    refine ⟨hzΩ.1, ?_⟩
    change g₁ (x₁ + pL z) + g₂ (x₂ + pR z) - p₀ = g₁ (x₁ + pL z)
    rw [projRight_eq_zero_of_mem_planeA hzA, add_zero, ← hEq]
    abel
  · intro z hz hzB
    have hzΩ : z ∈ Ω := (hρ_sub (Metric.closedBall_subset_ball (by linarith) hz)).1.2.1
    refine ⟨hzΩ.2, ?_⟩
    change g₁ (x₁ + pL z) + g₂ (x₂ + pR z) - p₀ = g₂ (x₂ + pR z)
    rw [projLeft_eq_zero_of_mem_planeB hzB, add_zero]
    abel

/-- Helper: `e₀.trans ph.symm` lies in `IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M` whenever
`e₀ ∈ maximalAtlas` and `ph : OpenPartialHomeomorph Euc4 Euc4` is `C^∞` in both directions. -/
private lemma trans_symm_mem_maximalAtlas_4d
    {M : Type} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {e₀ : OpenPartialHomeomorph M Euc4}
    (he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {ph : OpenPartialHomeomorph Euc4 Euc4}
    (hph_cd : ContDiffOn ℝ ∞ ph ph.source)
    (hph_symm_cd : ContDiffOn ℝ ∞ ph.symm ph.target) :
    e₀.trans ph.symm ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := by
  refine (e₀.trans ph.symm).mem_maximalAtlas_of_contMDiffOn ?_ ?_
  · have he₀_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₀ e₀.source :=
      contMDiffOn_of_mem_maximalAtlas he₀
    have hps_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ph.symm ph.target :=
      hph_symm_cd.contMDiffOn
    exact hps_cd.comp (he₀_cd.mono Set.inter_subset_left) (fun _ hx => hx.2)
  · have he₀s_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₀.symm e₀.target :=
      contMDiffOn_symm_of_mem_maximalAtlas he₀
    have hp_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ph ph.source :=
      hph_cd.contMDiffOn
    exact he₀s_cd.comp (hp_cd.mono Set.inter_subset_left) (fun _ hz => hz.2)

/-- **MANIFOLD `C^∞` TRANSVERSE CROSSING STRAIGHTENING THEOREM
(`exists_maxSmoothTransverseChart_of_manifold_transverse`)**:
In **ANY** smooth metrizable 4-manifold `M` with continuous control `r : M → HalfLine`, positive
control radius `δ : ControlRadius`, and closed obstacle `K ⊆ M`, given ANY two `C^∞` surface maps
`g₁, g₂ : Euc 2 → M` on open sets `U₁, U₂ ⊆ Euc 2` intersecting transversely at
`g₁ x₁ = g₂ x₂ = p ∈ M \ K` (i.e. `IsTransverseAt (e₀ ∘ g₁) (e₀ ∘ g₂) x₁ x₂` in a smooth chart `e₀`
around `p`), **UNCONDITIONALLY** constructs a `C^∞` maximal-atlas straightening chart
`MaxSmoothTransverseChart r δ K (g₁ '' U₁) (g₂ '' U₂) p`! -/
theorem exists_maxSmoothTransverseChart_of_manifold_transverse
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r) (δ : ControlRadius)
    {K : Set M} (hK : IsClosed K)
    {U₁ U₂ : Set (Euc 2)} {g₁ g₂ : Euc 2 → M}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hg₁ : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g₁ U₁)
    (hg₂ : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g₂ U₂)
    {x₁ x₂ : Euc 2} (hx₁ : x₁ ∈ U₁) (hx₂ : x₂ ∈ U₂)
    (hEq : g₁ x₁ = g₂ x₂) (hpK : g₁ x₁ ∉ K)
    {e₀ : OpenPartialHomeomorph M Euc4}
    (he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    (hp_src : g₁ x₁ ∈ e₀.source)
    (htrans : IsTransverseAt (e₀ ∘ g₁) (e₀ ∘ g₂) x₁ x₂) :
    Nonempty (MaxSmoothTransverseChart r δ K (g₁ '' U₁) (g₂ '' U₂) (g₁ x₁)) := by
  let p : M := g₁ x₁
  -- Shrink `U₁, U₂` into open preimages of `e₀.source` so `e₀ ∘ g₁`, `e₀ ∘ g₂` are `ContDiffOn ∞`!
  let V₁ : Set (Euc 2) := U₁ ∩ g₁ ⁻¹' e₀.source
  let V₂ : Set (Euc 2) := U₂ ∩ g₂ ⁻¹' e₀.source
  have hV₁_open : IsOpen V₁ := hg₁.continuousOn.isOpen_inter_preimage hU₁ e₀.open_source
  have hV₂_open : IsOpen V₂ := hg₂.continuousOn.isOpen_inter_preimage hU₂ e₀.open_source
  have hx₁V : x₁ ∈ V₁ := ⟨hx₁, hp_src⟩
  have hx₂V : x₂ ∈ V₂ := ⟨hx₂, show g₂ x₂ ∈ e₀.source from hEq ▸ hp_src⟩
  have he₀_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₀ e₀.source :=
    contMDiffOn_of_mem_maximalAtlas he₀
  have h1_cd : ContDiffOn ℝ ∞ (e₀ ∘ g₁) V₁ :=
    contMDiffOn_iff_contDiffOn.mp
      (he₀_cd.comp (hg₁.mono Set.inter_subset_left) Set.inter_subset_right)
  have h2_cd : ContDiffOn ℝ ∞ (e₀ ∘ g₂) V₂ :=
    contMDiffOn_iff_contDiffOn.mp
      (he₀_cd.comp (hg₂.mono Set.inter_subset_left) Set.inter_subset_right)
  -- Find an open neighborhood `W_M ⊆ e₀.source \ K` of `p` with `HasControlDiameter r δ W_M`!
  have hη_pos : 0 < δ (r p) / 3 := by linarith [δ.pos (r p)]
  have hδ_cont : Continuous (fun x : M => δ (r x)) := δ.continuous_toFun.comp hr
  let W_ctrl : Set M :=
    {x : M | dist (r x) (r p) < δ (r p) / 3 ∧ 2 / 3 * δ (r p) < δ (r x)}
  have hW_ctrl_open : IsOpen W_ctrl :=
    (isOpen_lt (hr.dist continuous_const) continuous_const).inter
      (isOpen_lt continuous_const hδ_cont)
  have hp_ctrl : p ∈ W_ctrl := by
    refine ⟨by simpa [dist_self] using hη_pos, ?_⟩
    linarith [δ.pos (r p)]
  let W_M : Set M := (e₀.source ∩ Kᶜ) ∩ W_ctrl
  have hW_M_open : IsOpen W_M := (e₀.open_source.inter hK.isOpen_compl).inter hW_ctrl_open
  have hp_WM : p ∈ W_M := ⟨⟨hp_src, hpK⟩, hp_ctrl⟩
  let W_euc : Set Euc4 := e₀.target ∩ e₀.symm ⁻¹' W_M
  have hW_euc_open : IsOpen W_euc :=
    e₀.continuousOn_symm.isOpen_inter_preimage e₀.open_target hW_M_open
  have hp_Weuc : (e₀ ∘ g₁) x₁ ∈ W_euc :=
    ⟨e₀.map_source hp_src, by change e₀.symm (e₀ p) ∈ W_M; rw [e₀.left_inv hp_src]; exact hp_WM⟩
  -- Straighten `(e₀ ∘ g₁, e₀ ∘ g₂)` inside `W_euc` via Part 1!
  obtain ⟨ph, R, hR_pos, hph_cd, hph_symm_cd, hR_src, hph0, hR_W, hPlaneA, hPlaneB⟩ :=
    exists_euc4_smooth_transverse_straightening hV₁_open hV₂_open h1_cd h2_cd
      hx₁V hx₂V (congrArg e₀ hEq) htrans hW_euc_open hp_Weuc
  -- Compose chart `e_new := e₀.trans ph.symm ∈ maximalAtlas`!
  let e_new : OpenPartialHomeomorph M Euc4 := e₀.trans ph.symm
  have he_new_max : e_new ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
    trans_symm_mem_maximalAtlas_4d he₀ hph_cd hph_symm_cd
  have hcb_tgt : Metric.closedBall (0 : Euc4) R ⊆ e_new.target := by
    intro z hz
    change z ∈ ph.symm.target ∧ ph.symm.symm z ∈ e₀.target
    refine ⟨hR_src hz, (hR_W ⟨z, hz, rfl⟩).1⟩
  have hdisj_K : Disjoint (e_new.symm '' Metric.closedBall (0 : Euc4) R) K := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hmemK
    have hWM : e₀.symm (ph z) ∈ W_M := (hR_W ⟨z, hz, rfl⟩).2
    exact hWM.1.2 hmemK
  let C : MaxSmoothChart4D M K :=
    { e := e_new
      e_mem_maximalAtlas := he_new_max
      center := 0
      radius := R
      radius_pos := hR_pos
      scale := R / 8
      scale_pos := by linarith
      closedBall_subset_target := hcb_tgt
      disjoint_K := hdisj_K }
  have hcenter : C.scaledEmbed 0 = p := by
    rw [MaxSmoothChart4D.scaledEmbed_zero]
    change e₀.symm (ph 0) = p
    rw [hph0]
    exact e₀.left_inv hp_src
  have hsmall : HasControlDiameter r δ C.imgBall := by
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
    have hw1 : e₀.symm (ph z₁) ∈ W_ctrl := (hR_W ⟨z₁, hz₁, rfl⟩).2.2
    have hw2 : e₀.symm (ph z₂) ∈ W_ctrl := (hR_W ⟨z₂, hz₂, rfl⟩).2.2
    calc dist (r (e₀.symm (ph z₁))) (r (e₀.symm (ph z₂)))
        ≤ dist (r (e₀.symm (ph z₁))) (r p) + dist (r p) (r (e₀.symm (ph z₂))) := dist_triangle _ _ _
      _ = dist (r (e₀.symm (ph z₁))) (r p) + dist (r (e₀.symm (ph z₂))) (r p) := by
          rw [dist_comm (r p)]
      _ < δ (r p) / 3 + δ (r p) / 3 := add_lt_add hw1.1 hw2.1
      _ = 2 / 3 * δ (r p) := by ring
      _ < δ (r (e₀.symm (ph z₁))) := hw1.2
  have hscale_in : ∀ z ∈ Metric.closedBall (0 : Euc4) 1,
      C.scaledAffine z ∈ Metric.closedBall (0 : Euc4) R := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    change ‖(0 : Euc4) + (R / 8) • z‖ ≤ R
    rw [zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < R / 8)]
    nlinarith
  have hA_sub : C.scaledEmbed '' (PlaneA ∩ Metric.closedBall (0 : Euc4) 1) ⊆ g₁ '' U₁ := by
    rintro _ ⟨z, ⟨hzA, hz1⟩, rfl⟩
    have hzR := hscale_in z hz1
    have haffA : C.scaledAffine z ∈ PlaneA := by
      constructor
      · change ((0 : Euc4) + (R / 8) • z) 2 = 0
        simp [hzA.1]
      · change ((0 : Euc4) + (R / 8) • z) 3 = 0
        simp [hzA.2]
    obtain ⟨hmemV1, hph_eq⟩ := hPlaneA (C.scaledAffine z) hzR haffA
    refine ⟨x₁ + projLeft (rfl : 2 + 2 = 4) (C.scaledAffine z), hmemV1.1, ?_⟩
    change g₁ _ = e₀.symm (ph (C.scaledAffine z))
    rw [hph_eq]
    exact (e₀.left_inv hmemV1.2).symm
  have hB_sub : C.scaledEmbed '' (PlaneB ∩ Metric.closedBall (0 : Euc4) 1) ⊆ g₂ '' U₂ := by
    rintro _ ⟨z, ⟨hzB, hz1⟩, rfl⟩
    have hzR := hscale_in z hz1
    have haffB : C.scaledAffine z ∈ PlaneB := by
      constructor
      · change ((0 : Euc4) + (R / 8) • z) 0 = 0
        simp [hzB.1]
      · change ((0 : Euc4) + (R / 8) • z) 1 = 0
        simp [hzB.2]
    obtain ⟨hmemV2, hph_eq⟩ := hPlaneB (C.scaledAffine z) hzR haffB
    refine ⟨x₂ + projRight (rfl : 2 + 2 = 4) (C.scaledAffine z), hmemV2.1, ?_⟩
    change g₂ _ = e₀.symm (ph (C.scaledAffine z))
    rw [hph_eq]
    exact (e₀.left_inv hmemV2.2).symm
  exact ⟨{
    chart := C
    center_eq := hcenter
    scale_four := by change 4 * (R / 8) < R; linarith
    imgBall_small := hsmall
    planeA_subset := hA_sub
    planeB_subset := hB_sub }⟩

end MaxSmoothTransverseCharts

/-! ## Part 2 — Global `C^∞` Radial Handle Extension & `CInfFramedDisc` Builder -/

section GlobalCInfFramedDiscBuilder

/-- Explicit globally `C^∞` radial squashing map `Euc4 → Metric.ball 0 R` (`√2 < R`, i.e.,
`2 < R ^ 2`) that equals the **IDENTITY** identically on `Metric.closedBall 0 (√2)` (and hence
on ALL of `handleToEuc4 '' StandardHandle`)! -/
def radialHandleSquash (R : ℝ) (z : Euc4) : Euc4 :=
  let b : ℝ := (2 + R ^ 2) / 2
  let t : ℝ := ‖z‖ ^ 2
  let φ : ℝ := Real.smoothTransition ((t - 2) / (b - 2))
  (1 / Real.sqrt (1 + φ * (t / b))) • z

lemma handleToEuc4_norm_sq_le_two (p : StandardHandle) :
    ‖handleToEuc4 p‖ ^ 2 ≤ 2 := by
  have h1 : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
  have h2 : ‖(p.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  have h1sq : ‖(p.1 : Euc 2)‖ ^ 2 = (p.1 : Euc 2) 0 ^ 2 + (p.1 : Euc 2) 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have h2sq : ‖(p.2 : Euc 2)‖ ^ 2 = (p.2 : Euc 2) 0 ^ 2 + (p.2 : Euc 2) 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have heq : ‖handleToEuc4 p 0‖ ^ 2 + ‖handleToEuc4 p 1‖ ^ 2 +
      ‖handleToEuc4 p 2‖ ^ 2 + ‖handleToEuc4 p 3‖ ^ 2 =
      ‖(p.1 : Euc 2)‖ ^ 2 + ‖(p.2 : Euc 2)‖ ^ 2 := by
    rw [h1sq, h2sq]
    simp only [Real.norm_eq_abs, sq_abs]
    change (p.1 : Euc 2) 0 ^ 2 + (p.1 : Euc 2) 1 ^ 2 +
        (p.2 : Euc 2) 0 ^ 2 + (p.2 : Euc 2) 1 ^ 2 = _
    ring
  rw [heq]
  nlinarith [norm_nonneg (p.1 : Euc 2), norm_nonneg (p.2 : Euc 2)]

lemma radialHandleSquash_eq_self_of_norm_sq_le_two {R : ℝ} (hR : 2 < R ^ 2)
    {z : Euc4} (hz : ‖z‖ ^ 2 ≤ 2) :
    radialHandleSquash R z = z := by
  unfold radialHandleSquash
  dsimp only
  have hb : 0 < (2 + R ^ 2) / 2 - 2 := by linarith
  have harg : (‖z‖ ^ 2 - 2) / ((2 + R ^ 2) / 2 - 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le
  rw [Real.smoothTransition.zero_of_nonpos harg, zero_mul, add_zero, Real.sqrt_one, div_one, one_smul]

lemma radialHandleSquash_handleToEuc4 {R : ℝ} (hR : 2 < R ^ 2) (p : StandardHandle) :
    radialHandleSquash R (handleToEuc4 p) = handleToEuc4 p :=
  radialHandleSquash_eq_self_of_norm_sq_le_two hR (handleToEuc4_norm_sq_le_two p)

lemma radialHandleSquash_mem_ball {R : ℝ} (hR_pos : 0 < R) (hR : 2 < R ^ 2) (z : Euc4) :
    radialHandleSquash R z ∈ Metric.ball (0 : Euc4) R := by
  rw [mem_ball_zero_iff]
  unfold radialHandleSquash
  dsimp only
  let b : ℝ := (2 + R ^ 2) / 2
  have hb_gt2 : 2 < b := by dsimp [b]; linarith
  have hb_ltR : b < R ^ 2 := by dsimp [b]; linarith
  have hb_pos : 0 < b := by linarith
  let t : ℝ := ‖z‖ ^ 2
  let φ : ℝ := Real.smoothTransition ((t - 2) / (b - 2))
  have hφ0 : 0 ≤ φ := Real.smoothTransition.nonneg _
  have hden_ge1 : 1 ≤ 1 + φ * (t / b) := by
    have : 0 ≤ φ * (t / b) := mul_nonneg hφ0 (div_nonneg (sq_nonneg _) hb_pos.le)
    linarith
  have hsq_pos : 0 < Real.sqrt (1 + φ * (t / b)) := Real.sqrt_pos.mpr (by linarith)
  have hnorm_sq : ‖(1 / Real.sqrt (1 + φ * (t / b))) • z‖ ^ 2 = t / (1 + φ * (t / b)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hsq_pos), mul_pow,
      one_div, inv_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 + φ * (t / b)), inv_mul_eq_div]
  have hlt_sq : ‖(1 / Real.sqrt (1 + φ * (t / b))) • z‖ ^ 2 < R ^ 2 := by
    rw [hnorm_sq]
    by_cases htb : t ≤ b
    · calc t / (1 + φ * (t / b)) ≤ t / 1 :=
            div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one hden_ge1
        _ = t := div_one t
        _ ≤ b := htb
        _ < R ^ 2 := hb_ltR
    · push Not at htb
      have harg : 1 ≤ (t - 2) / (b - 2) := (one_le_div (by linarith)).mpr (by linarith)
      have hφ1 : φ = 1 := Real.smoothTransition.one_of_one_le harg
      rw [hφ1, one_mul]
      have hden_pos : 0 < 1 + t / b := by positivity
      have hlt_b : t / (1 + t / b) < b := by
        rw [div_lt_iff₀ hden_pos]
        have heq : b * (1 + t / b) = b + t := by field_simp [hb_pos.ne']
        linarith
      exact hlt_b.trans hb_ltR
  change ‖(1 / Real.sqrt (1 + φ * (t / b))) • z‖ < R
  nlinarith [norm_nonneg ((1 / Real.sqrt (1 + φ * (t / b))) • z)]

lemma contDiff_radialHandleSquash {R : ℝ} (hR : 2 < R ^ 2) :
    ContDiff ℝ ∞ (radialHandleSquash R) := by
  let b : ℝ := (2 + R ^ 2) / 2
  have hb_gt2 : 2 < b := by dsimp [b]; linarith
  have hb_pos : 0 < b := by linarith
  have ht_sm : ContDiff ℝ ∞ (fun z : Euc4 => ‖z‖ ^ 2) := by
    have hEq : (fun z : Euc4 => ‖z‖ ^ 2) = fun z => z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
      funext z
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [Real.norm_eq_abs, sq_abs, add_assoc]
    rw [hEq]
    have hc : ∀ i : Fin 4, ContDiff ℝ ∞ (fun z : Euc4 => z i ^ 2) := fun i =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).pow 2
    exact (((hc 0).add (hc 1)).add (hc 2)).add (hc 3)
  have hφ_sm : ContDiff ℝ ∞ (fun z : Euc4 => Real.smoothTransition ((‖z‖ ^ 2 - 2) / (b - 2))) :=
    Real.smoothTransition.contDiff.comp ((ht_sm.sub contDiff_const).div_const (b - 2))
  have hden_sm : ContDiff ℝ ∞ (fun z : Euc4 =>
      1 + Real.smoothTransition ((‖z‖ ^ 2 - 2) / (b - 2)) * (‖z‖ ^ 2 / b)) :=
    contDiff_const.add (hφ_sm.mul (ht_sm.div_const b))
  have hden_ne : ∀ z : Euc4,
      1 + Real.smoothTransition ((‖z‖ ^ 2 - 2) / (b - 2)) * (‖z‖ ^ 2 / b) ≠ 0 := fun z => by
    have hnn : 0 ≤ Real.smoothTransition ((‖z‖ ^ 2 - 2) / (b - 2)) * (‖z‖ ^ 2 / b) :=
      mul_nonneg (Real.smoothTransition.nonneg _) (div_nonneg (sq_nonneg _) hb_pos.le)
    linarith
  have hsqrt_sm : ContDiff ℝ ∞ (fun z : Euc4 =>
      Real.sqrt (1 + Real.smoothTransition ((‖z‖ ^ 2 - 2) / (b - 2)) * (‖z‖ ^ 2 / b))) :=
    hden_sm.sqrt hden_ne
  have hsqrt_ne : ∀ z : Euc4,
      Real.sqrt (1 + Real.smoothTransition ((‖z‖ ^ 2 - 2) / (b - 2)) * (‖z‖ ^ 2 / b)) ≠ 0 := fun z => by
    have hnn : 0 ≤ Real.smoothTransition ((‖z‖ ^ 2 - 2) / (b - 2)) * (‖z‖ ^ 2 / b) :=
      mul_nonneg (Real.smoothTransition.nonneg _) (div_nonneg (sq_nonneg _) hb_pos.le)
    exact (Real.sqrt_pos.mpr (by linarith)).ne'
  exact (contDiff_const.div hsqrt_sm hsqrt_ne).smul contDiff_id

/-- **Global `CInfFramedDisc` Builder on ANY Smooth 4-Manifold `M`**:
Given ANY smooth 4-manifold `M`, closed obstacle `K`, framed boundary `b : FramedDiskBoundary M K`,
radius `R > √2` (`2 < R ^ 2`), and ANY `C^∞` map `E : Euc4 → M` on `Metric.ball 0 R` such that:
1. `E` agrees with `b.map` on `attachingRegion`,
2. `E '' Metric.closedBall 0 (Real.sqrt 2)` (or `E '' Metric.ball 0 R`) avoids `K`, and
3. At EVERY `p : StandardHandle`, `E` is a local smooth immersion (bijective chart differential
   in some maximal-atlas chart around `E (handleToEuc4 p)`),
constructs a **GENUINE `CInfFramedDisc b`** (with globally `C^∞` `extMap : Euc4 → M` via
`radialHandleSquash` and `locally_injective` via the Inverse Function Theorem)! -/
def cinfFramedDisc_of_bijective_normalExp_manifold
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (b : FramedDiskBoundary M K)
    {R : ℝ} (hR_pos : 0 < R) (hR : 2 < R ^ 2)
    (E : Euc4 → M)
    (hE_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E (Metric.ball (0 : Euc4) R))
    (hE_bdry : ∀ p : attachingRegion, E (handleToEuc4 p.1) = b.map p)
    (hE_disjK : Disjoint (E '' (handleToEuc4 '' (Set.univ : Set StandardHandle))) K)
    (hE_imm : ∀ p : StandardHandle,
      ∃ e : OpenPartialHomeomorph M Euc4,
        e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M ∧
        E (handleToEuc4 p) ∈ e.source ∧
        Function.Bijective (fderiv ℝ (e ∘ E) (handleToEuc4 p))) :
    CInfFramedDisc b where
  framing :=
    { toFun := fun p => E (handleToEuc4 p)
      continuous_toFun := by
        have hmaps : MapsTo handleToEuc4 (Set.univ : Set StandardHandle) (Metric.ball (0 : Euc4) R) := by
          intro p _
          rw [mem_ball_zero_iff]
          have hsq := handleToEuc4_norm_sq_le_two p
          nlinarith [norm_nonneg (handleToEuc4 p)]
        exact hE_sm.continuousOn.comp_continuous isEmbedding_handleToEuc4.continuous (fun p => hmaps (mem_univ p)) }
  agrees_boundary := hE_bdry
  disjoint_K := by
    refine hE_disjK.mono_left ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨handleToEuc4 p, ⟨p, mem_univ p, rfl⟩, rfl⟩
  locally_injective := fun p => by
    obtain ⟨e, he_max, hEp_src, hbij⟩ := hE_imm p
    have hp_ball : handleToEuc4 p ∈ Metric.ball (0 : Euc4) R := by
      rw [mem_ball_zero_iff]
      have hsq := handleToEuc4_norm_sq_le_two p
      nlinarith [norm_nonneg (handleToEuc4 p)]
    let Ω : Set Euc4 := Metric.ball (0 : Euc4) R ∩ E ⁻¹' e.source
    have hΩ_open : IsOpen Ω :=
      hE_sm.continuousOn.isOpen_inter_preimage Metric.isOpen_ball e.open_source
    have hp_Ω : handleToEuc4 p ∈ Ω := ⟨hp_ball, hEp_src⟩
    have he_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
      contMDiffOn_of_mem_maximalAtlas he_max
    have hcomp_cd : ContDiffOn ℝ ∞ (e ∘ E) Ω :=
      contMDiffOn_iff_contDiffOn.mp
        (he_cd.comp (hE_sm.mono Set.inter_subset_left) Set.inter_subset_right)
    have hcomp_at : ContDiffAt ℝ ∞ (e ∘ E) (handleToEuc4 p) :=
      hcomp_cd.contDiffAt (hΩ_open.mem_nhds hp_Ω)
    let L : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (e ∘ E) (handleToEuc4 p)).toLinearMap hbij).toContinuousLinearEquiv
    have hfd : HasFDerivAt (e ∘ E) (L : Euc4 →L[ℝ] Euc4) (handleToEuc4 p) := by
      have hLeq : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ E) (handleToEuc4 p) :=
        ContinuousLinearMap.ext fun _ => rfl
      rw [hLeq]
      exact (hcomp_at.differentiableAt (by simp)).hasFDerivAt
    let ph := hcomp_at.toOpenPartialHomeomorph (e ∘ E) hfd (by simp)
    let U_euc : Set Euc4 := ph.source ∩ Ω
    have hU_euc_open : IsOpen U_euc := ph.open_source.inter hΩ_open
    have hp_Ueuc : handleToEuc4 p ∈ U_euc :=
      ⟨hcomp_at.mem_toOpenPartialHomeomorph_source hfd (by simp), hp_Ω⟩
    refine ⟨handleToEuc4 ⁻¹' U_euc,
      (hU_euc_open.preimage isEmbedding_handleToEuc4.continuous).mem_nhds hp_Ueuc, ?_⟩
    intro q₁ hq₁ q₂ hq₂ hEq
    have hphEq : ph (handleToEuc4 q₁) = ph (handleToEuc4 q₂) := congrArg e hEq
    exact isEmbedding_handleToEuc4.injective (ph.injOn hq₁.1 hq₂.1 hphEq)
  extMap := E ∘ radialHandleSquash R
  contMDiff_extMap :=
    hE_sm.comp_contMDiff (contDiff_radialHandleSquash hR).contMDiff
      (fun z => radialHandleSquash_mem_ball hR_pos hR z)
  extMap_eq := fun p => by
    change E (radialHandleSquash R (handleToEuc4 p)) = E (handleToEuc4 p)
    rw [radialHandleSquash_handleToEuc4 hR p]

end GlobalCInfFramedDiscBuilder

/-! ## Part 3 — Concrete Non-Vacuity Witness on Nonlinear Transverse Paraboloids in `ℝ⁴` -/

section NonVacuity

/-- Two genuinely curved `C^∞` paraboloid sheets in `ℝ⁴` meeting transversely at `0`:
`g₁(u, v) = (u, v, u², v²)` and `g₂(u, v) = (u², v², u, v)`! -/
private def paraboloidA (x : Euc 2) : Euc4 :=
  WithLp.toLp 2 ![x 0, x 1, x 0 ^ 2, x 1 ^ 2]

private def paraboloidB (x : Euc 2) : Euc4 :=
  WithLp.toLp 2 ![x 0 ^ 2, x 1 ^ 2, x 0, x 1]

private lemma contDiff_paraboloidA : ContDiff ℝ ∞ paraboloidA := by
  have hpi : ContDiff ℝ ∞ (fun x : Euc 2 => fun i : Fin 4 => ![x 0, x 1, x 0 ^ 2, x 1 ^ 2] i) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).pow 2
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).pow 2
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

private lemma contDiff_paraboloidB : ContDiff ℝ ∞ paraboloidB := by
  have hpi : ContDiff ℝ ∞ (fun x : Euc 2 => fun i : Fin 4 => ![x 0 ^ 2, x 1 ^ 2, x 0, x 1] i) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).pow 2
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).pow 2
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

private lemma hasFDerivAt_paraboloidA_zero :
    HasFDerivAt paraboloidA (inlEuc (rfl : 2 + 2 = 4)) 0 := by
  have hpi : HasFDerivAt (fun x : Euc 2 => fun i : Fin 4 => ![x 0, x 1, x 0 ^ 2, x 1 ^ 2] i)
      (ContinuousLinearMap.pi fun i : Fin 4 =>
        match i with
        | ⟨0, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
        | ⟨1, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
        | ⟨2, _⟩ => 0
        | ⟨3, _⟩ => 0) 0 := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    · have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := (0 : Euc 2))
      have hm : HasFDerivAt (fun x : Euc 2 => x 0 ^ 2)
          ((0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
            (0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 :=
        (h0.mul h0).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => sq (y 0))
      simpa using hm
    · have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := (0 : Euc 2))
      have hm : HasFDerivAt (fun x : Euc 2 => x 1 ^ 2)
          ((0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) +
            (0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 :=
        (h1.mul h1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => sq (y 1))
      simpa using hm
  have hcomp := (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp 0 hpi
  refine hcomp.congr_fderiv ?_
  ext u i; fin_cases i <;> rfl

private lemma hasFDerivAt_paraboloidB_zero :
    HasFDerivAt paraboloidB (inrEuc (rfl : 2 + 2 = 4)) 0 := by
  have hpi : HasFDerivAt (fun x : Euc 2 => fun i : Fin 4 => ![x 0 ^ 2, x 1 ^ 2, x 0, x 1] i)
      (ContinuousLinearMap.pi fun i : Fin 4 =>
        match i with
        | ⟨0, _⟩ => 0
        | ⟨1, _⟩ => 0
        | ⟨2, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
        | ⟨3, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := (0 : Euc 2))
      have hm : HasFDerivAt (fun x : Euc 2 => x 0 ^ 2)
          ((0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
            (0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 :=
        (h0.mul h0).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => sq (y 0))
      simpa using hm
    · have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := (0 : Euc 2))
      have hm : HasFDerivAt (fun x : Euc 2 => x 1 ^ 2)
          ((0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) +
            (0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 :=
        (h1.mul h1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => sq (y 1))
      simpa using hm
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hcomp := (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp 0 hpi
  refine hcomp.congr_fderiv ?_
  ext u i; fin_cases i <;> rfl

/-- Concrete non-vacuity witness: straightens the two genuinely curved `C^∞` paraboloid sheets
`paraboloidA` and `paraboloidB` meeting transversely at `0 ∈ ℝ⁴` via a nonlinear `C^∞` maximal-atlas
chart avoiding `K = ∅`! -/
theorem nonvacuity_curved_paraboloids_transverse_chart :
    let δ : ControlRadius := ⟨fun _ => 1, continuous_const, fun _ => zero_lt_one⟩
    Nonempty (MaxSmoothTransverseChart euc4Control δ (∅ : Set Euc4)
      (Set.range paraboloidA) (Set.range paraboloidB) (0 : Euc4)) := by
  intro δ
  have hA0 : paraboloidA 0 = 0 := by ext i; fin_cases i <;> simp [paraboloidA]
  have hB0 : paraboloidB 0 = 0 := by ext i; fin_cases i <;> simp [paraboloidB]
  have htrans : IsTransverseAt ((OpenPartialHomeomorph.refl Euc4) ∘ paraboloidA)
      ((OpenPartialHomeomorph.refl Euc4) ∘ paraboloidB) 0 0 := by
    intro _
    change LinearMap.range (fderiv ℝ paraboloidA 0).toLinearMap ⊔
        LinearMap.range (fderiv ℝ paraboloidB 0).toLinearMap = ⊤
    rw [hasFDerivAt_paraboloidA_zero.fderiv, hasFDerivAt_paraboloidB_zero.fderiv]
    rw [eq_top_iff]
    intro z _
    have hsplit : z = inlEuc (rfl : 2 + 2 = 4) (projLeft (rfl : 2 + 2 = 4) z) +
        inrEuc (rfl : 2 + 2 = 4) (projRight (rfl : 2 + 2 = 4) z) := by
      ext i
      fin_cases i
      · change z 0 = z 0 + 0; ring
      · change z 1 = z 1 + 0; ring
      · change z 2 = 0 + z 2; ring
      · change z 3 = 0 + z 3; ring
    rw [hsplit]
    exact Submodule.add_mem_sup ⟨projLeft (rfl : 2 + 2 = 4) z, rfl⟩
      ⟨projRight (rfl : 2 + 2 = 4) z, rfl⟩
  have h := exists_maxSmoothTransverseChart_of_manifold_transverse
    continuous_euc4Control δ isClosed_empty isOpen_univ isOpen_univ
    contDiff_paraboloidA.contMDiff.contMDiffOn
    contDiff_paraboloidB.contMDiff.contMDiffOn
    (mem_univ (0 : Euc 2)) (mem_univ (0 : Euc 2)) (hA0.trans hB0.symm)
    (Set.notMem_empty _)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (0 : Euc4))
    (mem_univ _) htrans
  simpa [hA0, Set.image_univ] using h

end NonVacuity

end Poincare4DModern.Core
