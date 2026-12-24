import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_04C1_Step0PatchAndDual4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_03B_CoreAvoidExtTMinus4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_04B_ModeIITowerLifts4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Prop. 18.1 Step 0 Part 4C2a: Small Helpers & Stage-1/GA/SB Triple
(`OAI_SwarmP1BDirect_Step3A_RouteB_04C2a_Step0Triple4D`)

Modular, fast-compiling Step 0 layer exporting small (`≤ 15`-field) structures and
`routeB_step0_mk_triple` constructing `(S₁, S₁', G_A, S_B)` with exact `extCollar` matching,
tube separations, and `K_proj` avoidance of `K_colL`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Small Collar, Germ, `outletChart`, Swap, and `K_proj` Helpers -/

section SmallHelpers

lemma rb04c2_extPolarCollarMap_re_eq (η δ ρ Λ sgn : ℝ) (z : Euc4) :
    (p1bStep3A_extPolarCollarMap η δ ρ Λ sgn z).2.re =
      (ρ / 8) * (euc4ToEuc2Prod z).2 0 := by
  unfold p1bStep3A_extPolarCollarMap
  by_cases hle : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ / 2
  · rw [ite_eq_left hle]; exact fplus_polarCollarMap_re_eq η ρ sgn z
  · rw [ite_eq_right hle]

lemma rb04c2_mem_thickening_attachingCircle {δ : ℝ} {q : complexTwoSpace}
    (h1_pos : 0 < ‖q.1‖) (h1_le : ‖q.1‖ ≤ 1) (h1_dist : 1 - ‖q.1‖ < δ) (h2_dist : ‖q.2‖ < δ) :
    q ∈ thickening δ attachingCircle := by
  let z1 : ℂ := ((1 / ‖q.1‖ : ℝ) : ℂ) * q.1
  have hz1_n : ‖z1‖ = 1 := by
    dsimp only [z1]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div_mul_cancel h1_pos.ne']
  refine Metric.mem_thickening_iff.mpr ⟨(z1, 0), attachingCircle_iff.mpr ⟨hz1_n, rfl⟩, ?_⟩
  rw [Prod.dist_eq, dist_eq_norm, dist_zero_right]
  have hsub : q.1 - z1 = (((‖q.1‖ - 1) / ‖q.1‖ : ℝ) : ℂ) * q.1 := by
    dsimp only [z1]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr h1_pos.ne']
  have hnz : ‖q.1 - z1‖ < δ := by
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos h1_pos,
      div_mul_cancel₀ _ h1_pos.ne', abs_of_nonpos (by linarith only [h1_le])]
    linarith only [h1_dist]
  exact max_lt hnz h2_dist

lemma rb04c2_sameBoundaryGerm_ball {f g : ambientSelfMap}
    (hGerm : SameBoundaryGerm f g) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ z w : ℂ, 1 - δ < ‖z‖ → ‖z‖ ≤ 1 → ‖w‖ < δ → f (z, w) = g (z, w) := by
  obtain ⟨V, hV_nhd, hV_eq⟩ := Filter.eventually_iff_exists_mem.mp hGerm
  obtain ⟨U, hUo, hA_U, hU_V⟩ := _root_.mem_nhdsSet_iff_exists.mp hV_nhd
  obtain ⟨δ, hδ0, hδ_th⟩ := isCompact_attachingCircle.exists_thickening_subset_open hUo hA_U
  refine ⟨min (δ / 2) (1 / 2), lt_min (by positivity) (by norm_num), min_le_right _ _,
    fun z w hlo hhi hw => hV_eq _ (hU_V (hδ_th (rb04c2_mem_thickening_attachingCircle
      (by linarith only [hlo, min_le_right (δ / 2) (1 / 2)]) hhi
      (by linarith only [hlo, min_le_left (δ / 2) (1 / 2), hδ0])
      (by linarith only [hw, min_le_left (δ / 2) (1 / 2), hδ0]))))⟩

lemma rb04c2_mem_remainingPlane_closedDisk2_of_outer
    (C : HandleSites) {η : ℝ}
    (hη_sites : ∀ p ∈ C.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    {z : ℂ} (hlo : 1 - η < ‖z‖) (hhi : ‖z‖ ≤ 1) :
    z ∈ closedUnitDisk ∩ C.remainingPlane (closedDisk 2) ∧
    z ∈ C.puncturedDisk ∧
    z ∈ C.remainingPlane (closedDisk (3 / 4)) := by
  have hz_cd : z ∈ closedUnitDisk := mem_closedBall_zero_iff.mpr hhi
  have hrem2 : z ∈ C.remainingPlane (closedDisk 2) := by
    rw [C.remainingPlane_iff]
    intro p hp hmem
    rw [← ScaledDisk.mem_image_iff] at hmem
    rcases hmem with ⟨w, hw, rfl⟩
    rw [closedDisk_mem] at hw
    have hpar : ‖p.parametrize w‖ ≤ ‖p.center‖ + 2 * p.radius := by
      change ‖p.center + (p.radius : ℂ) * w‖ ≤ _
      calc ‖p.center + (p.radius : ℂ) * w‖
          ≤ ‖p.center‖ + ‖(p.radius : ℂ) * w‖ := norm_add_le _ _
        _ = ‖p.center‖ + p.radius * ‖w‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg p.radius_pos.le]
        _ ≤ ‖p.center‖ + 2 * p.radius := by nlinarith only [hw, p.radius_pos]
    linarith only [hpar, hlo, hη_sites p hp]
  have hrem34 : z ∈ C.remainingPlane (closedDisk (3 / 4)) := by
    rw [C.remainingPlane_iff]; intro p hp hmem
    refine (C.remainingPlane_iff.mp hrem2 p hp) ?_
    rw [closedDisk_mem] at hmem ⊢; linarith only [hmem]
  have hpd : z ∈ C.puncturedDisk := by
    refine ⟨hz_cd, ?_⟩
    rw [HandleSites.puncturedPlane, C.remainingPlane_iff]
    intro p hp hmem
    refine (C.remainingPlane_iff.mp hrem2 p hp) ?_
    rw [closedDisk_mem]; linarith only [mem_ball_zero_iff.mp hmem]
  exact ⟨⟨hz_cd, hrem2⟩, hpd, hrem34⟩

lemma rb04c2_compact_disj_compact_open
    {X : Type*} [MetricSpace X] {A B : Set X}
    (hAc : IsCompact A) (hBc : IsCompact B) (hDisj : Disjoint A B) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V := by
  by_cases hAe : A = ∅
  · subst hAe; exact ⟨∅, univ, isOpen_empty, isOpen_univ, Subset.rfl, subset_univ _, empty_disjoint _⟩
  · obtain ⟨δ, hδ0, hδ_th⟩ :=
      hAc.exists_thickening_subset_open hBc.isClosed.isOpen_compl hDisj.subset_compl_right
    refine ⟨thickening (δ / 2) A, thickening (δ / 2) B, isOpen_thickening, isOpen_thickening,
      self_subset_thickening (by positivity) A, self_subset_thickening (by positivity) B, ?_⟩
    rw [Set.disjoint_left]; intro x hxA hxB
    obtain ⟨a, ha, hda⟩ := Metric.mem_thickening_iff.mp hxA
    obtain ⟨b, hb, hdb⟩ := Metric.mem_thickening_iff.mp hxB
    exact hδ_th (Metric.mem_thickening_iff.mpr
      ⟨a, ha, (dist_triangle b x a).trans_lt (by rw [dist_comm b x]; linarith only [hda, hdb])⟩) hb

lemma rb04c2_outletCoords_zero_norm (f : TorusFactor) {z : ℂ} (hz1 : ‖z‖ ≤ 1) :
    ‖(f.outletCoordinates (z, 0)).2‖ = 1 - ‖z‖ := by
  cases f <;> simp only [TorusFactor.outletCoordinates, TorusFactor.signedDistance, toComplex]
  · change ‖((1 - ‖z‖ : ℝ) : ℂ)‖ = 1 - ‖z‖
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith only [hz1])]
  · change ‖((-(1 - ‖z‖) : ℝ) : ℂ)‖ = 1 - ‖z‖
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith only [hz1])]

lemma rb04c2_outletChart_one_eq (C : HandleSites) (p : ScaledDisk) (f : TorusFactor)
    (q : complexTwoSpace) :
    C.outletChart p f 1 q = (C.torusInclusion p (f.outletCoordinates q).1, (f.outletCoordinates q).2) := by
  simp only [HandleSites.outletChart, Function.comp_apply, rotateNormal_one]; rfl

lemma rb04c2_normalSign_one (w : ℂ) : p1bStep3_normalSign 1 w = w := by
  apply Complex.ext <;> simp [p1bStep3_normalSign]

lemma rb04c2_collarLinMap_norm {Λ : ℝ} (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2)
    {z : Euc4} (hlo : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖) (hhi : ‖(euc4ToEuc2Prod z).1‖ ≤ 1) :
    0 < ‖(euc4ToEuc2Prod (collarLinMap Λ z)).1‖ ∧
    ‖(euc4ToEuc2Prod (collarLinMap Λ z)).1‖ < 2 := by
  have hr_pos : 0 < 1 - Λ * (1 - ‖(euc4ToEuc2Prod z).1‖) := by nlinarith only [hΛ0, hΛ2, hlo, hhi]
  have hr_lt2 : 1 - Λ * (1 - ‖(euc4ToEuc2Prod z).1‖) < 2 := by nlinarith only [hΛ0, hΛ2, hlo, hhi]
  have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith only [hlo]
  have hnorm : ‖(euc4ToEuc2Prod (collarLinMap Λ z)).1‖ = 1 - Λ * (1 - ‖(euc4ToEuc2Prod z).1‖) := by
    unfold collarLinMap; simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hr_pos.le (inv_nonneg.mpr hu_pos.le)),
      mul_assoc, inv_mul_cancel₀ hu_pos.ne', mul_one]
  rw [hnorm]; exact ⟨hr_pos, hr_lt2⟩

lemma rb04c2_swapAB_genus
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b₁ : FramedDiskBoundary M K}
    (S₁ : SmoothModelSurfaceStage4D b₁) (f : TorusFactor) :
    let S₁' : SmoothModelSurfaceStage4D (match f with | .second => b₁ | .first => b₁.p1bStep3A_negV) :=
      match f with | .second => S₁ | .first => S₁.p1bStep3A_swapAB
    S₁.toThickened.genus = S₁'.toThickened.genus := by
  cases f <;> rfl

lemma rb04c2_swapAB_props
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b₁ : FramedDiskBoundary M K}
    (S₁ : SmoothModelSurfaceStage4D b₁) (j : Fin S₁.toThickened.genus) (f : TorusFactor) :
    let S₁' : SmoothModelSurfaceStage4D (match f with | .second => b₁ | .first => b₁.p1bStep3A_negV) :=
      match f with | .second => S₁ | .first => S₁.p1bStep3A_swapAB
    let j' : Fin S₁'.toThickened.genus := j.cast (rb04c2_swapAB_genus S₁ f)
    S₁'.toThickened.thickening = S₁.toThickened.thickening ∧
    S₁'.torusMap j' '' modelPuncturedTorus4D = S₁.torusMap j '' modelPuncturedTorus4D ∧
    (∀ p, (S₁'.toThickened.basisA j').map p =
      match f with | .first => (S₁.toThickened.basisB j).map p | .second => (S₁.toThickened.basisA j).map p) ∧
    (∀ p, (S₁'.toThickened.basisB j').map p =
      match f with | .first => (S₁.toThickened.basisA j).map p | .second => (S₁.toThickened.basisB j).map p) ∧
    (∀ (side : Bool) {z : Euc4}, 0 < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < 2 →
      S₁'.torusMap j' (extBasisModel4D side z) =
        S₁.torusMap j (extBasisModel4D (if f = .first then !side else side) z)) ∧
    (f = .second → ∀ z : Euc4, S₁'.torusMap j' z = S₁.torusMap j z) ∧
    (f = .first → ∀ z : Euc4, S₁'.torusMap j' z = S₁.p1bStep3A_swapAB.torusMap j z) := by
  cases f
  · refine ⟨rfl, ?_, fun _ => rfl, fun _ => rfl, fun side z h0 h2 =>
      S₁.p1bStep3A_swapAB_torusMap_extBasis j side h0 h2, (fun h => nomatch h), fun _ _ => rfl⟩
    change (S₁.torusMap j ∘ p1bStep3A_torusSwapInv) '' modelPuncturedTorus4D = _
    rw [image_comp, p1bStep3A_torusSwapInv_image_modelPuncturedTorus4D]
  · exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun h => nomatch h⟩

lemma rb04c2_swapAB_exists
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b₁ : FramedDiskBoundary M K}
    (S₁ : SmoothModelSurfaceStage4D b₁) (j : Fin S₁.toThickened.genus) (f : TorusFactor) :
    ∃ (b₁' : FramedDiskBoundary M K) (S₁' : SmoothModelSurfaceStage4D b₁')
      (j' : Fin S₁'.toThickened.genus),
      S₁'.toThickened.thickening = S₁.toThickened.thickening ∧
      S₁'.torusMap j' '' modelPuncturedTorus4D = S₁.torusMap j '' modelPuncturedTorus4D ∧
      (∀ p, (S₁'.toThickened.basisA j').map p =
        match f with | .first => (S₁.toThickened.basisB j).map p | .second => (S₁.toThickened.basisA j).map p) ∧
      (∀ p, (S₁'.toThickened.basisB j').map p =
        match f with | .first => (S₁.toThickened.basisA j).map p | .second => (S₁.toThickened.basisB j).map p) ∧
      (∀ (side : Bool) {z : Euc4}, 0 < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < 2 →
        S₁'.torusMap j' (extBasisModel4D side z) =
          S₁.torusMap j (extBasisModel4D (if f = .first then !side else side) z)) ∧
      (f = .second → ∀ z : Euc4, S₁'.torusMap j' z = S₁.torusMap j z) ∧
      (f = .first → ∀ z : Euc4, S₁'.torusMap j' z = S₁.p1bStep3A_swapAB.torusMap j z) :=
  ⟨_, _, _, rb04c2_swapAB_props S₁ j f⟩

lemma rb04c2_Kproj_disj_circle_clean
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (r_par : FramedSurface) {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hr_W : r_par.image ⊆ W) (p_j : r_par.sites.sites) (f_tgt : TorusFactor)
    {Z : Set M} (hZ_cl : IsClosed Z)
    (hZ_disj_CA : Disjoint Z (Φ '' (r_par.chart ''
      ((r_par.sites.torusInclusion p_j.1 '' (range (p1bStep3_swapFactor f_tgt).coordinateCircle)) ×ˢ
        ({(0 : ℂ)} : Set ℂ))))) :
    ∃ (α_max ρ_max : ℝ), 0 < α_max ∧ α_max ≤ 1 / 16 ∧ 0 < ρ_max ∧ ρ_max ≤ 1 / (16 * Real.pi) ∧
      ∀ {b₁ b_sw : FramedDiskBoundary M K} (S₁ : SmoothModelSurfaceStage4D b₁)
        (j : Fin S₁.toThickened.genus) (S_sw : SmoothModelSurfaceStage4D b_sw)
        (j_sw : Fin S_sw.toThickened.genus),
        (f_tgt = .second → ∀ z, S_sw.torusMap j_sw z = S₁.torusMap j z) →
        (f_tgt = .first → ∀ z, S_sw.torusMap j_sw z = S₁.p1bStep3A_swapAB.torusMap j z) →
        ∀ {ρ_tor : ℝ}, 0 < ρ_tor → ρ_tor ≤ ρ_max →
        (∀ z : Euc4, S₁.torusMap j z =
          Φ (r_par.chart (Prod.map (r_par.sites.torusInclusion p_j.1) id
            (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor 1 z)))) →
        ∀ {α ρ : ℝ}, 0 < α → α ≤ α_max → 0 < ρ → ρ ≤ Real.sin α / 8 →
        Disjoint Z (S_sw.torusMap j_sw '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α ρ) ''
          {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
            ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) := by
  obtain ⟨α_max, ρ_max, hα0, hα16, hρ0, hρpi, hK⟩ :=
    fplus_Kproj_disj_of_openNbhd_circle (K := K) r_par hWo hΦ_cd hr_W p_j f_tgt hZ_cl hZ_disj_CA
  refine ⟨α_max, ρ_max, hα0, hα16, hρ0, hρpi,
    fun {b₁ b_sw} S₁ j S_sw j_sw hSec hFst {ρ_tor} hρt0 hρt hTor {α ρ} hαp hαl hρp hρl => ?_⟩
  have hraw := hK S₁ j hρt0 hρt hTor hαp hαl hρp hρl
  cases f_tgt
  · dsimp only at hraw; refine hraw.mono_right ?_
    rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, (hFst rfl x).symm⟩
  · dsimp only at hraw; refine hraw.mono_right ?_
    rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, (hSec rfl x).symm⟩

set_option maxHeartbeats 600000 in
/-- Fixed-`K_in` `K_proj` disjointness from `Φ '' (r_par.image ∪ T_dual.support)`. -/
lemma rb04c2_Kproj_disj_rpar_and_tdual
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b₂ b_sw : FramedDiskBoundary M K}
    (r_par : FramedSurface) (r_dual : TowerStage .uncapped) (h_dual : r_dual.Outlet → Tower)
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hΦ_inj : InjOn Φ W) (hrpar_W : r_par.image ⊆ W)
    {e_r : OpenPartialHomeomorph (r_par.sites.ambientSurface × ℂ) complexTwoSpace}
    {U_surf : Set r_par.sites.ambientSurface} {ρ_tube : ℝ}
    (he_eq : ⇑e_r = r_par.chart) (hsurf_sub : r_par.sites.surface ⊆ U_surf)
    (htube_sub : U_surf ×ˢ ball (0 : ℂ) ρ_tube ⊆ e_r.source ∩ r_par.chart ⁻¹' W)
    (p_j : r_par.sites.sites) (f_tgt : TorusFactor)
    {η_d δ_sp : ℝ}
    (hηd_sites : ∀ p ∈ r_dual.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η_d)
    (hδsp_le_η : δ_sp ≤ η_d) (hδsp_lt_tube : δ_sp < ρ_tube)
    (hGerm_eq : ∀ z : ℂ, 1 - δ_sp < ‖z‖ → ‖z‖ ≤ 1 →
      r_dual.surface.attachingBoundary.chart (z, 0) =
        r_par.chart (r_par.sites.outletChart p_j.1 (p1bStep3_swapFactor f_tgt) 1 (z, 0)))
    {K_in : Set complexTwoSpace}
    (hSplit : ∀ x ∈ (Tower.attach r_dual h_dual).support,
      x ∈ K_in ∨ ∃ z : ℂ, 1 - δ_sp < ‖z‖ ∧ ‖z‖ ≤ 1 ∧
        x = r_dual.surface.attachingBoundary.chart (z, 0))
    (S₂ : SmoothModelSurfaceStage4D b₂) (j : Fin S₂.toThickened.genus)
    (S_sw : SmoothModelSurfaceStage4D b_sw) (j_sw : Fin S_sw.toThickened.genus)
    (hSw_sec : f_tgt = .second → ∀ z, S_sw.torusMap j_sw z = S₂.torusMap j z)
    (hSw_fst : f_tgt = .first → ∀ z, S_sw.torusMap j_sw z = S₂.p1bStep3A_swapAB.torusMap j z)
    {ρ_tor : ℝ} (hρtor0 : 0 < ρ_tor) (hρtor_le : ρ_tor ≤ 1 / (16 * Real.pi))
    (hρtor_tube : ρ_tor < ρ_tube)
    (hS2_tor : ∀ z : Euc4, S₂.torusMap j z =
      Φ (r_par.chart (Prod.map (r_par.sites.torusInclusion p_j.1) id
        (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor 1 z))))
    (hKin_disj : Disjoint (Φ '' K_in) S₂.toThickened.thickening)
    {α ρ : ℝ} (hα0 : 0 < α) (hα16 : α ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ Real.sin α / 8) :
    Disjoint (Φ '' (r_par.image ∪ (Tower.attach r_dual h_dual).support))
      (S_sw.torusMap j_sw '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α ρ) ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) := by
  have hRdual_split : ∀ y ∈ Φ '' r_dual.surface.image,
      y ∉ S₂.toThickened.thickening ∨
      ∃ z_d : ℂ, 1 - ρ_tube < ‖z_d‖ ∧ ‖z_d‖ ≤ 1 ∧
        y = Φ (r_par.chart (r_par.sites.outletChart p_j.1 (p1bStep3_swapFactor f_tgt) 1 (z_d, 0))) := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hSplit x (Tower.stage h_dual (Or.inl hx)) with hxK | ⟨z_d, hlo, hhi, rfl⟩
    · exact Or.inl (Set.disjoint_left.mp hKin_disj ⟨x, hxK, rfl⟩)
    · exact Or.inr ⟨z_d, by linarith only [hlo, hδsp_lt_tube], hhi, congrArg Φ (hGerm_eq z_d hlo hhi)⟩
  have hDisj_rd : Disjoint (Φ '' r_dual.surface.image)
      (S_sw.torusMap j_sw '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α ρ) ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) := by
    have hraw := p1bStep3A_Kproj_disj_r3Dual r_par r_dual.surface hΦ_inj he_eq hsurf_sub htube_sub
      p_j f_tgt S₂ j hρtor0 hρtor_le hρtor_tube hS2_tor hRdual_split hα0 hα16 hρ0 hρ
    cases f_tgt
    · dsimp only at hraw; refine hraw.mono_right ?_
      rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, (hSw_fst rfl x).symm⟩
    · dsimp only at hraw; refine hraw.mono_right ?_
      rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, (hSw_sec rfl x).symm⟩
  have hlam0 : 0 < 2 * Real.pi * ρ_tor := by positivity
  have hlam1 : 2 * Real.pi * ρ_tor ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hρtor_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    have h2 : 2 * Real.pi * (1 / (16 * Real.pi)) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
    linarith only [h1, h2]
  have hnorm_w : ∀ (a b c : Euc2), ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ = 1 →
      ‖(p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor 1 (torusThickMap a b c)).2‖ = ρ_tor := by
    intro a b c ha hb hc
    have hc0 : |c 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le c 0).trans_lt (by linarith only [hc])
    have hc1 : |c 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le c 1).trans_lt (by linarith only [hc])
    rw [p1bStep3_sub1E_oaiTorusPinchedSigned_wide ha hb hc0 hc1]
    dsimp only; rw [rb04c2_normalSign_one, norm_smul, Real.norm_of_nonneg hρtor0.le,
      LinearIsometryEquiv.norm_map, hc, mul_one]
  have hKproj_mem : ∀ z : Euc4, 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      S_sw.torusMap j_sw (extRadUnitProj (modelLinkingAnnulus4D α ρ z)) ∈ S₂.toThickened.thickening ∧
      ∃ t_w : twoTorus, t_w ∈ puncturedTorus ∧ ∃ w_c : ℂ, ‖w_c‖ = ρ_tor ∧
        S_sw.torusMap j_sw (extRadUnitProj (modelLinkingAnnulus4D α ρ z)) =
          Φ (r_par.chart (r_par.sites.torusInclusion p_j.1 t_w, w_c)) := by
    intro z hz1 hz2 hzv
    let u := (euc4ToEuc2Prod z).1; let v := (euc4ToEuc2Prod z).2
    let θ : Euc2 := ‖u‖⁻¹ • u
    let s : ℝ := 2 * (‖u‖ - 1)
    let φ_ang : ℝ := (1 / 8 : ℝ) * s * (Real.sin α + ρ * v 1)
    let ψ_ang : ℝ := Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ * v 0
    have hu_pos : 0 < ‖u‖ := by linarith only [hz1]
    have hθ1 : ‖θ‖ = 1 := by
      dsimp only [θ]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
    have hφ1 : ‖rotAngle2D φ_ang torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
    have hψ1 : ‖rotAngle2D ψ_ang torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
    have hw_eq : extRadUnitProj (modelLinkingAnnulus4D α ρ z) =
        torusThickMap θ (rotAngle2D φ_ang torusAntiE0) (rotAngle2D ψ_ang torusBaseE0) :=
      p1bStep3A_extRadUnitProj_modelLinkingAnnulus4D hα0 hα16 hρ0 hρ hz1 hz2 hzv
    have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hzv
    have hφ_small : |φ_ang| < 1 := by
      have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by dsimp [s]; linarith only [hz1], by dsimp [s]; linarith only [hz2]⟩
      have hsum : |Real.sin α + ρ * v 1| ≤ 2 := by
        calc |Real.sin α + ρ * v 1| ≤ |Real.sin α| + |ρ * v 1| := abs_add_le _ _
          _ = |Real.sin α| + ρ * |v 1| := by rw [abs_mul, abs_of_pos hρ0]
          _ ≤ 2 := by
            have h1 := Real.abs_sin_le_one α
            have h2 := (Real.sin_le hα0.le).trans hα16
            nlinarith only [h1, h2, hρ0, hρ, hv1, abs_nonneg (v 1)]
      dsimp only [φ_ang]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      nlinarith only [hs_abs, hsum, abs_nonneg s, abs_nonneg (Real.sin α + ρ * v 1)]
    have hφ_pt : (⟨θ, mem_sphere_zero_iff_norm.mpr hθ1⟩,
        ⟨rotAngle2D φ_ang torusAntiE0, mem_sphere_zero_iff_norm.mpr hφ1⟩) ∈ torusPunctured2D := by
      change (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖rotAngle2D φ_ang torusAntiE0 - torusBaseE0‖ ^ 2
      have hcos : 1 / 2 ≤ Real.cos φ_ang := by
        have h1 := Real.one_sub_sq_div_two_le_cos (x := φ_ang)
        have hsq : φ_ang ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [abs_nonneg φ_ang, hφ_small]
        linarith only [h1, hsq]
      have hx : (rotAngle2D φ_ang torusAntiE0) 0 ≤ -(1 / 2) := by
        rw [rotAngle2D_torusAntiE0]; simp only [Matrix.cons_val_zero]; linarith only [hcos]
      have hd : (1 : ℝ) ≤ ‖rotAngle2D φ_ang torusAntiE0 - torusBaseE0‖ ^ 2 := by
        rw [euc2_norm_sq_expand]
        simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
        nlinarith only [hx, sq_nonneg ((rotAngle2D φ_ang torusAntiE0) 1)]
      nlinarith only [hd, sq_nonneg ‖θ - torusBaseE0‖]
    have hw_mpt : torusThickMap θ (rotAngle2D φ_ang torusAntiE0) (rotAngle2D ψ_ang torusBaseE0) ∈
        modelPuncturedTorus4D :=
      ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθ1⟩, ⟨rotAngle2D φ_ang torusAntiE0, mem_sphere_zero_iff_norm.mpr hφ1⟩),
        ⟨rotAngle2D ψ_ang torusBaseE0, mem_closedBall_zero_iff.mpr hψ1.le⟩), ⟨hφ_pt, trivial⟩, rfl⟩
    cases f_tgt
    · rw [hSw_fst rfl]
      have hsw_mpt : p1bStep3A_torusSwapInv (extRadUnitProj (modelLinkingAnnulus4D α ρ z)) ∈ modelPuncturedTorus4D := by
        rw [← p1bStep3A_torusSwapInv_image_modelPuncturedTorus4D]; exact ⟨_, hw_eq ▸ hw_mpt, rfl⟩
      refine ⟨by rw [S₂.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, hsw_mpt, rfl⟩), ?_⟩
      change ∃ t_w, t_w ∈ puncturedTorus ∧ ∃ w_c, ‖w_c‖ = ρ_tor ∧
        S₂.torusMap j (p1bStep3A_torusSwapInv (extRadUnitProj (modelLinkingAnnulus4D α ρ z))) = _
      rw [hw_eq, p1bStep3A_torusSwapInv_torusThickMap hθ1 hφ1 (by linarith only [hψ1] : ‖rotAngle2D ψ_ang torusBaseE0‖ < 4), hS2_tor]
      have hpt_w : (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor 1
          (torusThickMap (rotAngle2D φ_ang torusAntiE0) θ (-(rotAngle2D ψ_ang torusBaseE0)))).1 ∈ puncturedTorus := by
        rcases hsw_mpt with ⟨⟨q, v'⟩, ⟨hq_m, -⟩, hEq_sw⟩
        rw [hw_eq, p1bStep3A_torusSwapInv_torusThickMap hθ1 hφ1 (by linarith only [hψ1] : ‖rotAngle2D ψ_ang torusBaseE0‖ < 4)] at hEq_sw
        rw [← hEq_sw]; exact p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam0 hlam1 hq_m v'
      exact ⟨_, hpt_w, _, hnorm_w _ _ _ hφ1 hθ1 (by rwa [norm_neg]), rfl⟩
    · rw [hSw_sec rfl]
      refine ⟨by rw [S₂.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, hw_eq ▸ hw_mpt, rfl⟩), ?_⟩
      rw [hw_eq, hS2_tor]
      have hpt_w : (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor 1
          (torusThickMap θ (rotAngle2D φ_ang torusAntiE0) (rotAngle2D ψ_ang torusBaseE0))).1 ∈ puncturedTorus :=
        p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam0 hlam1 hφ_pt
          ⟨rotAngle2D ψ_ang torusBaseE0, mem_closedBall_zero_iff.mpr hψ1.le⟩
      exact ⟨_, hpt_w, _, hnorm_w _ _ _ hθ1 hφ1 hψ1, rfl⟩
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨_, ⟨z, ⟨hz1, hz2, hzv⟩, rfl⟩, hEq⟩
  obtain ⟨hInS, t_w, htw_pt, w_c, hwc_norm, hkp_eq⟩ := hKproj_mem z hz1 hz2 hzv
  rcases hx with hx_par | hx_dual
  · rcases hx_par with ⟨s, hs, rfl⟩
    have hsrc1 : (r_par.sites.torusInclusion p_j.1 t_w, w_c) ∈ e_r.source ∩ r_par.chart ⁻¹' W :=
      htube_sub ⟨hsurf_sub (r_par.sites.torus_mem_surface p_j.2 t_w htw_pt),
        mem_ball_zero_iff.mpr (hwc_norm ▸ hρtor_tube)⟩
    have hsrc2 : (s, (0 : ℂ)) ∈ e_r.source ∩ r_par.chart ⁻¹' W :=
      htube_sub ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by rw [norm_zero]; linarith only [hρtor0, hρtor_tube])⟩
    have hch_eq := hΦ_inj hsrc1.2 (hrpar_W ⟨s, hs, rfl⟩) (hkp_eq.symm.trans hEq)
    have : w_c = 0 := (Prod.mk.inj (e_r.injOn hsrc1.1 hsrc2.1 (by rw [he_eq]; exact hch_eq))).2
    rw [this, norm_zero] at hwc_norm; linarith only [hρtor0, hwc_norm]
  · rcases hSplit x hx_dual with hxK | ⟨z_d, hlo, hhi, rfl⟩
    · exact Set.disjoint_left.mp hKin_disj ⟨x, hxK, rfl⟩ (hEq ▸ hInS)
    · have hz_pd := (rb04c2_mem_remainingPlane_closedDisk2_of_outer r_dual.surface.sites hηd_sites
        (by linarith only [hlo, hδsp_le_η]) hhi).2.1
      exact Set.disjoint_left.mp hDisj_rd
        ⟨_, ⟨r_dual.surface.sites.planeInclusion z_d, r_dual.surface.sites.plane_mem_surface hz_pd, rfl⟩, rfl⟩
        ⟨_, ⟨z, ⟨hz1, hz2, hzv⟩, rfl⟩, hEq⟩

private lemma rb04c2_ga_rot_cast
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b₁ b₂ : FramedDiskBoundary M K_obs} (hb : b₁ = b₂)
    (G₁ : SmoothModelGrope4D b₁ 4) (G₂ : SmoothModelGrope4D b₂ 4) (hG : HEq G₁ G₂)
    {Z₁ Z₂ : Set M} (hZ : Z₁ = Z₂)
    {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32)
    {β ρ_s : ℝ} (hβ : |β| ≤ gropeShiftBound 4) (hρs0 : 0 < ρ_s)
    {h1 h2 : ρ_s ≤ 1 / 32}
    (h : Disjoint ((G₁.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρs0 h1).1.carrier Z₁ ∧
      ((G₁.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρs0 h1).1.carrier ⊆
        (G₁.shrinkOuterCollar hc0 hc).1.bodyCarrier ∪ G₁.capsCarrier) :
    Disjoint ((G₂.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρs0 h2).1.carrier Z₂ ∧
    ((G₂.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρs0 h2).1.carrier ⊆
      (G₂.shrinkOuterCollar hc0 hc).1.bodyCarrier ∪ G₂.capsCarrier := by
  cases hb; cases hG; cases hZ; cases Subsingleton.elim h1 h2; exact h

private lemma rb04c2_ga_shrink_cast
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b₁ b₂ : FramedDiskBoundary M K_obs} (hb : b₁ = b₂)
    (G₁ : SmoothModelGrope4D b₁ 4) (G₂ : SmoothModelGrope4D b₂ 4) (hG : HEq G₁ G₂)
    {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32)
    (h : (G₁.shrinkOuterCollar hc0 hc).1.bodyCarrier ⊆ G₁.bodyCarrier) :
    (G₂.shrinkOuterCollar hc0 hc).1.bodyCarrier ⊆ G₂.bodyCarrier := by
  cases hb; cases hG; exact h

private lemma rb04c2_ga_body_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b₁ b₂ : FramedDiskBoundary M K_obs} (hb : b₁ = b₂)
    (G₁ : SmoothModelGrope4D b₁ 4) (G₂ : SmoothModelGrope4D b₂ 4) (hG : HEq G₁ G₂) :
    G₁.bodyCarrier = G₂.bodyCarrier := by
  cases hb; cases hG; rfl

private lemma rb04c2_ga_caps_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b₁ b₂ : FramedDiskBoundary M K_obs} (hb : b₁ = b₂)
    (G₁ : SmoothModelGrope4D b₁ 4) (G₂ : SmoothModelGrope4D b₂ 4) (hG : HEq G₁ G₂) :
    G₁.capsCarrier = G₂.capsCarrier := by
  cases hb; cases hG; rfl

private lemma rb04c2_ga_openCaps_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b₁ b₂ : FramedDiskBoundary M K_obs} (hb : b₁ = b₂)
    (G₁ : SmoothModelGrope4D b₁ 4) (G₂ : SmoothModelGrope4D b₂ 4) (hG : HEq G₁ G₂) :
    G₁.openCapsCarrier = G₂.openCapsCarrier := by
  cases hb; cases hG; rfl

end SmallHelpers

/-! ## Section 2 — Tiny (`≤ 15`-field) Structures for Opaque Stage-1 / `G_A` / `S_B` Bundle -/

section TripleBundle

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

def rb04c2_Zfor (C1 : P1BDirectOneStoreyCappedTowerV2 D H5) (k : OG.κ) : Set M :=
  ⋃ l : {l : OG.κ // l ≠ k}, (C1.T6 l.1).baseCarrier

def rb04c2_Zcap {C1 : P1BDirectOneStoreyCappedTowerV2 D H5} (S0 : P1BStep3Stage0Data C1) : Set M :=
  ⋃ a : Σ l : OG.κ, (C1.T6 l).tower.Terminal, range (S0.cap7_gp a.1 a.2).disc.disc.core

def rb04c2_Kh2 {C1 : P1BDirectOneStoreyCappedTowerV2 D H5} (S0 : P1BStep3Stage0Data C1) (k : OG.κ) : Set M :=
  ⋃ (i₁' : (S0.dec k).r₁.Outlet) (i₂ : ((S0.dec k).r₂ i₁').Outlet),
    (C1.T6 k).Φ '' ((S0.dec k).h₂ i₁' i₂).support

def rb04c2_KcolL (C1 : P1BDirectOneStoreyCappedTowerV2 D H5) (k : OG.κ) : Set M :=
  (C1.T6 k).Φ '' (C1.T6 k).L ∪ range (C1.T6 k).collar.collarMap

def rb04c2_Aavoid {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (S0 : P1BStep3Stage0Data C1) (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) : Set M :=
  rb04c2_Zcap S0 ∪ rb04c2_Kh2 S0 k ∪ rb04c2_Zfor C1 k ∪ fplus_stage1_baseRest (C1.T6 k) (S0.dec k) i₁

def rb04c2_Zcore {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (S0 : P1BStep3Stage0Data C1) (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) : Set M :=
  rb04c2_KcolL C1 k ∪ (C1.T6 k).Φ '' ((S0.dec k).r₁.surface.image ∪
    ((S0.dec k).h₁ (fplus_dualStage1Outlet (S0.dec k) i₁)).support)

def rb04c2_Room0 (C1 : P1BDirectOneStoreyCappedTowerV2 D H5) (k : OG.κ) : Set M :=
  {x : M | P1BStep3MixedChain r ε 1 4 x ((C1.T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt)}

def rb04c2_Vext {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (S0 : P1BStep3Stage0Data C1) (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) : Set M :=
  rb04c2_Room0 C1 k \ (OG.obstacleWExt ∪ rb04c2_Zfor C1 k ∪ rb04c2_KcolL C1 k ∪
    fplus_stage1_baseRest (C1.T6 k) (S0.dec k) i₁ ∪
    (C1.T6 k).Φ '' ((S0.dec k).r₁.surface.image ∪ ((S0.dec k).r₂ i₁).surface.image))

set_option genInjectivity false in
structure RB04C2Sc where
  δ_gA : ℝ
  δ_gB : ℝ
  δ_pt : ℝ
  δ_colA : ℝ
  ρ_torA : ℝ
  α_col : ℝ
  η_c : ℝ
  δ_c : ℝ
  Λ_c : ℝ
  ρ_tor : ℝ
  δ_A : ℝ
  δ_B : ℝ
  sgn_A : ℝ
  sgn_B : ℝ

set_option genInjectivity false in
structure RB04C2Tubes {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (S0 : P1BStep3Stage0Data C1) (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) where
  e_r1 : OpenPartialHomeomorph ((S0.dec k).r₁.surface.sites.ambientSurface × ℂ) complexTwoSpace
  U_surf1 : Set (S0.dec k).r₁.surface.sites.ambientSurface
  ρ_tube1 : ℝ
  ρ_tube1' : ℝ
  e_r2 : OpenPartialHomeomorph (((S0.dec k).r₂ i₁).surface.sites.ambientSurface × ℂ) complexTwoSpace
  U_surf2 : Set ((S0.dec k).r₂ i₁).surface.sites.ambientSurface
  ρ_tube2 : ℝ
  U_c0 : (S0.dec k).r₁.Outlet → Set complexTwoSpace
  ρ_side : ℝ

set_option genInjectivity false in
structure RB04C2Sets {M : Type} {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (S0 : P1BStep3Stage0Data C1) (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) where
  K_hd_in : Set complexTwoSpace
  K_s2 : Set ((S0.dec k).r₂ i₁).surface.sites.ambientSurface
  V_s2 : Set complexTwoSpace
  V_r1 : Set complexTwoSpace
  E_caps : Set M
  E_open : Set M
  K_bd : Set complexTwoSpace
  K_ext : Set M
  TW_c : Euc4 → Euc4

set_option genInjectivity false in
structure RB04C2Stages {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] (K_obs : Set M) where
  b₁ : FramedDiskBoundary M K_obs
  S₁ : SmoothModelSurfaceStage4D b₁
  j : Fin S₁.toThickened.genus
  b₁' : FramedDiskBoundary M K_obs
  S₁' : SmoothModelSurfaceStage4D b₁'
  j' : Fin S₁'.toThickened.genus
  G_A : SmoothModelGrope4D (S₁'.toThickened.basisA j') 4
  S_B : SmoothModelSurfaceStage4D (S₁'.toThickened.basisB j')

/-- `Prop`-valued specification bundle (zero `noConfusion`/`injEq`/`congr` generation!). -/
structure RB04C2ScProp (sc : RB04C2Sc) (ρ_tube1 ρ_tube1' ρ_tube2 ρ_side : ℝ) : Prop where
  hδgA0 : 0 < sc.δ_gA
  hδgB0 : 0 < sc.δ_gB
  hδpt0 : 0 < sc.δ_pt
  hαcol0 : 0 < sc.α_col
  hαcol16 : sc.α_col ≤ 1 / 16
  hηc0 : 0 < sc.η_c
  hηc_q : sc.η_c < 1 / 4
  hηc_dgA : sc.η_c < sc.δ_gA
  hηc_dgB : sc.η_c < sc.δ_gB
  hηc_side : sc.η_c < ρ_side
  hηc_torA : sc.η_c < sc.ρ_torA
  hηc_t1 : sc.η_c < ρ_tube1
  hηc_t1' : sc.η_c < ρ_tube1'
  hηc_colA : sc.η_c < sc.δ_colA
  hδc0 : 0 < sc.δ_c
  hδc_η : sc.δ_c ≤ sc.η_c / 8
  hδc8 : sc.δ_c ≤ 1 / 8
  hΛc0 : 0 < sc.Λ_c
  hΛc2 : sc.Λ_c ≤ 1 / 2
  hρtor0 : 0 < sc.ρ_tor
  hρtor_pi : sc.ρ_tor ≤ 1 / (16 * Real.pi)
  hρtor_pt : sc.ρ_tor < sc.δ_pt
  hρtor_torA : sc.ρ_tor ≤ sc.ρ_torA
  hρtor_t1 : sc.ρ_tor < ρ_tube1
  hρtor_t2 : 4 * sc.ρ_tor < ρ_tube2
  hρtor_ηc : 8 * sc.ρ_tor < sc.η_c / 8
  hδA0 : 0 < sc.δ_A
  hδA_le : sc.δ_A ≤ sc.δ_c
  hδA8 : sc.δ_A ≤ 1 / 8
  hδB0 : 0 < sc.δ_B
  hδB_le : sc.δ_B ≤ sc.δ_c
  hδB8 : sc.δ_B ≤ 1 / 8
  hsgnA : |sc.sgn_A| = 1
  hsgnB : |sc.sgn_B| = 1

structure RB04C2GeomProp {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (S0 : P1BStep3Stage0Data C1) (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet)
    (sc : RB04C2Sc) (tb : RB04C2Tubes S0 k i₁) (cp : RB04C2Sets (M := M) S0 k i₁) : Prop where
  hZfor_cl : IsClosed (rb04c2_Zfor C1 k)
  hA_cl : IsClosed (rb04c2_Aavoid S0 k i₁)
  hZcore_cl : IsClosed (rb04c2_Zcore S0 k i₁)
  hRoom_o : IsOpen (rb04c2_Room0 C1 k)
  hW_obs : Disjoint ((C1.T6 k).Φ '' (C1.T6 k).W) OG.obstacleWExt
  hW_open : IsOpen ((C1.T6 k).Φ '' (C1.T6 k).W)
  hW_sub_Room : (C1.T6 k).Φ '' (C1.T6 k).W ⊆ rb04c2_Room0 C1 k
  hZfor_base : Disjoint (rb04c2_Zfor C1 k) (C1.T6 k).baseCarrier
  hZcap_r2 : Disjoint (rb04c2_Zcap S0) ((C1.T6 k).Φ '' ((S0.dec k).r₂ i₁).surface.image)
  hKh2_r2plane : Disjoint (rb04c2_Kh2 S0 k) ((C1.T6 k).Φ '' (((S0.dec k).r₂ i₁).surface.parametrization ''
    (((S0.dec k).r₂ i₁).surface.sites.planeInclusion ''
      (closedUnitDisk ∩ ((S0.dec k).r₂ i₁).surface.sites.remainingPlane (closedDisk 2)))))
  hKcolL_h1 : Disjoint (rb04c2_KcolL C1 k) ((C1.T6 k).Φ '' ((S0.dec k).h₁ i₁).support)
  hBase_split : (C1.T6 k).baseCarrier ⊆ fplus_stage1_baseRest (C1.T6 k) (S0.dec k) i₁ ∪
    rb04c2_KcolL C1 k ∪ (C1.T6 k).Φ '' ((S0.dec k).r₁.surface.image ∪
      ((S0.dec k).h₁ (fplus_dualStage1Outlet (S0.dec k) i₁)).support) ∪
    (C1.T6 k).Φ '' ((S0.dec k).r₂ i₁).surface.image
  he_eq1 : ⇑tb.e_r1 = (S0.dec k).r₁.surface.chart
  hsurf1_sub : (S0.dec k).r₁.surface.sites.surface ⊆ tb.U_surf1
  hρt1_pos : 0 < tb.ρ_tube1
  htube1_sub : tb.U_surf1 ×ˢ ball (0 : ℂ) tb.ρ_tube1 ⊆
    tb.e_r1.source ∩ (S0.dec k).r₁.surface.chart ⁻¹' (C1.T6 k).W
  he_eq2 : ⇑tb.e_r2 = ((S0.dec k).r₂ i₁).surface.chart
  hsurf2_sub : ((S0.dec k).r₂ i₁).surface.sites.surface ⊆ tb.U_surf2
  hρt2_pos : 0 < tb.ρ_tube2
  htube2_sub : tb.U_surf2 ×ˢ ball (0 : ℂ) tb.ρ_tube2 ⊆
    tb.e_r2.source ∩ ((S0.dec k).r₂ i₁).surface.chart ⁻¹' (C1.T6 k).W
  hUc0_W : ∀ o, tb.U_c0 o ⊆ (C1.T6 k).W
  hUc0_int : ∀ o, ((S0.dec k).h₁ o).interiorSupport ⊆ tb.U_c0 o
  hUc0_disj_r1 : ∀ o, Disjoint (tb.U_c0 o) (S0.dec k).r₁.support
  hUc0_pw : Pairwise (fun o₁ o₂ => Disjoint (tb.U_c0 o₁) (tb.U_c0 o₂))
  hUc0_side : ∀ o₁ o₂ : (S0.dec k).r₁.Outlet, o₁ ≠ o₂ → ∀ (t : twoTorus) (w : ℂ),
    t ∈ puncturedTorus → ‖w‖ ≤ tb.ρ_side →
    (o₂.1.2 = .first → 0 < w.re) → (o₂.1.2 = .second → w.re < 0) →
    (S0.dec k).r₁.surface.chart ((S0.dec k).r₁.surface.sites.torusInclusion o₂.1.1.1 t, w) ∉ tb.U_c0 o₁
  hηc_sites2 : ∀ p ∈ ((S0.dec k).r₂ i₁).surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - sc.η_c
  hηc_sites2d : ∀ p ∈ ((S0.dec k).r₂ (fplus_dualStage1Outlet (S0.dec k) i₁)).surface.sites.sites,
    ‖p.center‖ + 2 * p.radius < 1 - sc.η_c
  hδgA_eq : ∀ z w : ℂ, 1 - sc.δ_gA < ‖z‖ → ‖z‖ ≤ 1 → ‖w‖ < sc.δ_gA →
    ((S0.dec k).r₂ (fplus_dualStage1Outlet (S0.dec k) i₁)).surface.attachingBoundary.chart (z, w) =
      (S0.dec k).r₁.surface.chart ((S0.dec k).r₁.surface.sites.outletChart i₁.1.1.1
        (fplus_dualStage1Outlet (S0.dec k) i₁).1.2 1 (z, w))
  hδgB_eq : ∀ z w : ℂ, 1 - sc.δ_gB < ‖z‖ → ‖z‖ ≤ 1 → ‖w‖ < sc.δ_gB →
    ((S0.dec k).r₂ i₁).surface.attachingBoundary.chart (z, w) =
      (S0.dec k).r₁.surface.chart ((S0.dec k).r₁.surface.sites.outletChart i₁.1.1.1 i₁.1.2 1 (z, w))
  hδpt : ∀ (f : TorusFactor) (θ : unitCircle) (s : ℝ), |s| < sc.δ_pt →
    f.permute (θ, circleParam s) ∈ puncturedTorus
  hδcolA_sub : ∀ q ∈ thickening sc.δ_colA attachingCircle,
    ((S0.dec k).r₂ (fplus_dualStage1Outlet (S0.dec k) i₁)).surface.attachingBoundary.chart q ∈
      (C1.T6 k).W ∩ (C1.T6 k).Φ ⁻¹' (rb04c2_KcolL C1 k)ᶜ
  hρtorA_sub : (S0.dec k).r₁.surface.chart ''
    (((S0.dec k).r₁.surface.sites.torusInclusion i₁.1.1.1 '' puncturedTorus) ×ˢ closedBall (0 : ℂ) (2 * sc.ρ_torA)) ⊆
      (C1.T6 k).W ∩ (C1.T6 k).Φ ⁻¹' (rb04c2_Aavoid S0 k i₁)ᶜ
  hKhd_split : ∀ x ∈ (Tower.attach ((S0.dec k).r₂ (fplus_dualStage1Outlet (S0.dec k) i₁))
      ((S0.dec k).h₂ (fplus_dualStage1Outlet (S0.dec k) i₁))).support,
    x ∈ cp.K_hd_in ∨ ∃ z : ℂ, 1 - sc.η_c < ‖z‖ ∧ ‖z‖ ≤ 1 ∧
      x = ((S0.dec k).r₂ (fplus_dualStage1Outlet (S0.dec k) i₁)).surface.attachingBoundary.chart (z, 0)
  hKs2_eq : cp.K_s2 = ((S0.dec k).r₂ i₁).surface.sites.planeInclusion ''
      (((S0.dec k).r₂ i₁).surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - sc.η_c / 8)) ∪
    ⋃ p ∈ ((S0.dec k).r₂ i₁).surface.sites.sites, ((S0.dec k).r₂ i₁).surface.sites.torusInclusion p '' puncturedTorus
  hVs2_disj_Vr1 : Disjoint cp.V_s2 cp.V_r1
  hKs2_tube_sub : ((S0.dec k).r₂ i₁).surface.chart '' (cp.K_s2 ×ˢ closedBall (0 : ℂ) (2 * sc.ρ_tor)) ⊆
    cp.V_s2 ∩ tb.U_c0 i₁
  hKs2_0_sub : ∀ s ∈ cp.K_s2, ((S0.dec k).r₂ i₁).surface.chart (s, 0) ∈ cp.V_s2 ∩ tb.U_c0 i₁
  hEopen_sub : cp.E_open ⊆ cp.E_caps
  hEcaps_Vext : cp.E_caps ⊆ rb04c2_Vext S0 k i₁
  hKbd_cpt : IsCompact cp.K_bd
  hKbd_in : ∀ {x}, x ∈ cp.K_bd →
    x ∈ tb.U_c0 (fplus_dualStage1Outlet (S0.dec k) i₁) ∧ x ∈ (C1.T6 k).W ∧
      (C1.T6 k).Φ x ∉ rb04c2_KcolL C1 k ∪ rb04c2_Zfor C1 k ∪ fplus_stage1_baseRest (C1.T6 k) (S0.dec k) i₁
  hKext_cpt : IsCompact cp.K_ext
  hKext_sub : cp.K_ext ⊆ cp.E_open
  hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (cp.TW_c z)).1‖ = ‖(euc4ToEuc2Prod z).1‖
  hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (cp.TW_c z)).2 = (euc4ToEuc2Prod z).2

structure RB04C2StageProp {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (S0 : P1BStep3Stage0Data C1) (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet)
    (sc : RB04C2Sc) (tb : RB04C2Tubes S0 k i₁) (cp : RB04C2Sets (M := M) S0 k i₁)
    (st : RB04C2Stages OG.obstacleWExt) : Prop where
  hS1_W : st.S₁.toThickened.thickening ⊆ (C1.T6 k).Φ '' (C1.T6 k).W
  hS1_tor_j : ∀ z : Euc4, st.S₁.torusMap st.j z =
    (C1.T6 k).Φ ((S0.dec k).r₁.surface.chart (Prod.map ((S0.dec k).r₁.surface.sites.torusInclusion i₁.1.1.1) id
      (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * sc.ρ_tor) sc.ρ_tor 1 z)))
  hS1_torNorm : ∀ (t : twoTorus) (w : ℂ), t ∈ puncturedTorus →
    (C1.T6 k).Φ ((S0.dec k).r₁.surface.chart ((S0.dec k).r₁.surface.sites.torusInclusion i₁.1.1.1 t, w)) ∈
      st.S₁.toThickened.thickening → ‖w‖ < tb.ρ_tube1' → ‖w‖ ≤ sc.ρ_tor
  hS1'_th : st.S₁'.toThickened.thickening = st.S₁.toThickened.thickening
  hS1'_torImg : st.S₁'.torusMap st.j' '' modelPuncturedTorus4D = st.S₁.torusMap st.j '' modelPuncturedTorus4D
  hS1'_extB : ∀ (side : Bool) {z : Euc4}, 0 < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < 2 →
    st.S₁'.torusMap st.j' (extBasisModel4D side z) =
      st.S₁.torusMap st.j (extBasisModel4D (if i₁.1.2 = .first then !side else side) z)
  hS1'_torEq_sec : i₁.1.2 = .second → ∀ z : Euc4, st.S₁'.torusMap st.j' z = st.S₁.torusMap st.j z
  hS1'_torEq_fst : i₁.1.2 = .first → ∀ z : Euc4, st.S₁'.torusMap st.j' z = st.S₁.p1bStep3A_swapAB.torusMap st.j z
  hS1_disj_Kbd : Disjoint st.S₁.toThickened.thickening ((C1.T6 k).Φ '' cp.K_bd)
  hS1_disj_Ecaps : Disjoint st.S₁.toThickened.thickening cp.E_caps
  hS1_disj_Khd : Disjoint ((C1.T6 k).Φ '' cp.K_hd_in) st.S₁.toThickened.thickening
  hS1_sub_Vr1 : st.S₁.toThickened.thickening ⊆ (C1.T6 k).Φ '' (cp.V_r1 ∩ (C1.T6 k).W)
  hKproj_colL : ∀ {α ρ : ℝ}, 0 < α → α ≤ sc.α_col → 0 < ρ → ρ ≤ Real.sin α / 8 →
    Disjoint (rb04c2_KcolL C1 k) (st.S₁'.torusMap st.j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α ρ) ''
      {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
  hbA_eq : ∀ p : attachingRegion, (st.S₁'.toThickened.basisA st.j').map p =
    (C1.T6 k).Φ (((S0.dec k).r₂ (fplus_dualStage1Outlet (S0.dec k) i₁)).surface.attachingBoundary.chart
      (p1bStep3A_extPolarCollarMap sc.η_c sc.δ_c sc.ρ_tor sc.Λ_c sc.sgn_A (cp.TW_c (handleToEuc4 p.1))))
  hbB_eq : ∀ p : attachingRegion, (st.S₁'.toThickened.basisB st.j').map p =
    (C1.T6 k).Φ (((S0.dec k).r₂ i₁).surface.attachingBoundary.chart
      (p1bStep3A_extPolarCollarMap sc.η_c sc.δ_c sc.ρ_tor sc.Λ_c sc.sgn_B (cp.TW_c (handleToEuc4 p.1))))
  hGA_col : ∀ p : StandardHandle, 1 - sc.δ_A / 4 ≤ ‖(p.1 : Euc2)‖ →
    st.G_A.stage.baseMap (handleToEuc4 p) =
      st.S₁'.torusMap st.j' (extBasisModel4D false (collarLinMap sc.Λ_c (handleToEuc4 p)))
  hSB_col : ∀ p : StandardHandle, 1 - sc.δ_B / 4 ≤ ‖(p.1 : Euc2)‖ →
    st.S_B.baseMap (handleToEuc4 p) =
      st.S₁'.torusMap st.j' (extBasisModel4D true (collarLinMap sc.Λ_c (handleToEuc4 p)))
  hSB_base : ∀ p : StandardHandle, 1 - sc.δ_B / 4 ≤ ‖(p.1 : Euc2)‖ →
    st.S_B.baseMap (handleToEuc4 p) =
      (C1.T6 k).Φ (((S0.dec k).r₂ i₁).surface.attachingBoundary.chart
        (p1bStep3A_extPolarCollarMap sc.η_c sc.δ_c sc.ρ_tor sc.Λ_c sc.sgn_B (cp.TW_c (handleToEuc4 p))))
  hGA_W : st.G_A.bodyCarrier ⊆ (C1.T6 k).Φ '' (C1.T6 k).W
  hGA_twoZone : ∀ y ∈ st.G_A.bodyCarrier, y ∈ (C1.T6 k).Φ '' cp.K_bd ∨
    ∃ p : StandardHandle, 1 - sc.η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
      y = (C1.T6 k).Φ (((S0.dec k).r₂ (fplus_dualStage1Outlet (S0.dec k) i₁)).surface.attachingBoundary.chart
        (p1bStep3A_extPolarCollarMap sc.η_c sc.δ_c sc.ρ_tor sc.Λ_c sc.sgn_A (cp.TW_c (handleToEuc4 p))))
  hSB_twoZone : ∀ y ∈ st.S_B.toThickened.thickening,
    y ∈ (C1.T6 k).Φ '' (((S0.dec k).r₂ i₁).surface.chart '' (cp.K_s2 ×ˢ closedBall (0 : ℂ) (2 * sc.ρ_tor))) ∨
    ∃ p : StandardHandle, 1 - sc.η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
      y = (C1.T6 k).Φ (((S0.dec k).r₂ i₁).surface.attachingBoundary.chart
        (p1bStep3A_extPolarCollarMap sc.η_c sc.δ_c sc.ρ_tor sc.Λ_c sc.sgn_B (cp.TW_c (handleToEuc4 p))))
  hGA_caps : st.G_A.capsCarrier ⊆ (C1.T6 k).Φ '' cp.K_bd ∪ cp.E_caps
  hGA_openCaps : st.G_A.openCapsCarrier ⊆ (C1.T6 k).Φ '' cp.K_bd ∪ cp.K_ext
  hGA_shrink : ∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32),
    (st.G_A.shrinkOuterCollar hc0 hc).1.bodyCarrier ⊆ st.G_A.bodyCarrier
  hGA_rot : ∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32) {β ρ_s : ℝ}, β ≠ 0 →
    ∀ (hβ : |β| ≤ gropeShiftBound 4) (hρs0 : 0 < ρ_s), ρ_s ≤ |Real.sin β| / 8 →
      ∀ (hρ32 : ρ_s ≤ 1 / 32),
    Disjoint ((st.G_A.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρs0 hρ32).1.carrier
      ((C1.T6 k).Φ '' ((S0.dec k).h₁ (fplus_dualStage1Outlet (S0.dec k) i₁)).support) ∧
    ((st.G_A.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρs0 hρ32).1.carrier ⊆
      (st.G_A.shrinkOuterCollar hc0 hc).1.bodyCarrier ∪ st.G_A.capsCarrier

private lemma rb04c2_ga_col_of_base
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b₁ b₂ : FramedDiskBoundary M K_obs} (hb : b₁ = b₂)
    (G₁ : SmoothModelGrope4D b₁ 4) (G₂ : SmoothModelGrope4D b₂ 4) (hG : HEq G₁ G₂)
    {η_col : ℝ} {f g : StandardHandle → M}
    (hBase : ∀ p : StandardHandle, 1 - η_col ≤ ‖(p.1 : Euc2)‖ → G₁.stage.baseMap (handleToEuc4 p) = f p)
    (hEq : ∀ p : StandardHandle, 1 - (4 * η_col) / 4 ≤ ‖(p.1 : Euc2)‖ → f p = g p) :
    ∀ p : StandardHandle, 1 - (4 * η_col) / 4 ≤ ‖(p.1 : Euc2)‖ → G₂.stage.baseMap (handleToEuc4 p) = g p := by
  cases hb; cases hG
  intro p hp
  rw [hBase p (by linarith only [hp]), hEq p hp]

attribute [local irreducible] smoothModelGropeLevel
  SmoothModelGrope4D.subGropeRot SmoothModelGrope4D.shrinkOuterCollar

set_option maxHeartbeats 500000 in
/-- Builds the opaque `(sc, tb, cp, st)` Step 0 stage-1 / height-4 `G_A` / `extCollar` `S_B` bundle. -/
theorem routeB_step0_mk_triple
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (S0 : P1BStep3Stage0Data C1)
    (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) :
    ∃ (sc : RB04C2Sc) (tb : RB04C2Tubes S0 k i₁)
      (cp : RB04C2Sets (M := M) S0 k i₁) (st : RB04C2Stages OG.obstacleWExt),
      RB04C2ScProp sc tb.ρ_tube1 tb.ρ_tube1' tb.ρ_tube2 tb.ρ_side ∧
      RB04C2GeomProp S0 k i₁ sc tb cp ∧
      RB04C2StageProp S0 k i₁ sc tb cp st := by
  classical
  let T6 := C1.T6 k; let dec := S0.dec k
  let r₁ := dec.r₁; let i₁d := fplus_dualStage1Outlet dec i₁
  let r₂ := dec.r₂ i₁; let r₂d := dec.r₂ i₁d
  have ha₁ : (Tower.attach r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂d : (Tower.attach r₂d (dec.h₂ i₁d)).Admissible := dec.eq₂ i₁d ▸ ha₁.sub i₁d
  have hs₁ : (Tower.attach r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hr₁_W : r₁.surface.image ⊆ T6.W := (subset_union_left.trans (Tower.stage dec.h₁)).trans hs₁
  have hh₁_W (o : r₁.Outlet) : (dec.h₁ o).support ⊆ T6.W := (Tower.child_subset dec.h₁ o).trans hs₁
  have hr₂_W : r₂.surface.image ⊆ T6.W :=
    (dec.eq₂ i₁ ▸ (subset_union_left.trans (Tower.stage (dec.h₂ i₁)))).trans (hh₁_W i₁)
  have hW_obs : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    disjoint_compl_left.mono_left (T6.image_sub.trans (H5.U_sub_ext k))
  have hW_open : IsOpen (T6.Φ '' T6.W) :=
    p1bStep3_open_image_of_contMDiff_bij T6.openW T6.smooth T6.regular T6.openW Subset.rfl
  obtain ⟨hZfor_cl, hZcap_cl, hKcolL_cl, hKh2_cl, hRoom_o, hVext_o,
      hZfor_base, hZcap_r1, hZcap_r2, hKh2_r1, hKh2_r2plane,
      hKcolL_h1d, hKcolL_h1, hCap_core_V, hCap_open_h1d⟩ :=
    routeB_step0_obstacles C1 hCol S0 k i₁
  obtain ⟨hKrest_cl, hKrest_tor, hKrest_h1d, hBase_split⟩ :=
    fplus_stage1_baseRest_props T6 dec i₁
  have hA_cl : IsClosed (rb04c2_Aavoid S0 k i₁) :=
    ((hZcap_cl.union hKh2_cl).union hZfor_cl).union hKrest_cl
  have hZcore_cl : IsClosed (rb04c2_Zcore S0 k i₁) :=
    hKcolL_cl.union ((r₁.surface.isCompact_image.union (dec.h₁ i₁d).compact_support).image_of_continuousOn
      (T6.smooth.continuousOn.mono (union_subset hr₁_W (hh₁_W i₁d)))).isClosed
  have hr1_base : T6.Φ '' r₁.surface.image ⊆ T6.baseCarrier := by
    rintro _ ⟨x, hx, rfl⟩; exact Or.inl ⟨x, Or.inl (by rw [dec.eq₁]; exact Tower.stage _ (Or.inl hx)), rfl⟩
  have hh1_base (o : r₁.Outlet) : T6.Φ '' (dec.h₁ o).support ⊆ T6.baseCarrier := by
    rintro _ ⟨x, hx, rfl⟩; exact Or.inl ⟨x, Or.inl (by rw [dec.eq₁]; exact Tower.child_subset _ o hx), rfl⟩
  obtain ⟨e_r1, U_surf1, _, _, ρ_tube1, _, _, he_eq1, _, hsurf1_sub, hρt1_pos, htube1_sub, _⟩ :=
    p1bStep3_oai_stage_openTube r₁.surface T6.openW hr₁_W
  obtain ⟨U_c0, ρ_side, hρside0, hUc0_o, hUc0_W, hUc0_int, hUc0_disj_r1, hUc0_pw, hUc0_side⟩ :=
    p1bStep3_oai_child_sideSeparatedBoxes ha₁ T6.openW hs₁ T6.openW (fun x hx => hs₁ hx.1)
  let U_boxA : Set complexTwoSpace :=
    U_c0 i₁d ∩ (T6.W ∩ T6.Φ ⁻¹' (rb04c2_KcolL C1 k ∪ rb04c2_Zfor C1 k ∪ fplus_stage1_baseRest T6 dec i₁)ᶜ)
  have hUboxA_o : IsOpen U_boxA :=
    (hUc0_o i₁d).inter (T6.smooth.continuousOn.isOpen_inter_preimage T6.openW
      ((hKcolL_cl.union hZfor_cl).union hKrest_cl).isOpen_compl)
  have hUboxA_W : U_boxA ⊆ T6.W := inter_subset_right.trans inter_subset_left
  have hUboxA_int : (dec.h₁ i₁d).interiorSupport ⊆ U_boxA := fun x hx => by
    refine ⟨hUc0_int i₁d hx, hh₁_W i₁d hx.1, ?_⟩
    rintro ((hC | hF) | hR)
    · exact Set.disjoint_left.mp hKcolL_h1d hC ⟨x, hx.1, rfl⟩
    · exact Set.disjoint_left.mp hZfor_base hF (hh1_base i₁d ⟨x, hx.1, rfl⟩)
    · exact Set.disjoint_left.mp hKrest_h1d hR ⟨x, hx.1, rfl⟩
  have hOut1_eq (o : r₁.Outlet) :
      (r₁.outletCircle o).chart = r₁.surface.chart ∘ r₁.surface.sites.outletChart o.1.1.1 o.1.2 1 := by
    rw [TowerStage.outletCircle, r₁.surface.outgoingBoundary_eq, r₁.freeFactorUntwisted o.1 o.2]
  have hGerm_A : SameBoundaryGerm r₂d.surface.attachingBoundary.chart
      (r₁.surface.chart ∘ r₁.surface.sites.outletChart i₁.1.1.1 i₁d.1.2 1) := by
    have h := ha₁.entry i₁d
    change SameBoundaryGerm (dec.h₁ i₁d).attachingBoundary.chart (r₁.outletCircle i₁d).chart at h
    rw [hOut1_eq i₁d, dec.eq₂ i₁d] at h; exact h
  have hGerm_B : SameBoundaryGerm r₂.surface.attachingBoundary.chart
      (r₁.surface.chart ∘ r₁.surface.sites.outletChart i₁.1.1.1 i₁.1.2 1) := by
    have h := ha₁.entry i₁
    change SameBoundaryGerm (dec.h₁ i₁).attachingBoundary.chart (r₁.outletCircle i₁).chart at h
    rw [hOut1_eq i₁, dec.eq₂ i₁] at h; exact h
  obtain ⟨δ_gA, hδgA0, _, hδgA_eq⟩ := rb04c2_sameBoundaryGerm_ball hGerm_A
  obtain ⟨δ_gB, hδgB0, _, hδgB_eq⟩ := rb04c2_sameBoundaryGerm_ball hGerm_B
  obtain ⟨δ_pt, hδpt0, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
  obtain ⟨η₁, hη₁0, hη₁_half, hη₁_sites⟩ := p1bStep3_sites_exists_eta r₁.surface.sites
  obtain ⟨η₂, hη₂0, _, hη₂_sites⟩ := p1bStep3_sites_exists_eta r₂.surface.sites
  obtain ⟨η₂d, hη₂d0, _, hη₂d_sites⟩ := p1bStep3_sites_exists_eta r₂d.surface.sites
  let K_tor1 := r₁.surface.sites.torusInclusion i₁.1.1.1 '' puncturedTorus
  have hKtor1_cpt : IsCompact K_tor1 :=
    isCompact_puncturedTorus.image_of_continuousOn
      ((r₁.surface.sites.diffeoOn_torusInclusion i₁.1.1.2).cont.mono puncturedTorus_subset_chart)
  have hKtor1_sub : K_tor1 ⊆ r₁.surface.sites.surface := by
    rintro _ ⟨t, ht, rfl⟩; exact r₁.surface.sites.torus_mem_surface i₁.1.1.2 t ht
  obtain ⟨ρ_torA, hρtorA0, hρtorA_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₁.surface T6.openW hr₁_W
      hKtor1_cpt hKtor1_sub (T6.smooth.continuousOn.isOpen_inter_preimage T6.openW hA_cl.isOpen_compl)
      (by rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
          have hw0 : w = 0 := hw; subst hw0
          have hsr : r₁.surface.chart (s, 0) ∈ r₁.surface.image := ⟨s, hKtor1_sub hs, rfl⟩
          refine ⟨hr₁_W hsr, ?_⟩
          rintro (((hC | hH) | hF) | hR)
          · exact Set.disjoint_left.mp hZcap_r1 hC ⟨_, hsr, rfl⟩
          · exact Set.disjoint_left.mp hKh2_r1 hH ⟨_, hsr, rfl⟩
          · exact Set.disjoint_left.mp hZfor_base hF (hr1_base ⟨_, hsr, rfl⟩)
          · exact Set.disjoint_left.mp hKrest_tor hR ⟨_, ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩, rfl⟩)
  obtain ⟨e_gA, hgA_src, _, hgA_eq⟩ :=
    r₂d.surface.attachingBoundary.diffeoOn.extends_to_partialHomeomorph isCompact_attachingCircle
  obtain ⟨δ_colA, hδcolA0, hδcolA_th⟩ :=
    isCompact_attachingCircle.exists_thickening_subset_open
      ((hgA_eq ▸ e_gA.continuousOn).isOpen_inter_preimage e_gA.open_source
        (T6.smooth.continuousOn.isOpen_inter_preimage T6.openW hKcolL_cl.isOpen_compl))
      (fun q hq => by
        have hm : r₂d.surface.attachingBoundary.chart q ∈ (dec.h₁ i₁d).support := by
          rw [dec.eq₂ i₁d]; exact Tower.stage _ (Or.inl (r₂d.surface.attachingBoundary_subset_image ⟨q, hq, rfl⟩))
        exact ⟨hgA_src hq, hh₁_W i₁d hm, fun hC => Set.disjoint_left.mp hKcolL_h1d hC ⟨_, hm, rfl⟩⟩)
  obtain ⟨ρ_bdy, hρbdy0, hBdy_build⟩ :=
    fplus_stage_polarBoundary (K := OG.obstacleWExt) r₁.surface T6.openW T6.smooth T6.injective
      hr₁_W hW_obs hη₁0 hη₁_half
  obtain ⟨ρ_1_max, ρ_tube1', hρ1_pos, hρt1'_pos, hS1_build⟩ :=
    p1bStep3_oaiStage_to_smoothModelSurface (K := OG.obstacleWExt) r₁.surface
      ⟨i₁.1.1.1, i₁.1.1.2⟩ T6.openW T6.smooth T6.regular T6.injective hr₁_W hW_obs
      hη₁0 hη₁_half hη₁_sites
  have hKcolL_CA : Disjoint (rb04c2_KcolL C1 k) (T6.Φ '' (r₁.surface.chart ''
      ((r₁.surface.sites.torusInclusion i₁.1.1.1 ''
        range (p1bStep3_swapFactor i₁.1.2).coordinateCircle) ×ˢ ({(0 : ℂ)} : Set ℂ)))) := by
    refine hKcolL_h1d.mono_right (image_mono ?_)
    rintro _ ⟨⟨_, w⟩, ⟨⟨_, ⟨θ, rfl⟩, rfl⟩, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    have hm : r₁.surface.chart (r₁.surface.sites.torusInclusion i₁.1.1.1
        (i₁d.1.2.coordinateCircle θ), 0) ∈ (r₁.outletCircle i₁d).support := by
      rw [TowerStage.outletCircle, FramedCircle.image_eq_range_circle]
      exact ⟨θ, by rw [FramedSurface.circle_outgoingBoundary]; rfl⟩
    rw [← (ha₁.entry i₁d).framedCircle_image_eq] at hm
    rw [dec.eq₂ i₁d] at hm ⊢
    exact Tower.stage _ (Or.inl (r₂d.surface.attachingBoundary_subset_image hm))
  obtain ⟨α_col, ρ_col_max, hαcol0, hαcol16, hρcol0, _, hKproj_colL⟩ :=
    rb04c2_Kproj_disj_circle_clean (K := OG.obstacleWExt) r₁.surface T6.openW T6.smooth
      hr₁_W i₁.1.1 i₁.1.2 hKcolL_cl hKcolL_CA
  obtain ⟨η_c, hηc0, hηc_q, hηc_s2, hηc_s2d, hηc_dgA, hηc_dgB, hηc_side, hηc_torA,
      hηc_t1, hηc_t1', hηc_colA⟩ :
      ∃ η_c : ℝ, 0 < η_c ∧ η_c < 1 / 4 ∧
        (∀ p ∈ r₂.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η_c) ∧
        (∀ p ∈ r₂d.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η_c) ∧
        η_c < δ_gA ∧ η_c < δ_gB ∧ η_c < ρ_side ∧ η_c < ρ_torA ∧
        η_c < ρ_tube1 ∧ η_c < ρ_tube1' ∧ η_c < δ_colA := by
    let η_lim := min (min η₂ η₂d) (min (1 / 4) (min (min δ_gA δ_gB)
      (min (min ρ_side ρ_torA) (min (min ρ_tube1 ρ_tube1') δ_colA))))
    have hηlim0 : 0 < η_lim := lt_min (lt_min hη₂0 hη₂d0) (lt_min (by norm_num)
      (lt_min (lt_min hδgA0 hδgB0) (lt_min (lt_min hρside0 hρtorA0)
        (lt_min (lt_min hρt1_pos hρt1'_pos) hδcolA0))))
    have hηc_lt : η_lim / 2 < η_lim := by linarith only [hηlim0]
    exact ⟨η_lim / 2, by positivity,
      hηc_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      fun p hp => by linarith only [hη₂_sites p hp, hηc_lt.le.trans ((min_le_left _ _).trans (min_le_left _ _))],
      fun p hp => by linarith only [hη₂d_sites p hp, hηc_lt.le.trans ((min_le_left _ _).trans (min_le_right _ _))],
      hηc_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))),
      hηc_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))),
      hηc_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))),
      hηc_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))),
      hηc_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))))),
      hηc_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))),
      hηc_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))⟩
  let δ_c := η_c / 8; let Λ_c : ℝ := 1 / 4
  have hδc0 : 0 < δ_c := by positivity
  have hδc8 : δ_c ≤ 1 / 8 := by dsimp only [δ_c]; linarith only [hηc_q]
  have hΛc0 : 0 < Λ_c := by norm_num
  have hΛc2 : Λ_c ≤ 1 / 2 := by norm_num
  obtain ⟨K_hd_in, hKhd_cpt, hKhd_int, hKhd_split⟩ := fplus_towerSupport_split ha₂d hηc0
  obtain ⟨E_caps, E_open, ρ_d_max, K_bd, K_ext, hEcaps_cl, hEopen_sub, hEcaps_Vext, _, _,
      hρd_pos, hKbd_cpt, hKbd_sub, hKext_cpt, hKext_sub, hGA_build⟩ :=
    fplus_lift_stage1_child_modeII_extCollar_coreAvoid T6 dec i₁d hUboxA_o hUboxA_W hUboxA_int
      (S0.cap7_gp k) hVext_o hCap_core_V hCap_open_h1d hηc0 (by linarith only [hηc_q]) hηc_s2d
      hδc0 le_rfl hΛc0 hΛc2
  obtain ⟨e_r2, U_surf2, ρ_s_max, ρ_tube2, he_eq2, hsurf2_sub, htube2_sub, hρs_pos, hρt2_pos, _, hSB_build⟩ :=
    p1bStep3A_oaiStage_to_smoothModelSurface_extCollar (K := OG.obstacleWExt) r₂.surface
      (by obtain ⟨x⟩ := dec.ne₂ i₁; exact ⟨x.1, x.2⟩)
      T6.openW T6.smooth T6.regular T6.injective hr₂_W hW_obs hηc0 (by linarith only [hηc_q]) hηc_s2
      hδc0 le_rfl hΛc0 hΛc2
  obtain ⟨ρ_nE, hρnE0, hρnE_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₁.surface T6.openW hr₁_W
      r₁.surface.sites.isCompact_surface Subset.rfl
      (T6.smooth.continuousOn.isOpen_inter_preimage T6.openW hEcaps_cl.isOpen_compl)
      (by rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
          have hw0 : w = 0 := hw; subst hw0
          exact ⟨hr₁_W ⟨s, hs, rfl⟩, fun hE => (hEcaps_Vext hE).2 (Or.inr ⟨_, Or.inl ⟨s, hs, rfl⟩, rfl⟩)⟩)
  obtain ⟨ρ_nKbd, hρnKbd0, hρnKbd_disj⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₁.surface T6.openW hr₁_W hKbd_cpt
      ((hUc0_disj_r1 i₁d).mono (hKbd_sub.trans inter_subset_left) subset_union_left)
  obtain ⟨ρ_nKhd, hρnKhd0, hρnKhd_disj⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₁.surface T6.openW hr₁_W hKhd_cpt
      ((ha₁.interior_disjoint i₁d).mono (fun x hx => dec.eq₂ i₁d ▸ hKhd_int hx) subset_union_left)
  obtain ⟨hKs2_cpt, hKs2_sub, hKs2_disj_bdy⟩ :=
    p1bStep3_oai_surface_innerCore_compact r₂.surface hηc0 (by linarith only [hηc_q]) hηc_s2
  obtain ⟨K_s2, hKs2_eq⟩ : ∃ s : Set r₂.surface.sites.ambientSurface,
      s = r₂.surface.sites.planeInclusion '' (r₂.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η_c / 8)) ∪
        ⋃ p ∈ r₂.surface.sites.sites, r₂.surface.sites.torusInclusion p '' puncturedTorus := ⟨_, rfl⟩
  rw [← hKs2_eq] at hKs2_cpt hKs2_sub hKs2_disj_bdy
  let K_s2_0 := r₂.surface.chart '' (K_s2 ×ˢ ({(0 : ℂ)} : Set ℂ))
  have hKs2_0_int : K_s2_0 ⊆ (dec.h₁ i₁).interiorSupport := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    refine ⟨by rw [dec.eq₂ i₁]; exact Tower.stage _ (Or.inl ⟨s, hKs2_sub hs, rfl⟩), fun hb => ?_⟩
    rw [dec.eq₂ i₁] at hb; exact Set.disjoint_left.mp hKs2_disj_bdy ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩ hb
  obtain ⟨V_s2, V_r1, hVs2_o, hVr1_o, hKs2_Vs2, hr1_Vr1, hVs2_disj_Vr1⟩ :=
    rb04c2_compact_disj_compact_open
      ((hKs2_cpt.prod isCompact_singleton).image_of_continuousOn
        (r₂.surface.diffeoOn.cont.mono fun _ hx => ⟨hKs2_sub hx.1, hx.2⟩))
      r₁.surface.isCompact_image ((ha₁.interior_disjoint i₁).mono hKs2_0_int subset_union_left)
  obtain ⟨ρ_s2_sep, hρs2_pos, hρs2_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₂.surface T6.openW hr₂_W hKs2_cpt hKs2_sub
      (hVs2_o.inter (hUc0_o i₁)) (fun x hx => ⟨hKs2_Vs2 hx, hUc0_int i₁ (hKs2_0_int hx)⟩)
  obtain ⟨ρ_r1_s2, hρr1s2_pos, hρr1s2_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₁.surface T6.openW hr₁_W
      r₁.surface.sites.isCompact_surface Subset.rfl hVr1_o
      (by rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0; exact hr1_Vr1 ⟨s, hs, rfl⟩)
  obtain ⟨ρ_base, hρb0, hρb_bdy, hρb_1max, hρtor_d, hρtor_s, hρb_nE, hρb_nKbd, hρb_nKhd,
      hρb_torA, hρb_r1s2, hρtor_pi, hρtor_col, hρtor_s2, hρtor_pt, hρb_t1, hρb_t2, hρb_ηc⟩ :
      ∃ ρ_base : ℝ, 0 < ρ_base ∧ ρ_base < ρ_bdy ∧ ρ_base < ρ_1_max ∧
        ρ_base / 8 < ρ_d_max ∧ ρ_base / 8 < ρ_s_max ∧
        ρ_base ≤ ρ_nE ∧ ρ_base ≤ ρ_nKbd ∧ ρ_base ≤ ρ_nKhd ∧
        ρ_base ≤ ρ_torA ∧ ρ_base ≤ ρ_r1_s2 ∧
        ρ_base / 8 ≤ 1 / (16 * Real.pi) ∧ ρ_base / 8 ≤ ρ_col_max ∧
        ρ_base / 8 ≤ ρ_s2_sep ∧ ρ_base / 8 < δ_pt ∧
        ρ_base < ρ_tube1 / 2 ∧ ρ_base < ρ_tube2 / 2 ∧ ρ_base < η_c / 8 := by
    let ρ_lim := min (min (min ρ_bdy ρ_1_max) (min (8 * ρ_d_max) (8 * ρ_s_max)))
      (min (min (min ρ_nE ρ_nKbd) (min ρ_nKhd (min ρ_torA ρ_r1_s2)))
        (min (min (8 * (1 / (16 * Real.pi))) (8 * ρ_col_max))
          (min (min (8 * ρ_s2_sep) (8 * δ_pt)) (min (min (ρ_tube1 / 2) (ρ_tube2 / 2)) (η_c / 8)))))
    have hρlim0 : 0 < ρ_lim :=
      lt_min (lt_min (lt_min hρbdy0 hρ1_pos) (lt_min (by positivity) (by positivity)))
        (lt_min (lt_min (lt_min hρnE0 hρnKbd0) (lt_min hρnKhd0 (lt_min hρtorA0 hρr1s2_pos)))
          (lt_min (lt_min (by positivity) (by positivity))
            (lt_min (lt_min (by positivity) (by positivity))
              (lt_min (lt_min (by positivity) (by positivity)) (by positivity)))))
    have hρb_lt : ρ_lim / 2 < ρ_lim := by linarith only [hρlim0]
    exact ⟨ρ_lim / 2, by positivity,
      hρb_lt.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
      hρb_lt.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))),
      by linarith only [hρb_lt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))],
      by linarith only [hρb_lt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))],
      hρb_lt.le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))),
      hρb_lt.le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))),
      hρb_lt.le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))),
      hρb_lt.le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))),
      hρb_lt.le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))),
      by linarith only [hρb_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))],
      by linarith only [hρb_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))],
      by linarith only [hρb_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))))],
      by linarith only [hρb_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))],
      hρb_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))))),
      hρb_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))),
      hρb_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))⟩
  let ρ_tor := ρ_base / 8; let lam_tor := 2 * Real.pi * ρ_tor
  have hρtor0 : 0 < ρ_tor := by positivity
  have hρtor_ηc : 8 * ρ_tor < η_c / 8 := by dsimp only [ρ_tor]; linarith only [hρb_ηc]
  have hlam0 : 0 < lam_tor := by positivity
  have hlam1 : lam_tor ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hρtor_pi (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    have h2 : 2 * Real.pi * (1 / (16 * Real.pi)) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
    dsimp only [lam_tor, ρ_tor]; linarith only [h1, h2]
  obtain ⟨b₁, hb₁_eq⟩ := hBdy_build hρb0 hρb_bdy
  obtain ⟨e₁, S₁, hG₁, hS1_W, hS1_tube, _, _, hS1_torNorm, hS1_basis, hS1_torEq, _⟩ :=
    hS1_build ρ_base hρb0 hρb_1max (b := b₁) (TW := id)
      contDiff_id (fun _ => by rw [fderiv_id]; exact Function.bijective_id)
      injective_id (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (sgn := 1) (by norm_num) hb₁_eq
  let j₀ := e₁.symm i₁.1.1
  have hej : e₁ j₀ = i₁.1.1 := e₁.apply_symm_apply i₁.1.1
  let j : Fin S₁.toThickened.genus := j₀.cast hG₁.symm
  have hS1_tor_j : ∀ z : Euc4, S₁.torusMap j z =
      T6.Φ (r₁.surface.chart (Prod.map (r₁.surface.sites.torusInclusion i₁.1.1.1) id
        (p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor 1 z))) := fun z => by
    have h := hS1_torEq j₀ z; rwa [hej] at h
  obtain ⟨b₁', S₁', j', hS1'_th, hS1'_torImg, hS1'_basA, hS1'_basB, hS1'_extB, hS1'_torEq_sec, hS1'_torEq_fst⟩ :=
    rb04c2_swapAB_exists S₁ j i₁.1.2
  obtain ⟨hH_cd, hH_pos, hH_per⟩ := p1bStep3_pinchBridgeLift_props hlam0 hlam1
  obtain ⟨TW_c, hTW_eq⟩ : ∃ f : Euc4 → Euc4,
      f = p1bStep3_collarTwistEuc4 η_c (p1bStep3_pinchBridgeLift lam_tor) := ⟨_, rfl⟩
  obtain ⟨hTW_cd, hTW_bij, hTW_inj, hTW_norm, hTW_snd, hTW_id⟩ :=
    p1bStep3_collarTwistEuc4_props hηc0 (by linarith only [hηc_q]) hH_cd hH_pos hH_per
  rw [← hTW_eq] at hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id
  obtain ⟨sgn_A, sgn_B, hsgnA_eq, hsgnB_eq⟩ :
      ∃ a b : ℝ, a = (match i₁.1.2 with | .second => 1 | .first => -1) ∧
        b = (match i₁.1.2 with | .second => -1 | .first => 1) := ⟨_, _, rfl, rfl⟩
  have hsgnA : |sgn_A| = 1 := by rw [hsgnA_eq]; cases i₁.1.2 <;> norm_num
  have hsgnB : |sgn_B| = 1 := by rw [hsgnB_eq]; cases i₁.1.2 <;> norm_num
  have hCol_germ_A : ∀ (z : Euc4), 1 - η_c / 8 ≤ ‖(euc4ToEuc2Prod z).1‖ →
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      let w_pol := p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_A (TW_c z)
      r₂d.surface.attachingBoundary.chart w_pol =
        r₁.surface.chart (r₁.surface.sites.outletChart i₁.1.1.1 i₁d.1.2 1 w_pol) := fun z hlo hhi hv => by
    have hpr := uniDual_extPolarCollarMap_outlet_props hηc0 (by linarith only [hηc_q]) hδc0 le_rfl
      hρtor0 hρtor_pi hΛc0 hΛc2 hsgnA i₁d.1.2 (z := TW_c z) (by rwa [hTW_norm]) (by rwa [hTW_norm]) (by rwa [hTW_snd])
    dsimp only at hpr
    let w_pol := p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_A (TW_c z)
    exact hδgA_eq w_pol.1 w_pol.2 (by linarith only [hpr.2.2.2.2.2.1, hηc_dgA, hρtor_ηc, hηc0, hρtor0])
      hpr.2.2.2.2.1 (by linarith only [hpr.2.2.2.2.2.2.1, hηc_dgA, hρtor_ηc, hηc0, hρtor0])
  have hCol_germ_B : ∀ (z : Euc4), 1 - η_c / 8 ≤ ‖(euc4ToEuc2Prod z).1‖ →
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      let w_pol := p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_B (TW_c z)
      r₂.surface.attachingBoundary.chart w_pol =
        r₁.surface.chart (r₁.surface.sites.outletChart i₁.1.1.1 i₁.1.2 1 w_pol) := fun z hlo hhi hv => by
    have hpr := uniDual_extPolarCollarMap_outlet_props hηc0 (by linarith only [hηc_q]) hδc0 le_rfl
      hρtor0 hρtor_pi hΛc0 hΛc2 hsgnB i₁.1.2 (z := TW_c z) (by rwa [hTW_norm]) (by rwa [hTW_norm]) (by rwa [hTW_snd])
    dsimp only at hpr
    let w_pol := p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_B (TW_c z)
    exact hδgB_eq w_pol.1 w_pol.2 (by linarith only [hpr.2.2.2.2.2.1, hηc_dgB, hρtor_ηc, hηc0, hρtor0])
      hpr.2.2.2.2.1 (by linarith only [hpr.2.2.2.2.2.2.1, hηc_dgB, hρtor_ηc, hηc0, hρtor0])
  have hbA_eq : ∀ p : attachingRegion, (S₁'.toThickened.basisA j').map p =
      T6.Φ (r₂d.surface.attachingBoundary.chart
        (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_A (TW_c (handleToEuc4 p.1)))) := fun p => by
    have hp1 : ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖ = 1 := by
      simp [handleToEuc4, mem_sphere_zero_iff_norm.mp p.2]
    have hge := hCol_germ_A (handleToEuc4 p.1) (by linarith only [hp1, hηc0]) hp1.le
      (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2.2)
    dsimp only at hge; rw [hge,
      uniDual_extPolarCollarMap_eq_polar_on_sphere hηc0 hδc0 le_rfl hδc8 (by rw [hTW_norm, hp1]),
      show TW_c (handleToEuc4 p.1) = _ from hTW_eq ▸ p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith only [hηc_q]) p,
      hS1'_basA p]
    have hb := hS1_basis j₀ η_c hηc0 p; rw [hej] at hb
    cases h : i₁.1.2
    · rw [show i₁d.1.2 = .second by simp [i₁d, fplus_dualStage1Outlet, p1bStep3_swapFactor, h],
        show sgn_A = -1 by simp [hsgnA_eq, h]]; exact hb.2
    · rw [show i₁d.1.2 = .first by simp [i₁d, fplus_dualStage1Outlet, p1bStep3_swapFactor, h],
        show sgn_A = 1 by simp [hsgnA_eq, h]]; exact hb.1
  have hbB_eq : ∀ p : attachingRegion, (S₁'.toThickened.basisB j').map p =
      T6.Φ (r₂.surface.attachingBoundary.chart
        (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_B (TW_c (handleToEuc4 p.1)))) := fun p => by
    have hp1 : ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖ = 1 := by
      simp [handleToEuc4, mem_sphere_zero_iff_norm.mp p.2]
    have hge := hCol_germ_B (handleToEuc4 p.1) (by linarith only [hp1, hηc0]) hp1.le
      (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2.2)
    dsimp only at hge; rw [hge,
      uniDual_extPolarCollarMap_eq_polar_on_sphere hηc0 hδc0 le_rfl hδc8 (by rw [hTW_norm, hp1]),
      show TW_c (handleToEuc4 p.1) = _ from hTW_eq ▸ p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith only [hηc_q]) p,
      hS1'_basB p]
    have hb := hS1_basis j₀ η_c hηc0 p; rw [hej] at hb
    cases h : i₁.1.2
    · rw [show sgn_B = 1 by simp [hsgnB_eq, h]]; exact hb.1
    · rw [show sgn_B = -1 by simp [hsgnB_eq, h]]; exact hb.2
  obtain ⟨G_A, η_colA, hηcA0, hηcA_le, hGA_base, hGA_W, hGA_twoZone, hGA_caps, hGA_openCaps,
      hGA_shrink, hGA_rot⟩ :=
    hGA_build ρ_tor hρtor0 hρtor_d hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgnA hbA_eq
  obtain ⟨_, _, S_B, _, _, _, hSB_twoZone, _, _, _, ⟨η_colB, hηcB0, hηcB_le, hSB_base⟩, _, _⟩ :=
    hSB_build ρ_tor hρtor0 hρtor_s hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgnB hbB_eq
  rw [← hKs2_eq] at hSB_twoZone
  have hS1'_extBasis : ∀ (side : Bool) (z : Euc4), 1 - δ_c / 4 ≤ ‖(euc4ToEuc2Prod z).1‖ →
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      S₁'.torusMap j' (extBasisModel4D side (collarLinMap Λ_c z)) =
        T6.Φ (r₁.surface.chart (r₁.surface.sites.outletChart i₁.1.1.1
          (match side with | false => i₁d.1.2 | true => i₁.1.2) 1
          (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c
            (match side with | false => sgn_A | true => sgn_B) (TW_c z)))) := by
    intro side z hlo hhi hv
    let v : Euc2 := (euc4ToEuc2Prod z).2
    have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs (v 0) ▸ PiLp.norm_apply_le v 0).trans hv
    have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs (v 1) ▸ PiLp.norm_apply_le v 1).trans hv
    obtain ⟨hcl_pos, hcl_lt2⟩ := rb04c2_collarLinMap_norm hΛc0 hΛc2 (by linarith only [hlo, hδc8]) hhi
    have heq_f := p1bStep3A_oaiTorusPinchedMapSigned_extBasis_eq hηc0 (by linarith only [hηc_q]) hδc0 le_rfl hδc8
      hρtor0 hρtor_pi hΛc0 hΛc2 (sgn_par := 1) (by norm_num) false hlo hhi hv0 hv1
    have heq_t := p1bStep3A_oaiTorusPinchedMapSigned_extBasis_eq hηc0 (by linarith only [hηc_q]) hδc0 le_rfl hδc8
      hρtor0 hρtor_pi hΛc0 hΛc2 (sgn_par := 1) (by norm_num) true hlo hhi hv0 hv1
    dsimp only at heq_f heq_t
    rw [hS1'_extB side hcl_pos hcl_lt2]
    cases h : i₁.1.2 <;> cases side
    · simp only [↓reduceIte, Bool.not_false]
      rw [hS1_tor_j, heq_t]
      simp only [i₁d, fplus_dualStage1Outlet, p1bStep3_swapFactor, hsgnA_eq, h, HandleSites.outletChart,
        Function.comp_apply, rotateNormal_one, ↓reduceIte, hTW_eq, lam_tor]; rfl
    · simp only [↓reduceIte, Bool.not_true]
      rw [hS1_tor_j, heq_f]
      simp only [hsgnB_eq, h, HandleSites.outletChart, Function.comp_apply, rotateNormal_one,
        Bool.false_eq_true, ↓reduceIte, hTW_eq, lam_tor]; rfl
    · simp only [reduceCtorEq, ↓reduceIte]
      rw [hS1_tor_j, heq_f]
      simp only [i₁d, fplus_dualStage1Outlet, p1bStep3_swapFactor, hsgnA_eq, h, HandleSites.outletChart,
        Function.comp_apply, rotateNormal_one, Bool.false_eq_true, ↓reduceIte, hTW_eq, lam_tor]; rfl
    · simp only [reduceCtorEq, ↓reduceIte]
      rw [hS1_tor_j, heq_t]
      simp only [hsgnB_eq, h, HandleSites.outletChart, Function.comp_apply, rotateNormal_one,
        ↓reduceIte, hTW_eq, lam_tor]; rfl
  have hS1_disj_Kbd : Disjoint S₁.toThickened.thickening (T6.Φ '' K_bd) := by
    rw [Set.disjoint_left]; rintro _ hyS ⟨x, hxK, rfl⟩
    rcases hS1_tube hyS with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, hEq'⟩
    have hm := (htube1_sub (show (s, w) ∈ U_surf1 ×ˢ ball (0 : ℂ) ρ_tube1 from
      ⟨hsurf1_sub hs, mem_ball_zero_iff.mpr (by linarith only [mem_closedBall_zero_iff.mp hw, hρb_t1])⟩)).2
    exact Set.disjoint_left.mp hρnKbd_disj hxK
      (T6.injective (hUboxA_W (hKbd_sub hxK)) hm hEq'.symm ▸
        ⟨(s, w), ⟨hs, closedBall_subset_closedBall (by linarith only [hρb_nKbd]) hw⟩, rfl⟩)
  have hS1_disj_Ecaps : Disjoint S₁.toThickened.thickening E_caps := by
    rw [Set.disjoint_left]; intro y hyS hyE
    rcases hS1_tube hyS with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩
    exact (hρnE_sub ⟨(s, w), ⟨hs, closedBall_subset_closedBall (by linarith only [hρb_nE]) hw⟩, rfl⟩).2 hyE
  have hS1_disj_Khd : Disjoint (T6.Φ '' K_hd_in) S₁.toThickened.thickening := by
    rw [Set.disjoint_left]; rintro _ ⟨x, hxK, rfl⟩ hyS
    rcases hS1_tube hyS with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, hEq'⟩
    have hm := (htube1_sub (show (s, w) ∈ U_surf1 ×ˢ ball (0 : ℂ) ρ_tube1 from
      ⟨hsurf1_sub hs, mem_ball_zero_iff.mpr (by linarith only [mem_closedBall_zero_iff.mp hw, hρb_t1])⟩)).2
    exact Set.disjoint_left.mp hρnKhd_disj hxK
      (T6.injective (hh₁_W i₁d (dec.eq₂ i₁d ▸ (hKhd_int hxK).1)) hm hEq'.symm ▸
        ⟨(s, w), ⟨hs, closedBall_subset_closedBall (by linarith only [hρb_nKhd]) hw⟩, rfl⟩)
  have hS1_sub_Vr1 : S₁.toThickened.thickening ⊆ T6.Φ '' (V_r1 ∩ T6.W) := by
    intro _ hyS
    rcases hS1_tube hyS with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨hρr1s2_sub ⟨(s, w), ⟨hs, closedBall_subset_closedBall (by linarith only [hρb_r1s2]) hw⟩, rfl⟩,
      (htube1_sub (show (s, w) ∈ U_surf1 ×ˢ ball (0 : ℂ) ρ_tube1 from
        ⟨hsurf1_sub hs, mem_ball_zero_iff.mpr (by linarith only [mem_closedBall_zero_iff.mp hw, hρb_t1])⟩)).2⟩, rfl⟩
  have hGA_col_eq : ∀ p : StandardHandle, 1 - (4 * η_colA) / 4 ≤ ‖(p.1 : Euc2)‖ →
      T6.Φ (r₂d.surface.attachingBoundary.chart
        (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_A (TW_c (handleToEuc4 p)))) =
      S₁'.torusMap j' (extBasisModel4D false (collarLinMap Λ_c (handleToEuc4 p))) := by
    intro p hp
    have hp_c : 1 - δ_c / 4 ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ := by
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hp, hηcA_le]
    have hp1 : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ ≤ 1 := by
      simpa only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2
    have hpv : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by
      simpa only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    rw [hS1'_extBasis false _ hp_c hp1 hpv,
      hCol_germ_A _ (by dsimp only [δ_c] at hp_c; linarith only [hp_c, hηc0]) hp1 hpv]
  have hSB_col' : ∀ p : StandardHandle, 1 - 4 * η_colB / 4 ≤ ‖(p.1 : Euc2)‖ →
      S_B.baseMap (handleToEuc4 p) =
        S₁'.torusMap j' (extBasisModel4D true (collarLinMap Λ_c (handleToEuc4 p))) := by
    intro p hp
    have hp_c : 1 - δ_c / 4 ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ := by
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hp, hηcB_le]
    have hp1 : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ ≤ 1 := by
      simpa only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2
    have hpv : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by
      simpa only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    rw [hSB_base p (by linarith only [hp]), hS1'_extBasis true _ hp_c hp1 hpv,
      hCol_germ_B _ (by dsimp only [δ_c] at hp_c; linarith only [hp_c, hηc0]) hp1 hpv]
  let sc : RB04C2Sc :=
    ⟨δ_gA, δ_gB, δ_pt, δ_colA, ρ_torA, α_col, η_c, δ_c, Λ_c, ρ_tor, 4 * η_colA, 4 * η_colB, sgn_A, sgn_B⟩
  let tb : RB04C2Tubes S0 k i₁ :=
    ⟨e_r1, U_surf1, ρ_tube1, ρ_tube1', e_r2, U_surf2, ρ_tube2, U_c0, ρ_side⟩
  let cp : RB04C2Sets (M := M) S0 k i₁ :=
    ⟨K_hd_in, K_s2, V_s2, V_r1, E_caps, E_open, K_bd, K_ext, TW_c⟩
  let st : RB04C2Stages OG.obstacleWExt :=
    ⟨b₁, S₁, j, b₁', S₁', j', G_A, S_B⟩
  have hsc : RB04C2ScProp sc tb.ρ_tube1 tb.ρ_tube1' tb.ρ_tube2 tb.ρ_side :=
    ⟨hδgA0, hδgB0, hδpt0, hαcol0, hαcol16, hηc0, hηc_q, hηc_dgA, hηc_dgB, hηc_side, hηc_torA,
      hηc_t1, hηc_t1', hηc_colA, hδc0, le_rfl, hδc8, hΛc0, hΛc2, hρtor0, hρtor_pi, hρtor_pt,
      by dsimp only [sc, ρ_tor]; linarith only [hρb_torA, hρb0],
      by dsimp only [sc, tb, ρ_tor]; linarith only [hρb_t1, hρb0],
      by dsimp only [sc, tb, ρ_tor]; linarith only [hρb_t2, hρb0],
      hρtor_ηc,
      by dsimp only [sc]; positivity,
      by dsimp only [sc]; linarith only [hηcA_le],
      by dsimp only [sc]; linarith only [hηcA_le, hδc8],
      by dsimp only [sc]; positivity,
      by dsimp only [sc]; linarith only [hηcB_le],
      by dsimp only [sc]; linarith only [hηcB_le, hδc8],
      hsgnA, hsgnB⟩
  have hgm : RB04C2GeomProp S0 k i₁ sc tb cp :=
    ⟨hZfor_cl, hA_cl, hZcore_cl, hRoom_o, hW_obs, hW_open,
      fun _ hy => p1bStep3_mixedChain_mono (by omega) (by omega)
        (p1bStep3_mixedChain_of_mem_H5U T6 (T6.image_sub hy)),
      hZfor_base, hZcap_r2, hKh2_r2plane, hKcolL_h1, hBase_split,
      he_eq1, hsurf1_sub, hρt1_pos, htube1_sub, he_eq2, hsurf2_sub, hρt2_pos, htube2_sub,
      hUc0_W, hUc0_int, hUc0_disj_r1, hUc0_pw, hUc0_side, hηc_s2, hηc_s2d,
      hδgA_eq, hδgB_eq, hδpt, fun q hq => (hδcolA_th hq).2, hρtorA_sub, hKhd_split, hKs2_eq,
      hVs2_disj_Vr1,
      (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by dsimp only [sc, ρ_tor]; linarith only [hρtor_s2])))).trans hρs2_sub,
      fun s hs => ⟨hKs2_Vs2 ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩, hUc0_int i₁ (hKs2_0_int ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩)⟩,
      hEopen_sub, hEcaps_Vext, hKbd_cpt, fun hx => ⟨(hKbd_sub hx).1, (hKbd_sub hx).2.1, (hKbd_sub hx).2.2⟩,
      hKext_cpt, hKext_sub, hTW_norm, hTW_snd⟩
  have hst : RB04C2StageProp S0 k i₁ sc tb cp st := by
    refine ⟨hS1_W, hS1_tor_j, fun t w ht hm hw => hS1_torNorm j₀ t w ht (by rwa [hej]) hw,
      hS1'_th, hS1'_torImg, hS1'_extB, hS1'_torEq_sec, hS1'_torEq_fst,
      hS1_disj_Kbd, hS1_disj_Ecaps, hS1_disj_Khd, hS1_sub_Vr1,
      fun hα0 hαc hρ0 hρ => hKproj_colL S₁ j S₁' j' hS1'_torEq_sec hS1'_torEq_fst hρtor0 hρtor_col hS1_tor_j hα0 hαc hρ0 hρ,
      hbA_eq, hbB_eq,
      rb04c2_ga_col_of_base rfl G_A st.G_A HEq.rfl hGA_base hGA_col_eq,
      hSB_col', fun p hp => hSB_base p (by linarith only [hp]),
      by rw [← rb04c2_ga_body_eq rfl G_A st.G_A HEq.rfl]; exact hGA_W,
      by rw [← rb04c2_ga_body_eq rfl G_A st.G_A HEq.rfl]; exact hGA_twoZone,
      hSB_twoZone,
      by rw [← rb04c2_ga_caps_eq rfl G_A st.G_A HEq.rfl]; exact hGA_caps,
      by rw [← rb04c2_ga_openCaps_eq rfl G_A st.G_A HEq.rfl]; exact hGA_openCaps, ?_, ?_⟩
    · intro c hc0 hc
      exact rb04c2_ga_shrink_cast rfl G_A st.G_A HEq.rfl hc0 hc (hGA_shrink hc0 hc).2
    · intro c hc0 hc β ρ_s hβ0 hβ hρs0 hρs hρ32
      obtain ⟨h1, h2⟩ := hGA_rot hc0 hc hβ0 hβ hρs0 hρs
      exact rb04c2_ga_rot_cast rfl G_A st.G_A HEq.rfl rfl hc0 hc hβ hρs0 (h2 := hρ32) ⟨h1, h2⟩
  exact ⟨sc, tb, cp, st, hsc, hgm, hst⟩

end TripleBundle

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.routeB_step0_mk_triple
