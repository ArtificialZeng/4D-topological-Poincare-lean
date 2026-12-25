import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_GenPos4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2 — Module 4C-4a: Inner Sub-Cap Restriction & Smooth Gluing (`OAI_SwarmP1BDirect_Step2_InnerGlue4D`)

Provides the exact inner sub-cap restriction & gluing bridge used BOTH for `l = k` body clearing
(`BodyClear4D`) and for Stage-6 boundary-twist push-down (`BoundaryTwist4D`):
1. `p1bStep2_euc2BallDiffeo_fderiv_zero`: `fderiv ℝ (p1bStep2_euc2BallDiffeo 0 c) 0 = c • id`.
2. `p1bStep2_restrict_smoothCap_inner`: restricts a collar-matching `C : SmoothCap4D b` to an inner
   sub-cap `C_in : SmoothCap4D b_in` at radius `r_in ∈ (d₀, 1)`.
3. `p1bStep2_glue_inner_smoothCap`: glues ANY modified generic inner sub-cap `C_in' : SmoothCap4D b_in`
   agreeing on `𝓝ˢ attachingCircle` with `C_in` and avoiding the outer annulus
   `C.disc.core '' {r_in ≤ ‖u‖}` back into a full `SmoothCap4D b'` preserving:
   - exact two-sided collar match and `hCol_reg` on `{r_in < ‖u‖ < R₀}`,
   - exact positive-scalar normal-fiber rescaling on `{r_in < ‖u‖}` (preserving relative framing winding!),
   - `P1BStep2GenericCap` and EXACT `discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C_in'.disc`!

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

open private cinfFramedDisc_of_global_smooth_l4 from Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Disk_SmoothApprox4D

section InnerGlue

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- The derivative of `p1bStep2_euc2BallDiffeo 0 c` at `0` is exact positive scaling `c • id`. -/
lemma p1bStep2_euc2BallDiffeo_fderiv_zero (c : ℝ) :
    fderiv ℝ (p1bStep2_euc2BallDiffeo 0 c) 0 = c • ContinuousLinearMap.id ℝ Euc2 := by
  have hden_cd : ContDiff ℝ ∞ (fun v : Euc2 => Real.sqrt (1 + ‖v‖ ^ 2)) :=
    contDiff_iff_contDiffAt.mpr fun v =>
      (Real.contDiffAt_sqrt (by positivity : (1 + ‖v‖ ^ 2 : ℝ) ≠ 0)).comp v
        (contDiff_const.add (contDiff_norm_sq ℝ)).contDiffAt
  have hcoeff : DifferentiableAt ℝ (fun v : Euc2 => c / Real.sqrt (1 + ‖v‖ ^ 2)) 0 :=
    ((contDiff_const.div hden_cd fun v => (Real.sqrt_pos.mpr (by positivity)).ne').differentiable (by simp)) 0
  have hprod := hcoeff.hasFDerivAt.smul (hasFDerivAt_id (0 : Euc2))
  have hEq : p1bStep2_euc2BallDiffeo 0 c = (fun v : Euc2 => c / Real.sqrt (1 + ‖v‖ ^ 2)) • id := by
    funext v; simp [p1bStep2_euc2BallDiffeo]
  rw [hEq, hprod.fderiv]
  ext v; simp

/-- **Inner Sub-Cap Restriction (`p1bStep2_restrict_smoothCap_inner`)**:
Restricts a collar-matching `C : SmoothCap4D b` (`C.disc.extMap (u, 0) = raw u` on `{d₀ < ‖u‖ < R₀}`)
to radius `r_in ∈ (d₀, 1)` via `z ↦ C.disc.extMap (r_in • z₁, ρ_s • z₂)`, producing `C_in : SmoothCap4D b_in`
whose framing stays inside `range C.disc.framing` and whose outer collar matches `raw (r_in • ·)`. -/
theorem p1bStep2_restrict_smoothCap_inner
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    {raw : Euc2 → M} {d₀ R₀ r_in : ℝ}
    (hd₀_pos : 0 < d₀) (hd₀_r : d₀ < r_in) (hr_lt1 : r_in < 1) (hR₀_gt1 : 1 < R₀)
    (hCol_match : ∀ u : Euc2, d₀ < ‖u‖ → ‖u‖ < R₀ → C.disc.extMap (euc2ProdToEuc4 (u, 0)) = raw u)
    (hRaw_inj : InjOn raw {u : Euc2 | d₀ < ‖u‖ ∧ ‖u‖ < R₀})
    (hCore_disj_outer : ∀ u : Euc2, ‖u‖ ≤ d₀ →
      discCoreMap4D C.disc u ∉ raw '' {w : Euc2 | r_in ≤ ‖w‖ ∧ ‖w‖ ≤ 1}) :
    ∃ (b_in : FramedDiskBoundary M K_obs) (C_in : SmoothCap4D b_in) (ρ_s : ℝ),
      0 < ρ_s ∧ ρ_s ≤ 1 ∧
      (∀ z : Euc4, C_in.disc.extMap z =
        C.disc.extMap (euc2ProdToEuc4 (r_in • (euc4ToEuc2Prod z).1, ρ_s • (euc4ToEuc2Prod z).2))) ∧
      range C_in.disc.framing ⊆ range C.disc.framing ∧
      (∀ u : Euc2, d₀ / r_in < ‖u‖ → ‖u‖ < R₀ / r_in →
        C_in.disc.extMap (euc2ProdToEuc4 (u, 0)) = raw (r_in • u)) ∧
      (∀ u : Euc2, ‖u‖ < 1 →
        discCoreMap4D C_in.disc u ∉ raw '' {w : Euc2 | r_in ≤ ‖w‖ ∧ ‖w‖ ≤ 1}) := by
  have hr_pos : 0 < r_in := by linarith
  -- Show `C.disc.extMap` is injective on an open neighborhood of `K_ann := {d₁ ≤ ‖u‖ ≤ r_in} ×ˢ {0}`!
  let d₁ : ℝ := (d₀ + r_in) / 2
  have hd₁_gt : d₀ < d₁ := by dsimp [d₁]; linarith
  have hd₁_lt : d₁ < r_in := by dsimp [d₁]; linarith
  let K_ann : Set Euc4 := euc2ProdToEuc4 '' ({u : Euc2 | d₁ ≤ ‖u‖ ∧ ‖u‖ ≤ r_in} ×ˢ {(0 : Euc2)})
  have hKann_cpt : IsCompact K_ann :=
    (((isCompact_closedBall (0 : Euc2) r_in).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun _ hu => mem_closedBall_zero_iff.mpr hu.2)).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hKann_inj : InjOn C.disc.extMap K_ann := by
    rintro _ ⟨⟨u, w₁⟩, ⟨hu, hw₁⟩, rfl⟩ _ ⟨⟨v, w₂⟩, ⟨hv, hw₂⟩, rfl⟩ hEq
    have hw₁0 : w₁ = 0 := hw₁; have hw₂0 : w₂ = 0 := hw₂; subst hw₁0; subst hw₂0
    rw [hCol_match u (hd₁_gt.trans_le hu.1) ((hu.2.trans hr_lt1.le).trans_lt hR₀_gt1),
      hCol_match v (hd₁_gt.trans_le hv.1) ((hv.2.trans hr_lt1.le).trans_lt hR₀_gt1)] at hEq
    have huv : u = v := hRaw_inj ⟨hd₁_gt.trans_le hu.1, (hu.2.trans hr_lt1.le).trans_lt hR₀_gt1⟩
      ⟨hd₁_gt.trans_le hv.1, (hv.2.trans hr_lt1.le).trans_lt hR₀_gt1⟩ hEq
    rw [huv]
  have hKann_bij : ∀ z ∈ K_ann, Function.Bijective (fderiv ℝ (chartAt Euc4 (C.disc.extMap z) ∘ C.disc.extMap) z) := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
    exact C.bij_fderiv (⟨u, mem_closedBall_zero_iff.mpr (hu.2.trans hr_lt1.le)⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
  obtain ⟨U_reg, hUreg_o, hKann_U, _, hUreg_bij⟩ :=
    exists_open_bij_fderiv_of_compact_l4 isOpen_univ (subset_univ _) C.disc.contMDiff_extMap.contMDiffOn hKann_bij
  obtain ⟨W_ann, _, hWann_o, hKann_W, _, hInj_W, _, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn hUreg_o hKann_cpt hKann_U C.disc.contMDiff_extMap.contMDiffOn hUreg_bij hKann_inj
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := hKann_cpt.exists_thickening_subset_open hWann_o hKann_W
  -- Separate compact `C.disc.core '' closedBall 0 d₁` from `C.disc.core '' sphere 0 r_in`!
  have hCd_cpt : IsCompact (discCoreMap4D C.disc '' Metric.closedBall (0 : Euc2) d₁) :=
    (isCompact_closedBall (0 : Euc2) d₁).image
      (C.disc.contMDiff_extMap.continuous.comp (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const)))
  have hSr_cpt : IsCompact (discCoreMap4D C.disc '' Metric.sphere (0 : Euc2) r_in) :=
    (isCompact_sphere (0 : Euc2) r_in).image
      (C.disc.contMDiff_extMap.continuous.comp (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const)))
  have hCd_disj_Sr : Disjoint (discCoreMap4D C.disc '' Metric.closedBall (0 : Euc2) d₁)
      (discCoreMap4D C.disc '' Metric.sphere (0 : Euc2) r_in) := by
    rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hvEq⟩
    have hv_norm : ‖v‖ = r_in := mem_sphere_zero_iff_norm.mp hv
    have hv_raw : discCoreMap4D C.disc v = raw v := hCol_match v (by linarith) (by linarith)
    by_cases hu0 : ‖u‖ ≤ d₀
    · exact hCore_disj_outer u hu0 ⟨v, ⟨hv_norm.ge, hv_norm.le.trans hr_lt1.le⟩, hv_raw.symm.trans hvEq⟩
    · push Not at hu0
      have hu_raw : discCoreMap4D C.disc u = raw u :=
        hCol_match u hu0 (((mem_closedBall_zero_iff.mp hu).trans (hd₁_lt.le.trans hr_lt1.le)).trans_lt hR₀_gt1)
      have huv := hRaw_inj ⟨hu0, ((mem_closedBall_zero_iff.mp hu).trans (hd₁_lt.le.trans hr_lt1.le)).trans_lt hR₀_gt1⟩
        ⟨by linarith, by linarith⟩ (hu_raw.symm.trans (hvEq.symm.trans hv_raw))
      have hvn := mem_closedBall_zero_iff.mp (huv ▸ hu); linarith
  obtain ⟨η, hη_pos, hη_sub⟩ := hCd_cpt.exists_thickening_subset_open hSr_cpt.isClosed.isOpen_compl
    (disjoint_left.mp hCd_disj_Sr)
  let O_in := Metric.thickening (η / 2) (discCoreMap4D C.disc '' Metric.closedBall (0 : Euc2) d₁)
  let O_sr := Metric.thickening (η / 2) (discCoreMap4D C.disc '' Metric.sphere (0 : Euc2) r_in)
  have hO_disj : Disjoint O_in O_sr := by
    rw [disjoint_left]; intro y hy1 hy2
    obtain ⟨x1, hx1, hd1⟩ := Metric.mem_thickening_iff.mp hy1
    obtain ⟨x2, hx2, hd2⟩ := Metric.mem_thickening_iff.mp hy2
    exact hη_sub (Metric.mem_thickening_iff.mpr ⟨x1, hx1, (dist_triangle_left x2 x1 y).trans_lt (by linarith)⟩) hx2
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_sub⟩ :=
    ((isCompact_closedBall (0 : Euc2) d₁).prod isCompact_singleton |>.image euc2ProdToEuc4CLM.continuous).exists_thickening_subset_open
      ((show IsOpen O_in from Metric.isOpen_thickening).preimage C.disc.contMDiff_extMap.continuous) (by
        rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
        exact Metric.self_subset_thickening (half_pos hη_pos) _ ⟨u, hu, rfl⟩)
  obtain ⟨ρ₃, hρ₃_pos, hρ₃_sub⟩ :=
    ((isCompact_sphere (0 : Euc2) r_in).prod isCompact_singleton |>.image euc2ProdToEuc4CLM.continuous).exists_thickening_subset_open
      ((show IsOpen O_sr from Metric.isOpen_thickening).preimage C.disc.contMDiff_extMap.continuous) (by
        rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
        exact Metric.self_subset_thickening (half_pos hη_pos) _ ⟨u, hu, rfl⟩)
  let ρ_s : ℝ := min 1 (min (ρ₁ / 2) (min (ρ₂ / 2) (ρ₃ / 2)))
  have hρs_pos : 0 < ρ_s := lt_min zero_lt_one (lt_min (half_pos hρ₁_pos) (lt_min (half_pos hρ₂_pos) (half_pos hρ₃_pos)))
  have hρs_le1 : ρ_s ≤ 1 := min_le_left _ _
  have hρs_lt1 : ρ_s < ρ₁ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hρ₁_pos)
  have hρs_lt2 : ρ_s < ρ₂ := lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (half_lt_self hρ₂_pos)
  have hρs_lt3 : ρ_s < ρ₃ := lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (half_lt_self hρ₃_pos)
  let sc : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp (((r_in • ContinuousLinearMap.id ℝ Euc2).comp euc4FstCLM).prod
      ((ρ_s • ContinuousLinearMap.id ℝ Euc2).comp euc4SndCLM))
  have hsc_apply (z : Euc4) : sc z = euc2ProdToEuc4 (r_in • (euc4ToEuc2Prod z).1, ρ_s • (euc4ToEuc2Prod z).2) := by
    simp [sc, euc4FstCLM, euc4SndCLM, euc2ProdToEuc4CLM]
  have hsc_bij : Function.Bijective sc := by
    let sc_inv : Euc4 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp (((r_in⁻¹ • ContinuousLinearMap.id ℝ Euc2).comp euc4FstCLM).prod
        ((ρ_s⁻¹ • ContinuousLinearMap.id ℝ Euc2).comp euc4SndCLM))
    refine ⟨fun x y hxy => ?_, fun y => ⟨sc_inv y, ?_⟩⟩
    · have h1 := congrArg euc4ToEuc2Prod hxy
      rw [hsc_apply, hsc_apply, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
      have ha := smul_right_injective Euc2 hr_pos.ne' (congrArg Prod.fst h1)
      have hb := smul_right_injective Euc2 hρs_pos.ne' (congrArg Prod.snd h1)
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod x, ← euc2ProdToEuc4_euc4ToEuc2Prod y, Prod.ext ha hb]
    · rw [hsc_apply]; simp [sc_inv, euc4FstCLM, euc4SndCLM, euc2ProdToEuc4CLM, smul_smul,
        mul_inv_cancel₀ hr_pos.ne', mul_inv_cancel₀ hρs_pos.ne']
  let E_in : Euc4 → M := C.disc.extMap ∘ sc
  have hEin_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_in := C.disc.contMDiff_extMap.comp sc.contDiff.contMDiff
  let mapH (p : StandardHandle) : StandardHandle :=
    (⟨r_in • p.1.1, mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg hr_pos.le]; nlinarith [mem_closedBall_zero_iff.mp p.1.2])⟩,
     ⟨ρ_s • p.2.1, mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg hρs_pos.le]; nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
  have hsc_H (p : StandardHandle) : sc (handleToEuc4 p) = handleToEuc4 (mapH p) := by
    rw [hsc_apply]; unfold handleToEuc4 mapH; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hEin_sub : E_in '' (handleToEuc4 '' (Set.univ : Set StandardHandle)) ⊆ range C.disc.framing := by
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
    exact ⟨mapH p, by change C.disc.framing (mapH p) = C.disc.extMap (sc (handleToEuc4 p)); rw [hsc_H, C.disc.extMap_eq]⟩
  have hEin_bij (p : StandardHandle) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_in (handleToEuc4 p)) ∘ E_in) (handleToEuc4 p)) := by
    have hE_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (C.disc.extMap (sc (handleToEuc4 p))) ∘ C.disc.extMap) (sc (handleToEuc4 p)) :=
      (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        C.disc.contMDiff_extMap.contMDiffAt
    have hch := ((contMDiffAt_iff_contDiffAt.mp hE_at).differentiableAt (by simp)).hasFDerivAt.comp
      (handleToEuc4 p) sc.hasFDerivAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (C.disc.extMap (sc (handleToEuc4 p))) ∘ C.disc.extMap) ∘ sc) (handleToEuc4 p))
    rw [hch.fderiv, hsc_H]; exact (C.bij_fderiv (mapH p)).comp hsc_bij
  have hdist_sc (p : StandardHandle) : dist (sc (handleToEuc4 p)) (euc2ProdToEuc4 (r_in • p.1.1, 0)) ≤ ρ_s := by
    rw [dist_eq_norm, hsc_H]; unfold handleToEuc4 mapH
    have h := norm_euc2ProdToEuc4_sub_le (r_in • p.1.1) (ρ_s • p.2.1) (r_in • p.1.1) 0
    rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg hρs_pos.le] at h
    nlinarith [mem_closedBall_zero_iff.mp p.2.2]
  have hsc_in_W (p : StandardHandle) (hd1 : d₁ ≤ r_in * ‖p.1.1‖) : sc (handleToEuc4 p) ∈ W_ann :=
    hρ₁_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (r_in • p.1.1, 0),
      ⟨(r_in • p.1.1, 0), ⟨⟨by rw [norm_smul, Real.norm_of_nonneg hr_pos.le]; exact hd1,
        by rw [norm_smul, Real.norm_of_nonneg hr_pos.le]; nlinarith [mem_closedBall_zero_iff.mp p.1.2]⟩, rfl⟩, rfl⟩,
      (hdist_sc p).trans_lt hρs_lt1⟩)
  have hBdy_inj : Injective (fun p : attachingRegion => E_in (handleToEuc4 p.1)) := fun p q hEq => by
    have h1 := hInj_W (hsc_in_W p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2, mul_one]; exact hd₁_lt.le))
      (hsc_in_W q.1 (by rw [mem_sphere_zero_iff_norm.mp q.2, mul_one]; exact hd₁_lt.le)) hEq
    exact Subtype.ext (isEmbedding_handleToEuc4.injective (hsc_bij.1 h1))
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  let b_in : FramedDiskBoundary M K_obs :=
    { map := fun p => E_in (handleToEuc4 p.1)
      isEmbedding := ((hEin_cd.continuous.comp
        (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)).isClosedEmbedding hBdy_inj).isEmbedding
      disjoint_obstacle := (C.disc.disjoint_K.mono_left hEin_sub).mono_left (by
        rintro _ ⟨p, rfl⟩; exact ⟨handleToEuc4 p.1, ⟨p.1, mem_univ _, rfl⟩, rfl⟩) }
  let disc_in : CInfFramedDisc b_in :=
    cinfFramedDisc_of_global_smooth_l4 b_in E_in hEin_cd (fun _ => rfl) (C.disc.disjoint_K.mono_left hEin_sub) hEin_bij
  have hOpen_disj : Disjoint (disc_in.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (range b_in.map) := by
    rw [disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
    have hEq : E_in (handleToEuc4 p) = E_in (handleToEuc4 q.1) := hq.symm
    by_cases hpd : r_in * ‖p.1.1‖ ≤ d₁
    · have hpO : E_in (handleToEuc4 p) ∈ O_in :=
        hρ₂_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (r_in • p.1.1, 0),
          ⟨(r_in • p.1.1, 0), ⟨mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg hr_pos.le]; exact hpd), rfl⟩, rfl⟩,
          (hdist_sc p).trans_lt hρs_lt2⟩)
      have hqO : E_in (handleToEuc4 q.1) ∈ O_sr :=
        hρ₃_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (r_in • q.1.1.1, 0),
          ⟨(r_in • q.1.1.1, 0), ⟨mem_sphere_zero_iff_norm.mpr (by rw [norm_smul, Real.norm_of_nonneg hr_pos.le, mem_sphere_zero_iff_norm.mp q.2, mul_one]), rfl⟩, rfl⟩,
          (hdist_sc q.1).trans_lt hρs_lt3⟩)
      exact disjoint_left.mp hO_disj hpO (hEq ▸ hqO)
    · have h1 := hInj_W (hsc_in_W p (le_of_not_ge hpd))
        (hsc_in_W q.1 (by rw [mem_sphere_zero_iff_norm.mp q.2, mul_one]; exact hd₁_lt.le)) hEq
      have hpq := isEmbedding_handleToEuc4.injective (hsc_bij.1 h1)
      have hlt : ‖p.1.1‖ < 1 := mem_ball_zero_iff.mp hp
      rw [hpq, mem_sphere_zero_iff_norm.mp q.2] at hlt; exact lt_irrefl _ hlt
  let C_in : SmoothCap4D b_in := ⟨disc_in, hEin_bij, hOpen_disj⟩
  refine ⟨b_in, C_in, ρ_s, hρs_pos, hρs_le1, fun z => congrArg C.disc.extMap (hsc_apply z),
    fun _ ⟨p, hp⟩ => by subst hp; exact hEin_sub ⟨handleToEuc4 p, ⟨p, mem_univ _, rfl⟩, rfl⟩,
    fun u hu1 hu2 => ?_, fun u hu1 => ?_⟩
  · change C.disc.extMap (sc (euc2ProdToEuc4 (u, 0))) = raw (r_in • u)
    rw [hsc_apply, euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
    exact hCol_match (r_in • u) (by rw [norm_smul, Real.norm_of_nonneg hr_pos.le]; exact (div_lt_iff₀ hr_pos).mp hu1 |> fun h => by linarith)
      (by rw [norm_smul, Real.norm_of_nonneg hr_pos.le]; exact (lt_div_iff₀ hr_pos).mp hu2 |> fun h => by linarith)
  · change C.disc.extMap (sc (euc2ProdToEuc4 (u, 0))) ∉ _
    rw [hsc_apply, euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
    rintro ⟨w, ⟨hw1, hw2⟩, hwEq⟩
    have hru_lt : ‖r_in • u‖ < r_in := by rw [norm_smul, Real.norm_of_nonneg hr_pos.le]; nlinarith
    by_cases hru0 : ‖r_in • u‖ ≤ d₀
    · exact hCore_disj_outer (r_in • u) hru0 ⟨w, ⟨hw1, hw2⟩, hwEq⟩
    · push Not at hru0
      rw [hCol_match (r_in • u) hru0 ((hru_lt.le.trans hr_lt1.le).trans_lt hR₀_gt1)] at hwEq
      have hEqw := hRaw_inj ⟨hru0, (hru_lt.le.trans hr_lt1.le).trans_lt hR₀_gt1⟩
        ⟨hd₀_r.trans_le hw1, hw2.trans_lt hR₀_gt1⟩ hwEq.symm
      rw [hEqw] at hru_lt; linarith

set_option maxHeartbeats 2400000 in
/-- **Smooth Inner Sub-Cap Gluing (`p1bStep2_glue_inner_smoothCap`)**:
Glues ANY modified generic inner sub-cap `C_in' : SmoothCap4D b_in` agreeing on `𝓝ˢ attachingCircle`
with `C_in` and avoiding `C.disc.core '' {w | r_in ≤ ‖w.1‖}` on `OpenD2` back into a full
`SmoothCap4D b'` preserving exact collar match, `hCol_reg`, positive-scalar normal-fiber rescaling
on `{r_in < ‖u‖}`, `P1BStep2GenericCap`, and EXACT `discSelfInterSignSum`! -/
theorem p1bStep2_glue_inner_smoothCap
    (orient : SmoothOrientation4D M)
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    {raw : Euc2 → M} {d₀ R₀ r_in ρ_s : ℝ}
    (hd₀_pos : 0 < d₀) (hd₀_r : d₀ < r_in) (hr_lt1 : r_in < 1) (hR₀_gt1 : 1 < R₀)
    (hρs_pos : 0 < ρ_s) (hρs_le1 : ρ_s ≤ 1)
    (hCol_match : ∀ u : Euc2, d₀ < ‖u‖ → ‖u‖ < R₀ → C.disc.extMap (euc2ProdToEuc4 (u, 0)) = raw u)
    (hCol_reg : ∀ u : Euc2, d₀ < ‖u‖ → ‖u‖ < R₀ →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (C.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C.disc.extMap)
        (euc2ProdToEuc4 (u, 0))))
    (hRaw_inj : InjOn raw {u : Euc2 | d₀ < ‖u‖ ∧ ‖u‖ < R₀})
    {b_in : FramedDiskBoundary M K_obs} (C_in C_in' : SmoothCap4D b_in)
    (hCin_eq : ∀ z : Euc4, C_in.disc.extMap z =
      C.disc.extMap (euc2ProdToEuc4 (r_in • (euc4ToEuc2Prod z).1, ρ_s • (euc4ToEuc2Prod z).2)))
    (hGerm : (C_in'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
      (C_in.disc.extMap ∘ complexTwoToEuc4CLE_A8))
    (hDisj_outer : ∀ u : ClosedD2, ‖u.1‖ < 1 →
      C_in'.disc.core u ∉ C.disc.core '' {w : ClosedD2 | r_in ≤ ‖w.1‖})
    (hGen_in : P1BStep2GenericCap orient C_in') :
    ∃ (b' : FramedDiskBoundary M K_obs) (C' : SmoothCap4D b') (c_norm : ℝ),
      0 < c_norm ∧
      range C'.disc.framing ⊆ range C_in'.disc.framing ∪ range C.disc.framing ∧
      range C'.disc.core = range C_in'.disc.core ∪ C.disc.core '' {w : ClosedD2 | r_in ≤ ‖w.1‖} ∧
      (∀ u : Euc2, ‖u‖ ≤ r_in → C'.disc.extMap (euc2ProdToEuc4 (u, 0)) = C_in'.disc.extMap (euc2ProdToEuc4 (r_in⁻¹ • u, 0))) ∧
      (∀ u : Euc2, r_in ≤ ‖u‖ → C'.disc.extMap (euc2ProdToEuc4 (u, 0)) = C.disc.extMap (euc2ProdToEuc4 (u, 0))) ∧
      (∀ u : Euc2, r_in < ‖u‖ → ‖u‖ < R₀ → C'.disc.extMap (euc2ProdToEuc4 (u, 0)) = raw u) ∧
      (∀ u : Euc2, r_in < ‖u‖ → ‖u‖ < R₀ →
        Function.Bijective (fderiv ℝ (chartAt Euc4 (C'.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C'.disc.extMap)
          (euc2ProdToEuc4 (u, 0)))) ∧
      (∀ u v : Euc2, r_in < ‖u‖ →
        C'.disc.extMap (euc2ProdToEuc4 (u, v)) = C.disc.extMap (euc2ProdToEuc4 (u, p1bStep2_euc2BallDiffeo 0 c_norm v))) ∧
      P1BStep2GenericCap orient C' ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C_in'.disc := by
  classical
  have hr_pos : 0 < r_in := by linarith
  -- Step 1: Extract uniform radius `δ_g > 0` where `C_in'.disc.extMap = C_in.disc.extMap` around `sphere 0 1 ×ˢ {0}`!
  let S1_4 : Set Euc4 := euc2ProdToEuc4 '' (Metric.sphere (0 : Euc2) 1 ×ˢ {(0 : Euc2)})
  have hS1_eq_att : complexTwoToEuc4CLE_A8 '' attachingCircle = S1_4 := by
    ext z; constructor
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      rw [attachingCircle_iff] at hab; rcases hab with ⟨ha1, rfl⟩
      exact ⟨(complexToEuc2CLE_A8 a, 0), ⟨mem_sphere_zero_iff_norm.mpr (by rw [complexToEuc2CLE_A8_norm]; exact ha1), rfl⟩,
        by simp [complexTwoToEuc4CLE_A8_apply]⟩
    · rintro ⟨⟨u, w⟩, ⟨hu1, hw0⟩, rfl⟩
      have hw : w = 0 := hw0; subst hw
      refine ⟨(complexToEuc2CLE_A8.symm u, 0), attachingCircle_iff.mpr ⟨by rw [complexToEuc2CLE_A8_symm_norm]; exact mem_sphere_zero_iff_norm.mp hu1, rfl⟩, ?_⟩
      simp [complexTwoToEuc4CLE_A8_apply]
  have hGerm4 : C_in'.disc.extMap =ᶠ[𝓝ˢ S1_4] C_in.disc.extMap := by
    obtain ⟨U_c, hUc_o, hAtt_Uc, hEq_Uc⟩ := mem_nhdsSet_iff_exists.mp hGerm
    refine Filter.eventually_of_mem (mem_nhdsSet_iff_exists.mpr ⟨complexTwoToEuc4CLE_A8 '' U_c,
      complexTwoToEuc4CLE_A8.toHomeomorph.isOpenMap _ hUc_o, hS1_eq_att ▸ image_mono hAtt_Uc, Subset.rfl⟩) ?_
    rintro _ ⟨q, hqU, rfl⟩; exact hEq_Uc hqU
  obtain ⟨U_g, hUg_o, hS1_Ug, hUg_eq⟩ := mem_nhdsSet_iff_exists.mp hGerm4
  have hS1_cpt : IsCompact S1_4 :=
    ((isCompact_sphere (0 : Euc2) 1).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  obtain ⟨δ_g, hδg_pos, hδg_sub⟩ := hS1_cpt.exists_thickening_subset_open hUg_o hS1_Ug
  -- Step 2: Separate compact `range C_in'.disc.core` from compact `C.disc.core '' sphere 0 1`!
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  have hCin'_cpt : IsCompact (range C_in'.disc.core) := isCompact_range C_in'.disc.core.continuous
  have hBdyC_cpt : IsCompact (discCoreMap4D C.disc '' Metric.sphere (0 : Euc2) 1) :=
    (isCompact_sphere (0 : Euc2) 1).image
      (C.disc.contMDiff_extMap.continuous.comp (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const)))
  have hCin'_disj_bdyC : Disjoint (range C_in'.disc.core) (discCoreMap4D C.disc '' Metric.sphere (0 : Euc2) 1) := by
    rw [disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨v, hv, hvEq⟩
    have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
    have hvw : C.disc.core ⟨v, mem_closedBall_zero_iff.mpr hv1.le⟩ = C_in'.disc.core u := by
      rw [← discCoreMap4D_eq_core]; exact hvEq
    by_cases hu1 : ‖u.1‖ < 1
    · exact hDisj_outer u hu1 ⟨⟨v, mem_closedBall_zero_iff.mpr hv1.le⟩, by change r_in ≤ ‖v‖; linarith, hvw⟩
    · have hueq1 : ‖u.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu1)
      have hu_in_S1 : euc2ProdToEuc4 (u.1, 0) ∈ S1_4 := ⟨(u.1, 0), ⟨mem_sphere_zero_iff_norm.mpr hueq1, rfl⟩, rfl⟩
      let q_u : StandardHandle :=
        (⟨r_in • u.1, mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hueq1, mul_one]; exact hr_lt1.le)⟩,
         ⟨0, mem_closedBall_self zero_le_one⟩)
      have hcore_u : C_in'.disc.core u = C.disc.framing q_u := by
        rw [← discCoreMap4D_eq_core, discCoreMap4D, hUg_eq (hS1_Ug hu_in_S1), hCin_eq,
          euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
        exact C.disc.extMap_eq q_u
      have hv_bdy : C.disc.core ⟨v, mem_closedBall_zero_iff.mpr hv1.le⟩ ∈ range b.map :=
        ⟨⟨(⟨v, mem_closedBall_zero_iff.mpr hv1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩), hv⟩,
          (C.disc.agrees_boundary _).symm⟩
      refine disjoint_left.mp C.open_disj_bdy ⟨q_u, ?_, hcore_u.symm⟩ (hvw.symm ▸ hv_bdy)
      change r_in • u.1 ∈ Metric.ball (0 : Euc2) 1
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr_pos.le, hueq1, mul_one]; exact hr_lt1
  obtain ⟨η_s, hηs_pos, hηs_sub⟩ := hCin'_cpt.exists_thickening_subset_open hBdyC_cpt.isClosed.isOpen_compl
    (disjoint_left.mp hCin'_disj_bdyC)
  let O_in := Metric.thickening (η_s / 2) (range C_in'.disc.core)
  let O_bdy := Metric.thickening (η_s / 2) (discCoreMap4D C.disc '' Metric.sphere (0 : Euc2) 1)
  have hO_disj : Disjoint O_in O_bdy := by
    rw [disjoint_left]; intro y hy1 hy2
    obtain ⟨x1, hx1, hd1⟩ := Metric.mem_thickening_iff.mp hy1
    obtain ⟨x2, hx2, hd2⟩ := Metric.mem_thickening_iff.mp hy2
    exact hηs_sub (Metric.mem_thickening_iff.mpr ⟨x1, hx1, (dist_triangle_left x2 x1 y).trans_lt (by linarith)⟩) hx2
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ :=
    ((isCompact_closedBall (0 : Euc2) 1).prod isCompact_singleton |>.image euc2ProdToEuc4CLM.continuous).exists_thickening_subset_open
      ((show IsOpen O_in from Metric.isOpen_thickening).preimage C_in'.disc.contMDiff_extMap.continuous) (by
        rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
        exact Metric.self_subset_thickening (half_pos hηs_pos) _ ⟨⟨u, hu⟩, (discCoreMap4D_eq_core C_in'.disc ⟨u, hu⟩).symm⟩)
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_sub⟩ :=
    ((isCompact_sphere (0 : Euc2) 1).prod isCompact_singleton |>.image euc2ProdToEuc4CLM.continuous).exists_thickening_subset_open
      ((show IsOpen O_bdy from Metric.isOpen_thickening).preimage C.disc.contMDiff_extMap.continuous) (by
        rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
        exact Metric.self_subset_thickening (half_pos hηs_pos) _ ⟨u, hu, rfl⟩)
  -- Step 3: Define the globally smooth glued map `E_gl : Euc4 → M` using `p1bStep2_euc2BallDiffeo 0 δ_n`!
  let δ_n : ℝ := min 1 (min (δ_g / 4) (min (ρ₁ / 2) (ρ₂ / 2)))
  have hδn_pos : 0 < δ_n := lt_min zero_lt_one (lt_min (by positivity) (lt_min (half_pos hρ₁_pos) (half_pos hρ₂_pos)))
  have hδn_le1 : δ_n ≤ 1 := min_le_left _ _
  have hδn_ltg : δ_n < δ_g / 2 := by have : δ_n ≤ δ_g / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have hδn_lt1 : δ_n < ρ₁ := lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (half_lt_self hρ₁_pos)
  have hδn_lt2 : δ_n < ρ₂ := lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (half_lt_self hρ₂_pos)
  let φ_n : Euc2 → Euc2 := p1bStep2_euc2BallDiffeo 0 δ_n
  have hφn_cd : ContDiff ℝ ∞ φ_n := p1bStep2_euc2BallDiffeo_contDiff 0 δ_n
  have hφn_lt (v : Euc2) : ‖φ_n v‖ < δ_n := by simpa [Metric.mem_ball, dist_eq_norm] using p1bStep2_euc2BallDiffeo_mem_ball 0 hδn_pos v
  have hφn_zero : φ_n 0 = 0 := p1bStep2_euc2BallDiffeo_zero 0 δ_n
  have hφn_inj : Injective φ_n := p1bStep2_euc2BallDiffeo_injective 0 hδn_pos
  have hφn_bij (v : Euc2) : Function.Bijective (fderiv ℝ φ_n v) := p1bStep2_euc2BallDiffeo_bijective_fderiv 0 hδn_pos v
  let c_norm : ℝ := ρ_s * δ_n
  have hcn_pos : 0 < c_norm := mul_pos hρs_pos hδn_pos
  have hρs_φn (v : Euc2) : ρ_s • φ_n v = p1bStep2_euc2BallDiffeo 0 c_norm v := by
    simp [φ_n, c_norm, p1bStep2_euc2BallDiffeo, smul_smul, mul_div_assoc]
  let E_L : Euc4 → M := fun z => C_in'.disc.extMap (euc2ProdToEuc4 (r_in⁻¹ • (euc4ToEuc2Prod z).1, φ_n (euc4ToEuc2Prod z).2))
  let E_R : Euc4 → M := fun z => C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ_s • φ_n (euc4ToEuc2Prod z).2))
  let E_gl : Euc4 → M := fun z => if ‖(euc4ToEuc2Prod z).1‖ ≤ r_in then E_L z else E_R z
  -- Overlap agreement on the open strip `|‖z₁‖ - r_in| < r_in * min (1/2) (δ_g / 2)`:
  let δ_u : ℝ := r_in * min (1 / 2) (δ_g / 2)
  have hδu_pos : 0 < δ_u := mul_pos hr_pos (lt_min (by norm_num) (half_pos hδg_pos))
  have hOverlap : ∀ z : Euc4, |‖(euc4ToEuc2Prod z).1‖ - r_in| < δ_u → E_L z = E_R z := by
    intro z hz
    set u := (euc4ToEuc2Prod z).1
    set v := (euc4ToEuc2Prod z).2
    have hu_pos : 0 < ‖u‖ := by
      have h1 : r_in - δ_u < ‖u‖ := (abs_lt.mp hz).1 |> fun h => by linarith
      have h2 : δ_u ≤ r_in / 2 := by dsimp [δ_u]; nlinarith [min_le_left (1 / 2 : ℝ) (δ_g / 2)]
      linarith
    let u1 : Euc2 := ‖u‖⁻¹ • u
    have hu1_s : u1 ∈ Metric.sphere (0 : Euc2) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    have hdist_u : ‖r_in⁻¹ • u - u1‖ < δ_g / 2 := by
      have hsub : r_in⁻¹ • u - u1 = (r_in⁻¹ - ‖u‖⁻¹) • u := by dsimp [u1]; rw [sub_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs]
      have heq : |r_in⁻¹ - ‖u‖⁻¹| * ‖u‖ = r_in⁻¹ * |‖u‖ - r_in| := by
        rw [show |r_in⁻¹ - ‖u‖⁻¹| * ‖u‖ = |r_in⁻¹ - ‖u‖⁻¹| * |‖u‖| by rw [abs_of_pos hu_pos], ← abs_mul,
          show r_in⁻¹ * |‖u‖ - r_in| = |r_in⁻¹| * |‖u‖ - r_in| by rw [abs_of_pos (inv_pos.mpr hr_pos)], ← abs_mul]
        congr 1; field_simp [hr_pos.ne', hu_pos.ne']
      rw [heq]
      have hle : δ_u ≤ r_in * (δ_g / 2) := mul_le_mul_of_nonneg_left (min_le_right _ _) hr_pos.le
      calc r_in⁻¹ * |‖u‖ - r_in| < r_in⁻¹ * δ_u := mul_lt_mul_of_pos_left hz (inv_pos.mpr hr_pos)
        _ ≤ r_in⁻¹ * (r_in * (δ_g / 2)) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hr_pos.le)
        _ = δ_g / 2 := by field_simp [hr_pos.ne']
    have hmem_Ug : euc2ProdToEuc4 (r_in⁻¹ • u, φ_n v) ∈ U_g := by
      refine hδg_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u1, 0), ⟨(u1, 0), ⟨hu1_s, rfl⟩, rfl⟩, ?_⟩)
      rw [dist_eq_norm]
      have h := norm_euc2ProdToEuc4_sub_le (r_in⁻¹ • u) (φ_n v) u1 0
      rw [sub_zero] at h; linarith [hφn_lt v]
    change C_in'.disc.extMap (euc2ProdToEuc4 (r_in⁻¹ • u, φ_n v)) = C.disc.extMap (euc2ProdToEuc4 (u, ρ_s • φ_n v))
    rw [hUg_eq hmem_Ug, hCin_eq, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
  -- Local equality of `E_gl` with `E_L` on `{‖z₁‖ < r_in + δ_u}` and `E_R` on `{r_in - δ_u < ‖z₁‖}`:
  have hEv_L (z : Euc4) (hz : ‖(euc4ToEuc2Prod z).1‖ < r_in + δ_u) : E_gl =ᶠ[𝓝 z] E_L := by
    have hO : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < r_in + δ_u} :=
      isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const
    refine Filter.eventually_of_mem (hO.mem_nhds hz) fun q hq => ?_
    change ‖(euc4ToEuc2Prod q).1‖ < r_in + δ_u at hq
    dsimp only [E_gl]; split_ifs with hle
    · rfl
    · exact (hOverlap q (abs_lt.mpr ⟨by linarith, by linarith⟩)).symm
  have hEv_R (z : Euc4) (hz : r_in - δ_u < ‖(euc4ToEuc2Prod z).1‖) : E_gl =ᶠ[𝓝 z] E_R := by
    have hO : IsOpen {q : Euc4 | r_in - δ_u < ‖(euc4ToEuc2Prod q).1‖} :=
      isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm
    refine Filter.eventually_of_mem (hO.mem_nhds hz) fun q hq => ?_
    change r_in - δ_u < ‖(euc4ToEuc2Prod q).1‖ at hq
    dsimp only [E_gl]; split_ifs with hle
    · exact hOverlap q (abs_lt.mpr ⟨by linarith, by linarith⟩)
    · rfl
  -- Smoothness & bijective fderiv of `E_L`, `E_R`, and `E_gl`:
  let ψ_L : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (r_in⁻¹ • (euc4ToEuc2Prod z).1, φ_n (euc4ToEuc2Prod z).2)
  let ψ_R : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ_s • φ_n (euc4ToEuc2Prod z).2)
  have hψL_cd : ContDiff ℝ ∞ ψ_L :=
    contDiff_euc2ProdToEuc4.comp
      (((contDiff_const (c := r_in⁻¹)).smul (contDiff_fst.comp euc4ToEuc2Prod_contDiff)).prodMk
       (hφn_cd.comp (contDiff_snd.comp euc4ToEuc2Prod_contDiff)))
  have hψR_cd : ContDiff ℝ ∞ ψ_R :=
    contDiff_euc2ProdToEuc4.comp
      ((contDiff_fst.comp euc4ToEuc2Prod_contDiff).prodMk
       ((contDiff_const (c := ρ_s)).smul (hφn_cd.comp (contDiff_snd.comp euc4ToEuc2Prod_contDiff))))
  have hEL_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_L := C_in'.disc.contMDiff_extMap.comp hψL_cd.contMDiff
  have hER_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_R := C.disc.contMDiff_extMap.comp hψR_cd.contMDiff
  have hEgl_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_gl := fun z => by
    by_cases hle : ‖(euc4ToEuc2Prod z).1‖ ≤ r_in
    · exact (hEL_cd z).congr_of_eventuallyEq (hEv_L z (by linarith))
    · exact (hER_cd z).congr_of_eventuallyEq (hEv_R z (by linarith))
  have hψL_bij (z : Euc4) : Function.Bijective (fderiv ℝ ψ_L z) := by
    let ψL_inv : Euc4 → Euc4 := fun q =>
      euc2ProdToEuc4 (r_in • (euc4ToEuc2Prod q).1, p1bStep2_euc2BallDiffeoInv 0 δ_n (euc4ToEuc2Prod q).2)
    have hleft : ∀ q, ψL_inv (ψ_L q) = q := fun q => by
      dsimp [ψL_inv, ψ_L, φ_n]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul,
        p1bStep2_euc2BallDiffeo_left_inv 0 hδn_pos, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hsub_pos : 0 < δ_n ^ 2 - ‖φ_n (euc4ToEuc2Prod z).2 - 0‖ ^ 2 := by
      have := hφn_lt (euc4ToEuc2Prod z).2; rw [sub_zero]; nlinarith [norm_nonneg (φ_n (euc4ToEuc2Prod z).2)]
    have hf2 : (euc4ToEuc2Prod (ψ_L z)).2 = φ_n (euc4ToEuc2Prod z).2 := by simp [ψ_L]
    have hinv_cd : ContDiffAt ℝ ∞ (p1bStep2_euc2BallDiffeoInv 0 δ_n) (φ_n (euc4ToEuc2Prod z).2) := by
      have h1 : ContDiffAt ℝ ∞ (fun x : Euc2 => δ_n ^ 2 - ‖x - 0‖ ^ 2) (φ_n (euc4ToEuc2Prod z).2) :=
        contDiffAt_const.sub ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt
      have hsq : ContDiffAt ℝ ∞ (fun x : Euc2 => Real.sqrt (δ_n ^ 2 - ‖x - 0‖ ^ 2)) (φ_n (euc4ToEuc2Prod z).2) :=
        ContDiffAt.comp (g := Real.sqrt) (f := fun x : Euc2 => δ_n ^ 2 - ‖x - 0‖ ^ 2)
          (φ_n (euc4ToEuc2Prod z).2) (Real.contDiffAt_sqrt hsub_pos.ne') h1
      exact (contDiffAt_const.div hsq (Real.sqrt_pos.mpr hsub_pos).ne').smul (contDiffAt_id.sub contDiffAt_const)
    have hinv_diff : DifferentiableAt ℝ ψL_inv (ψ_L z) := by
      have hfst : ContDiffAt ℝ ∞ (fun q : Euc4 => r_in • (euc4ToEuc2Prod q).1) (ψ_L z) :=
        ContDiffAt.const_smul r_in (contDiff_fst.comp euc4ToEuc2Prod_contDiff).contDiffAt
      have hsnd : ContDiffAt ℝ ∞ (fun q : Euc4 => p1bStep2_euc2BallDiffeoInv 0 δ_n (euc4ToEuc2Prod q).2) (ψ_L z) :=
        ContDiffAt.comp (g := p1bStep2_euc2BallDiffeoInv 0 δ_n) (f := fun q : Euc4 => (euc4ToEuc2Prod q).2) (ψ_L z)
          (hf2.symm ▸ hinv_cd) (contDiff_snd.comp euc4ToEuc2Prod_contDiff).contDiffAt
      exact (ContDiffAt.comp (g := euc2ProdToEuc4)
        (f := fun q : Euc4 => (r_in • (euc4ToEuc2Prod q).1, p1bStep2_euc2BallDiffeoInv 0 δ_n (euc4ToEuc2Prod q).2))
        (ψ_L z) contDiff_euc2ProdToEuc4.contDiffAt (hfst.prodMk hsnd)).differentiableAt (by simp)
    have hclm := ((hinv_diff.hasFDerivAt.comp z (hψL_cd.differentiable (by simp) z).hasFDerivAt).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (funext hleft).symm)).unique (hasFDerivAt_id z)
    have hinj : Injective (fderiv ℝ ψ_L z).toLinearMap := fun x y hxy => by
      have h1 : fderiv ℝ ψL_inv (ψ_L z) (fderiv ℝ ψ_L z x) = x := congrArg (fun L => L x) hclm
      have h2 : fderiv ℝ ψL_inv (ψ_L z) (fderiv ℝ ψ_L z y) = y := congrArg (fun L => L y) hclm
      rw [← h1, ← h2]; exact congrArg (fderiv ℝ ψL_inv (ψ_L z)) hxy
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hψR_bij (z : Euc4) : Function.Bijective (fderiv ℝ ψ_R z) := by
    let ψR_inv : Euc4 → Euc4 := fun q =>
      euc2ProdToEuc4 ((euc4ToEuc2Prod q).1, p1bStep2_euc2BallDiffeoInv 0 c_norm (euc4ToEuc2Prod q).2)
    have hψR_eq : ψ_R = fun q => euc2ProdToEuc4 ((euc4ToEuc2Prod q).1, p1bStep2_euc2BallDiffeo 0 c_norm (euc4ToEuc2Prod q).2) := by
      funext q; simp [ψ_R, hρs_φn]
    have hleft : ∀ q, ψR_inv (ψ_R q) = q := fun q => by
      rw [hψR_eq]; dsimp [ψR_inv]; rw [euc4ToEuc2Prod_euc2ProdToEuc4,
        p1bStep2_euc2BallDiffeo_left_inv 0 hcn_pos, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hsub_pos : 0 < c_norm ^ 2 - ‖p1bStep2_euc2BallDiffeo 0 c_norm (euc4ToEuc2Prod z).2 - 0‖ ^ 2 := by
      have hlt : ‖p1bStep2_euc2BallDiffeo 0 c_norm (euc4ToEuc2Prod z).2‖ < c_norm := by
        simpa [Metric.mem_ball, dist_eq_norm] using p1bStep2_euc2BallDiffeo_mem_ball 0 hcn_pos (euc4ToEuc2Prod z).2
      rw [sub_zero]; nlinarith [norm_nonneg (p1bStep2_euc2BallDiffeo 0 c_norm (euc4ToEuc2Prod z).2)]
    have hf2 : (euc4ToEuc2Prod (ψ_R z)).2 = p1bStep2_euc2BallDiffeo 0 c_norm (euc4ToEuc2Prod z).2 := by
      rw [hψR_eq]; simp
    have hinv_cd : ContDiffAt ℝ ∞ (p1bStep2_euc2BallDiffeoInv 0 c_norm) (p1bStep2_euc2BallDiffeo 0 c_norm (euc4ToEuc2Prod z).2) := by
      have h1 : ContDiffAt ℝ ∞ (fun x : Euc2 => c_norm ^ 2 - ‖x - 0‖ ^ 2) (p1bStep2_euc2BallDiffeo 0 c_norm (euc4ToEuc2Prod z).2) :=
        contDiffAt_const.sub ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt
      have hsq : ContDiffAt ℝ ∞ (fun x : Euc2 => Real.sqrt (c_norm ^ 2 - ‖x - 0‖ ^ 2)) (p1bStep2_euc2BallDiffeo 0 c_norm (euc4ToEuc2Prod z).2) :=
        ContDiffAt.comp (g := Real.sqrt) (f := fun x : Euc2 => c_norm ^ 2 - ‖x - 0‖ ^ 2)
          (p1bStep2_euc2BallDiffeo 0 c_norm (euc4ToEuc2Prod z).2) (Real.contDiffAt_sqrt hsub_pos.ne') h1
      exact (contDiffAt_const.div hsq (Real.sqrt_pos.mpr hsub_pos).ne').smul (contDiffAt_id.sub contDiffAt_const)
    have hinv_diff : DifferentiableAt ℝ ψR_inv (ψ_R z) := by
      have hfst : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).1) (ψ_R z) :=
        (contDiff_fst.comp euc4ToEuc2Prod_contDiff).contDiffAt
      have hsnd : ContDiffAt ℝ ∞ (fun q : Euc4 => p1bStep2_euc2BallDiffeoInv 0 c_norm (euc4ToEuc2Prod q).2) (ψ_R z) :=
        ContDiffAt.comp (g := p1bStep2_euc2BallDiffeoInv 0 c_norm) (f := fun q : Euc4 => (euc4ToEuc2Prod q).2) (ψ_R z)
          (hf2.symm ▸ hinv_cd) (contDiff_snd.comp euc4ToEuc2Prod_contDiff).contDiffAt
      exact (ContDiffAt.comp (g := euc2ProdToEuc4)
        (f := fun q : Euc4 => ((euc4ToEuc2Prod q).1, p1bStep2_euc2BallDiffeoInv 0 c_norm (euc4ToEuc2Prod q).2))
        (ψ_R z) contDiff_euc2ProdToEuc4.contDiffAt (hfst.prodMk hsnd)).differentiableAt (by simp)
    have hclm := ((hinv_diff.hasFDerivAt.comp z (hψR_cd.differentiable (by simp) z).hasFDerivAt).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (funext hleft).symm)).unique (hasFDerivAt_id z)
    have hinj : Injective (fderiv ℝ ψ_R z).toLinearMap := fun x y hxy => by
      have h1 : fderiv ℝ ψR_inv (ψ_R z) (fderiv ℝ ψ_R z x) = x := congrArg (fun L => L x) hclm
      have h2 : fderiv ℝ ψR_inv (ψ_R z) (fderiv ℝ ψ_R z y) = y := congrArg (fun L => L y) hclm
      rw [← h1, ← h2]; exact congrArg (fderiv ℝ ψR_inv (ψ_R z)) hxy
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hEL_bij (z : Euc4) (h : Function.Bijective
      (fderiv ℝ (chartAt Euc4 (C_in'.disc.extMap (ψ_L z)) ∘ C_in'.disc.extMap) (ψ_L z))) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_L z) ∘ E_L) z) := by
    have hE_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (C_in'.disc.extMap (ψ_L z)) ∘ C_in'.disc.extMap) (ψ_L z) :=
      (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        C_in'.disc.contMDiff_extMap.contMDiffAt
    have hch := ((contMDiffAt_iff_contDiffAt.mp hE_at).differentiableAt (by simp)).hasFDerivAt.comp
      z (hψL_cd.differentiable (by simp) z).hasFDerivAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (C_in'.disc.extMap (ψ_L z)) ∘ C_in'.disc.extMap) ∘ ψ_L) z)
    rw [hch.fderiv]; exact h.comp (hψL_bij z)
  have hER_bij (z : Euc4) (h : Function.Bijective
      (fderiv ℝ (chartAt Euc4 (C.disc.extMap (ψ_R z)) ∘ C.disc.extMap) (ψ_R z))) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_R z) ∘ E_R) z) := by
    have hE_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (C.disc.extMap (ψ_R z)) ∘ C.disc.extMap) (ψ_R z) :=
      (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        C.disc.contMDiff_extMap.contMDiffAt
    have hch := ((contMDiffAt_iff_contDiffAt.mp hE_at).differentiableAt (by simp)).hasFDerivAt.comp
      z (hψR_cd.differentiable (by simp) z).hasFDerivAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (C.disc.extMap (ψ_R z)) ∘ C.disc.extMap) ∘ ψ_R) z)
    rw [hch.fderiv]; exact h.comp (hψR_bij z)
  have hEgl_bij_H (p : StandardHandle) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_gl (handleToEuc4 p)) ∘ E_gl) (handleToEuc4 p)) := by
    by_cases hle : ‖p.1.1‖ ≤ r_in
    · have hev := hEv_L (handleToEuc4 p) (by simpa [handleToEuc4] using lt_add_of_le_of_pos hle hδu_pos)
      have hev2 : chartAt Euc4 (E_gl (handleToEuc4 p)) ∘ E_gl =ᶠ[𝓝 (handleToEuc4 p)]
          chartAt Euc4 (E_L (handleToEuc4 p)) ∘ E_L := by rw [hev.eq_of_nhds]; exact hev.fun_comp _
      rw [hev2.fderiv_eq]; refine hEL_bij (handleToEuc4 p) ?_
      let q : StandardHandle :=
        (⟨r_in⁻¹ • p.1.1, mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_le_iff₀ hr_pos, mul_one]; exact hle)⟩,
         ⟨φ_n p.2.1, mem_closedBall_zero_iff.mpr ((hφn_lt p.2.1).le.trans hδn_le1)⟩)
      have hq : ψ_L (handleToEuc4 p) = handleToEuc4 q := by simp [ψ_L, handleToEuc4, q]
      rw [hq]; exact C_in'.bij_fderiv q
    · push Not at hle
      have hev := hEv_R (handleToEuc4 p) (by simpa [handleToEuc4] using by linarith : r_in - δ_u < ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖)
      have hev2 : chartAt Euc4 (E_gl (handleToEuc4 p)) ∘ E_gl =ᶠ[𝓝 (handleToEuc4 p)]
          chartAt Euc4 (E_R (handleToEuc4 p)) ∘ E_R := by rw [hev.eq_of_nhds]; exact hev.fun_comp _
      rw [hev2.fderiv_eq]; refine hER_bij (handleToEuc4 p) ?_
      let q : StandardHandle :=
        (p.1, ⟨ρ_s • φ_n p.2.1, mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg hρs_pos.le]; nlinarith [hφn_lt p.2.1])⟩)
      have hq : ψ_R (handleToEuc4 p) = handleToEuc4 q := by simp [ψ_R, handleToEuc4, q]
      rw [hq]; exact C.bij_fderiv q
  -- Step 4: Construct `b'`, `disc'`, `C'` and check range, `open_disj_bdy`, and `P1BStep2GenericCap`!
  have hEgl_H_sub : E_gl '' (handleToEuc4 '' (Set.univ : Set StandardHandle)) ⊆
      range C_in'.disc.framing ∪ range C.disc.framing := by
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
    dsimp only [E_gl, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    split_ifs with hle
    · left
      let q : StandardHandle :=
        (⟨r_in⁻¹ • p.1.1, mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_le_iff₀ hr_pos, mul_one]; exact hle)⟩,
         ⟨φ_n p.2.1, mem_closedBall_zero_iff.mpr ((hφn_lt p.2.1).le.trans hδn_le1)⟩)
      exact ⟨q, (C_in'.disc.extMap_eq q).symm.trans (by simp [E_L, handleToEuc4, q])⟩
    · right
      let q : StandardHandle :=
        (p.1, ⟨ρ_s • φ_n p.2.1, mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg hρs_pos.le]; nlinarith [hφn_lt p.2.1])⟩)
      exact ⟨q, (C.disc.extMap_eq q).symm.trans (by simp [E_R, handleToEuc4, q])⟩
  have hEgl_disjK : Disjoint (E_gl '' (handleToEuc4 '' (Set.univ : Set StandardHandle))) K_obs :=
    (Disjoint.union_left C_in'.disc.disjoint_K C.disc.disjoint_K).mono_left hEgl_H_sub
  have hEgl_bdy_eq (p : attachingRegion) :
      E_gl (handleToEuc4 p.1) = b.map ⟨(p.1.1, ⟨ρ_s • φ_n p.1.2.1, mem_closedBall_zero_iff.mpr
        (by rw [norm_smul, Real.norm_of_nonneg hρs_pos.le]; nlinarith [hφn_lt p.1.2.1])⟩), p.2⟩ := by
    have hgt : ¬ (‖p.1.1.1‖ ≤ r_in) := by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith
    dsimp only [E_gl, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; simp only [hgt, ↓reduceIte]
    dsimp only [E_R]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    let p_att : attachingRegion := ⟨(p.1.1, ⟨ρ_s • φ_n p.1.2.1, mem_closedBall_zero_iff.mpr
      (by rw [norm_smul, Real.norm_of_nonneg hρs_pos.le]; nlinarith [hφn_lt p.1.2.1])⟩), p.2⟩
    change C.disc.extMap (handleToEuc4 p_att.1) = b.map p_att
    rw [C.disc.extMap_eq p_att.1, C.disc.agrees_boundary p_att]
  have hBdy_inj : Injective (fun p : attachingRegion => E_gl (handleToEuc4 p.1)) := fun p q hEq => by
    dsimp only at hEq
    rw [hEgl_bdy_eq p, hEgl_bdy_eq q] at hEq
    have h1 := congrArg Subtype.val (b.isEmbedding.injective hEq)
    have hp1 : p.1.1 = q.1.1 := by simpa using congrArg (fun x : StandardHandle => x.1) h1
    have hp2 : ρ_s • φ_n p.1.2.1 = ρ_s • φ_n q.1.2.1 := by simpa using congrArg (fun x : StandardHandle => x.2.1) h1
    exact Subtype.ext (Prod.ext hp1 (Subtype.ext (hφn_inj (smul_right_injective Euc2 hρs_pos.ne' hp2))))
  let b' : FramedDiskBoundary M K_obs :=
    { map := fun p => E_gl (handleToEuc4 p.1)
      isEmbedding := ((hEgl_cd.continuous.comp
        (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)).isClosedEmbedding hBdy_inj).isEmbedding
      disjoint_obstacle := hEgl_disjK.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨handleToEuc4 p.1, ⟨p.1, mem_univ _, rfl⟩, rfl⟩) }
  let disc' : CInfFramedDisc b' :=
    cinfFramedDisc_of_global_smooth_l4 b' E_gl hEgl_cd (fun _ => rfl) hEgl_disjK hEgl_bij_H
  have hOpen_disj : Disjoint (disc'.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (range b'.map) := by
    rw [disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
    have hEq : E_gl (handleToEuc4 p) = E_gl (handleToEuc4 q.1) := hq.symm
    by_cases hle : ‖p.1.1‖ ≤ r_in
    · have hp_in : E_gl (handleToEuc4 p) ∈ O_in := by
        dsimp only [E_gl, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; simp only [hle, ↓reduceIte]
        dsimp only [E_L]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        refine hρ₁_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (r_in⁻¹ • p.1.1, 0),
          ⟨(r_in⁻¹ • p.1.1, 0), ⟨mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_le_iff₀ hr_pos, mul_one]; exact hle), rfl⟩, rfl⟩, ?_⟩)
        rw [dist_eq_norm]
        have h := norm_euc2ProdToEuc4_sub_le (r_in⁻¹ • p.1.1) (φ_n p.2.1) (r_in⁻¹ • p.1.1) 0
        rw [sub_self, norm_zero, zero_add, sub_zero] at h; exact h.trans_lt ((hφn_lt p.2.1).trans hδn_lt1)
      have hq_bdy : E_gl (handleToEuc4 q.1) ∈ O_bdy := by
        have hgt : ¬ (‖q.1.1.1‖ ≤ r_in) := by rw [mem_sphere_zero_iff_norm.mp q.2]; linarith
        dsimp only [E_gl, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; simp only [hgt, ↓reduceIte]
        dsimp only [E_R]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        refine hρ₂_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (q.1.1.1, 0), ⟨(q.1.1.1, 0), ⟨q.2, rfl⟩, rfl⟩, ?_⟩)
        rw [dist_eq_norm]
        have h := norm_euc2ProdToEuc4_sub_le q.1.1.1 (ρ_s • φ_n q.1.2.1) q.1.1.1 0
        rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg hρs_pos.le] at h
        have : ρ_s * ‖φ_n q.1.2.1‖ < δ_n := by nlinarith [hφn_lt q.1.2.1]
        exact h.trans_lt (this.trans hδn_lt2)
      exact disjoint_left.mp hO_disj hp_in (hEq ▸ hq_bdy)
    · have hp_fr : E_gl (handleToEuc4 p) ∈ C.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} := by
        dsimp only [E_gl, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; simp only [hle, ↓reduceIte]
        let pC : StandardHandle := (p.1, ⟨ρ_s • φ_n p.2.1, mem_closedBall_zero_iff.mpr
          (by rw [norm_smul, Real.norm_of_nonneg hρs_pos.le]; nlinarith [hφn_lt p.2.1])⟩)
        exact ⟨pC, hp, (C.disc.extMap_eq pC).symm.trans (by simp [E_R, handleToEuc4, pC])⟩
      rw [hEgl_bdy_eq q] at hEq
      exact disjoint_left.mp C.open_disj_bdy hp_fr (hEq ▸ mem_range_self _)
  let C' : SmoothCap4D b' := ⟨disc', hEgl_bij_H, hOpen_disj⟩
  -- Core characterization on `{‖u‖ ≤ r_in}` and `{r_in ≤ ‖u‖}`:
  have hCore_L (u : Euc2) (hu : ‖u‖ ≤ r_in) :
      C'.disc.extMap (euc2ProdToEuc4 (u, 0)) = C_in'.disc.extMap (euc2ProdToEuc4 (r_in⁻¹ • u, 0)) := by
    change E_gl (euc2ProdToEuc4 (u, 0)) = _
    dsimp only [E_gl, E_L]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; simp only [hu, ↓reduceIte, hφn_zero]
  have hCore_L' (u : Euc2) (hu : ‖u‖ ≤ r_in) :
      discCoreMap4D C'.disc u = discCoreMap4D C_in'.disc (r_in⁻¹ • u) := hCore_L u hu
  have hCore_R (u : Euc2) (hu : r_in ≤ ‖u‖) :
      C'.disc.extMap (euc2ProdToEuc4 (u, 0)) = C.disc.extMap (euc2ProdToEuc4 (u, 0)) := by
    change E_gl (euc2ProdToEuc4 (u, 0)) = _
    by_cases hlt : r_in < ‖u‖
    · dsimp only [E_gl, E_R]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      simp only [not_le.mpr hlt, ↓reduceIte, hφn_zero, smul_zero]
    · have heq : ‖u‖ = r_in := le_antisymm (le_of_not_gt hlt) hu
      have h0 := hOverlap (euc2ProdToEuc4 (u, 0)) (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, heq, sub_self, abs_zero]; exact hδu_pos)
      dsimp only [E_gl]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      simp only [heq.le, ↓reduceIte]; rw [h0]; simp [E_R, hφn_zero]
  -- Every double point of `C'` lies strictly inside `ball 0 r_in`:
  have hDP_in (u v : Euc2) (hu : u ∈ ClosedD2) (hv : v ∈ ClosedD2) (hne : u ≠ v)
      (hEq : discCoreMap4D C'.disc u = discCoreMap4D C'.disc v) : ‖u‖ < r_in ∧ ‖v‖ < r_in := by
    have hnot : ∀ a b : Euc2, a ∈ ClosedD2 → b ∈ ClosedD2 → a ≠ b →
        discCoreMap4D C'.disc a = discCoreMap4D C'.disc b → r_in ≤ ‖a‖ → False := by
      intro a b ha hb hab hEqab ha_ge
      have hCa : discCoreMap4D C'.disc a = C.disc.core ⟨a, ha⟩ := by
        rw [← discCoreMap4D_eq_core]; exact hCore_R a ha_ge
      by_cases hb_lt : ‖b‖ < r_in
      · have hb1 : ‖r_in⁻¹ • b‖ < 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_lt_iff₀ hr_pos, mul_one]; exact hb_lt
        have hCb : discCoreMap4D C'.disc b = C_in'.disc.core ⟨r_in⁻¹ • b, mem_closedBall_zero_iff.mpr hb1.le⟩ := by
          rw [← discCoreMap4D_eq_core]; exact hCore_L b hb_lt.le
        exact hDisj_outer ⟨r_in⁻¹ • b, mem_closedBall_zero_iff.mpr hb1.le⟩ hb1
          ⟨⟨a, ha⟩, ha_ge, hCa.symm.trans (hEqab.trans hCb)⟩
      · push Not at hb_lt
        have hCb : discCoreMap4D C'.disc b = C.disc.core ⟨b, hb⟩ := by
          rw [← discCoreMap4D_eq_core]; exact hCore_R b hb_lt
        have ha_raw : raw a = C.disc.core ⟨a, ha⟩ := by
          rw [← discCoreMap4D_eq_core]; exact (hCol_match a (hd₀_r.trans_le ha_ge) ((mem_closedBall_zero_iff.mp ha).trans_lt hR₀_gt1)).symm
        have hb_raw : raw b = C.disc.core ⟨b, hb⟩ := by
          rw [← discCoreMap4D_eq_core]; exact (hCol_match b (hd₀_r.trans_le hb_lt) ((mem_closedBall_zero_iff.mp hb).trans_lt hR₀_gt1)).symm
        exact hab (hRaw_inj ⟨hd₀_r.trans_le ha_ge, (mem_closedBall_zero_iff.mp ha).trans_lt hR₀_gt1⟩
          ⟨hd₀_r.trans_le hb_lt, (mem_closedBall_zero_iff.mp hb).trans_lt hR₀_gt1⟩
          (ha_raw.trans (hCa.symm.trans (hEqab.trans (hCb.trans hb_raw.symm)))))
    exact ⟨lt_of_not_ge fun h => hnot u v hu hv hne hEq h, lt_of_not_ge fun h => hnot v u hv hu hne.symm hEq.symm h⟩
  -- Sign equality between `C'` at `(u, v)` and `C_in'` at `(r_in⁻¹ • u, r_in⁻¹ • v)` for `‖u‖ < r_in, ‖v‖ < r_in`:
  have hSign_eq (u v : Euc2) (hu : ‖u‖ < r_in) (hv : ‖v‖ < r_in)
      (hEq : discCoreMap4D C'.disc u = discCoreMap4D C'.disc v) :
      manifoldTransverseSign4D orient (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u v =
        manifoldTransverseSign4D orient (discCoreMap4D C_in'.disc) (discCoreMap4D C_in'.disc) (r_in⁻¹ • u) (r_in⁻¹ • v) := by
    let s : Euc2 → Euc2 := fun x => r_in⁻¹ • x
    have hEv_u : discCoreMap4D C'.disc =ᶠ[𝓝 u] discCoreMap4D C_in'.disc ∘ s :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu)) fun x hx =>
        hCore_L x (mem_ball_zero_iff.mp hx).le
    have hEv_v : discCoreMap4D C'.disc =ᶠ[𝓝 v] discCoreMap4D C_in'.disc ∘ s :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hv)) fun x hx =>
        hCore_L x (mem_ball_zero_iff.mp hx).le
    rw [p1bStep2_manifoldTransverseSign4D_congr_nhds orient hEv_u hEv_v]
    have hEq_in : (discCoreMap4D C_in'.disc ∘ s) u = (discCoreMap4D C_in'.disc ∘ s) v := by
      rw [← hEv_u.eq_of_nhds, ← hEv_v.eq_of_nhds]; exact hEq
    have hs_det : 0 < LinearMap.det (fderiv ℝ s u).toLinearMap := by
      have hfd : fderiv ℝ s u = r_in⁻¹ • ContinuousLinearMap.id ℝ Euc2 := ((hasFDerivAt_id u).const_smul r_in⁻¹).fderiv
      rw [hfd]; change 0 < LinearMap.det (r_in⁻¹ • LinearMap.id)
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one]; exact pow_pos (inv_pos.mpr hr_pos) _
    have hs_det_v : 0 < LinearMap.det (fderiv ℝ s v).toLinearMap := by
      have hfd : fderiv ℝ s v = r_in⁻¹ • ContinuousLinearMap.id ℝ Euc2 := ((hasFDerivAt_id v).const_smul r_in⁻¹).fderiv
      rw [hfd]; change 0 < LinearMap.det (r_in⁻¹ • LinearMap.id)
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one]; exact pow_pos (inv_pos.mpr hr_pos) _
    have hdiff (w : Euc2) : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D C_in'.disc w) ∘ discCoreMap4D C_in'.disc) w :=
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp w
          (C_in'.disc.contMDiff_extMap.contMDiffAt.comp w
            (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contDiffAt.contMDiffAt))).differentiableAt (by simp)
    have hEq_in' : discCoreMap4D C_in'.disc (s u) = (discCoreMap4D C_in'.disc ∘ s) v := hEq_in
    have hEq_in'' : discCoreMap4D C_in'.disc (s u) = discCoreMap4D C_in'.disc (s v) := hEq_in
    rw [manifoldTransverseSign4D_comp_diffeo_left orient (hdiff (s u)) ((hasFDerivAt_id u).const_smul r_in⁻¹).differentiableAt hs_det.ne']
    simp only [hs_det, ↓reduceIte, one_mul]
    rw [← manifoldTransverseSign4D_swap orient hEq_in',
      manifoldTransverseSign4D_comp_diffeo_left orient (hdiff (s v)) ((hasFDerivAt_id v).const_smul r_in⁻¹).differentiableAt hs_det_v.ne']
    simp only [hs_det_v, ↓reduceIte, one_mul]
    exact manifoldTransverseSign4D_swap orient hEq_in''
  -- Bijection between `orderedDPSet4D (discCoreMap4D C'.disc)` and `orderedDPSet4D (discCoreMap4D C_in'.disc)`:
  have hDP_fin_C' : (orderedDPSet4D (discCoreMap4D C'.disc)).Finite := by
    have hfin_in : (orderedDPSet4D (discCoreMap4D C_in'.disc)).Finite := by
      refine (hGen_in.dp_fin.image fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1)).subset ?_
      rintro ⟨a, b⟩ ⟨ha, hb, hab, hEq⟩
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), ⟨fun h => hab (congrArg Subtype.val h),
        by rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq⟩, rfl⟩
    refine (hfin_in.image fun p : Euc2 × Euc2 => (r_in • p.1, r_in • p.2)).subset ?_
    rintro ⟨u, v⟩ ⟨hu, hv, huv, hEq⟩
    obtain ⟨hur, hvr⟩ := hDP_in u v hu hv huv hEq
    refine ⟨(r_in⁻¹ • u, r_in⁻¹ • v), ⟨?_, ?_, fun h => huv (smul_right_injective Euc2 (inv_ne_zero hr_pos.ne') h), ?_⟩, ?_⟩
    · rw [ClosedD2, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_le_iff₀ hr_pos, mul_one]; exact hur.le
    · rw [ClosedD2, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_le_iff₀ hr_pos, mul_one]; exact hvr.le
    · rw [← hCore_L' u hur.le, ← hCore_L' v hvr.le]; exact hEq
    · simp [smul_smul, mul_inv_cancel₀ hr_pos.ne']
  have hDP_fin_in : (orderedDPSet4D (discCoreMap4D C_in'.disc)).Finite := by
    refine (hGen_in.dp_fin.image fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1)).subset ?_
    rintro ⟨a, b⟩ ⟨ha, hb, hab, hEq⟩
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), ⟨fun h => hab (congrArg Subtype.val h),
      by rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq⟩, rfl⟩
  have hSum_eq : discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C_in'.disc := by
    unfold discSelfInterSignSum selfInterSignSum4D
    rw [show (fun x => C'.disc.extMap (euc2ProdToEuc4 (x, 0))) = discCoreMap4D C'.disc from rfl,
      show (fun x => C_in'.disc.extMap (euc2ProdToEuc4 (x, 0))) = discCoreMap4D C_in'.disc from rfl]
    simp only [hDP_fin_C', hDP_fin_in, ↓reduceDIte]; congr 1
    refine Finset.sum_bij (fun p _ => (r_in⁻¹ • p.1, r_in⁻¹ • p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hu, hv, huv, hEq⟩ := hDP_fin_C'.mem_toFinset.mp hp
      obtain ⟨hur, hvr⟩ := hDP_in p.1 p.2 hu hv huv hEq
      exact hDP_fin_in.mem_toFinset.mpr ⟨by rw [ClosedD2, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_le_iff₀ hr_pos, mul_one]; exact hur.le,
        by rw [ClosedD2, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_le_iff₀ hr_pos, mul_one]; exact hvr.le,
        fun h => huv (smul_right_injective Euc2 (inv_ne_zero hr_pos.ne') h),
        by rw [← hCore_L' p.1 hur.le, ← hCore_L' p.2 hvr.le]; exact hEq⟩
    · intro p₁ _ p₂ _ hEq
      exact Prod.ext (smul_right_injective Euc2 (inv_ne_zero hr_pos.ne') (congrArg Prod.fst hEq))
        (smul_right_injective Euc2 (inv_ne_zero hr_pos.ne') (congrArg Prod.snd hEq))
    · intro q hq
      obtain ⟨ha, hb, hab, hEq⟩ := hDP_fin_in.mem_toFinset.mp hq
      have hopen := hGen_in.dp_open q.1 ha q.2 hb hab hEq
      refine ⟨(r_in • q.1, r_in • q.2), hDP_fin_C'.mem_toFinset.mpr ⟨?_, ?_, fun h => hab (smul_right_injective Euc2 hr_pos.ne' h), ?_⟩, ?_⟩
      · rw [ClosedD2, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr_pos.le]; nlinarith
      · rw [ClosedD2, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr_pos.le]; nlinarith
      · have h1 : ‖r_in • q.1‖ ≤ r_in := by rw [norm_smul, Real.norm_of_nonneg hr_pos.le]; nlinarith
        have h2 : ‖r_in • q.2‖ ≤ r_in := by rw [norm_smul, Real.norm_of_nonneg hr_pos.le]; nlinarith
        change C'.disc.extMap (euc2ProdToEuc4 (r_in • q.1, 0)) = C'.disc.extMap (euc2ProdToEuc4 (r_in • q.2, 0))
        rw [hCore_L _ h1, hCore_L _ h2, smul_smul, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul, one_smul]; exact hEq
      · simp [smul_smul, inv_mul_cancel₀ hr_pos.ne']
    · intro p hp
      obtain ⟨hu, hv, huv, hEq⟩ := hDP_fin_C'.mem_toFinset.mp hp
      obtain ⟨hur, hvr⟩ := hDP_in p.1 p.2 hu hv huv hEq
      exact hSign_eq p.1 p.2 hur hvr hEq
  -- Assemble all conclusions!
  refine ⟨b', C', c_norm, hcn_pos,
    fun _ ⟨p, hp⟩ => by subst hp; exact hEgl_H_sub ⟨handleToEuc4 p, ⟨p, mem_univ _, rfl⟩, rfl⟩,
    ?_, hCore_L, hCore_R,
    fun u hu1 hu2 => (hCore_R u hu1.le).trans (hCol_match u (hd₀_r.trans hu1) hu2),
    fun u hu1 hu2 => ?_,
    fun u v hu => by
      change E_gl (euc2ProdToEuc4 (u, v)) = _
      dsimp only [E_gl, E_R]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; simp only [not_le.mpr hu, ↓reduceIte, hρs_φn],
    ⟨fun u hu v hv hne hEq => let ⟨hur, hvr⟩ := hDP_in u v hu hv hne hEq; ⟨hur.trans hr_lt1, hvr.trans hr_lt1⟩,
      fun u hu v hv hne hEq => by
        obtain ⟨hur, hvr⟩ := hDP_in u v hu hv hne hEq
        have hEq_in : discCoreMap4D C_in'.disc (r_in⁻¹ • u) = discCoreMap4D C_in'.disc (r_in⁻¹ • v) := by
          rw [← hCore_L' u hur.le, ← hCore_L' v hvr.le]; exact hEq
        have hne_in : r_in⁻¹ • u ≠ r_in⁻¹ • v := fun h => hne (smul_right_injective Euc2 (inv_ne_zero hr_pos.ne') h)
        have htr_in := hGen_in.transverse (r_in⁻¹ • u) (by rw [ClosedD2, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_le_iff₀ hr_pos, mul_one]; exact hur.le)
          (r_in⁻¹ • v) (by rw [ClosedD2, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_le_iff₀ hr_pos, mul_one]; exact hvr.le)
          hne_in hEq_in
        have hsgn_ne := (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq_in).mpr htr_in
        rw [← hSign_eq u v hur hvr hEq] at hsgn_ne
        exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mp hsgn_ne,
      fun u hu v hv w hw h12 h13 => by
        by_contra hnot; push Not at hnot
        obtain ⟨hur, hvr⟩ := hDP_in u v hu hv hnot.1 h12
        obtain ⟨_, hwr⟩ := hDP_in u w hu hw hnot.2.1 h13
        have h12' : discCoreMap4D C_in'.disc (r_in⁻¹ • u) = discCoreMap4D C_in'.disc (r_in⁻¹ • v) := by rw [← hCore_L' u hur.le, ← hCore_L' v hvr.le]; exact h12
        have h13' : discCoreMap4D C_in'.disc (r_in⁻¹ • u) = discCoreMap4D C_in'.disc (r_in⁻¹ • w) := by rw [← hCore_L' u hur.le, ← hCore_L' w hwr.le]; exact h13
        rcases hGen_in.no_triple (r_in⁻¹ • u) (by rw [ClosedD2, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_le_iff₀ hr_pos, mul_one]; exact hur.le)
            (r_in⁻¹ • v) (by rw [ClosedD2, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_le_iff₀ hr_pos, mul_one]; exact hvr.le)
            (r_in⁻¹ • w) (by rw [ClosedD2, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_le_iff₀ hr_pos, mul_one]; exact hwr.le)
            h12' h13' with h | h | h
        · exact hnot.1 (smul_right_injective Euc2 (inv_ne_zero hr_pos.ne') h)
        · exact hnot.2.1 (smul_right_injective Euc2 (inv_ne_zero hr_pos.ne') h)
        · exact hnot.2.2 (smul_right_injective Euc2 (inv_ne_zero hr_pos.ne') h),
      (hDP_fin_C'.preimage (f := fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1))
        (fun _ _ _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))).subset
        (fun p ⟨hne, hEq⟩ => ⟨p.1.2, p.2.2, fun h => hne (Subtype.ext h), by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq⟩)⟩,
    hSum_eq⟩
  · ext y; constructor
    · rintro ⟨u, rfl⟩
      by_cases hle : ‖u.1‖ ≤ r_in
      · left
        refine ⟨⟨r_in⁻¹ • u.1, mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_le_iff₀ hr_pos, mul_one]; exact hle)⟩, ?_⟩
        rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact (hCore_L u.1 hle).symm
      · right
        refine ⟨u, le_of_not_ge hle, ?_⟩
        rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact (hCore_R u.1 (le_of_not_ge hle)).symm
    · rintro (⟨u, rfl⟩ | ⟨w, hw, rfl⟩)
      · refine ⟨⟨r_in • u.1, mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg hr_pos.le]; nlinarith [mem_closedBall_zero_iff.mp u.2])⟩, ?_⟩
        rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]
        change C'.disc.extMap (euc2ProdToEuc4 (r_in • u.1, 0)) = _
        rw [hCore_L (r_in • u.1) (by rw [norm_smul, Real.norm_of_nonneg hr_pos.le]; nlinarith [mem_closedBall_zero_iff.mp u.2]),
          smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]; rfl
      · refine ⟨w, ?_⟩
        rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hCore_R w.1 hw
  · have hev := hEv_R (euc2ProdToEuc4 (u, 0)) (by simpa using by linarith : r_in - δ_u < ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).1‖)
    have hev2 : chartAt Euc4 (E_gl (euc2ProdToEuc4 (u, 0))) ∘ E_gl =ᶠ[𝓝 (euc2ProdToEuc4 (u, 0))]
        chartAt Euc4 (E_R (euc2ProdToEuc4 (u, 0))) ∘ E_R := by rw [hev.eq_of_nhds]; exact hev.fun_comp _
    change Function.Bijective (fderiv ℝ (chartAt Euc4 (E_gl (euc2ProdToEuc4 (u, 0))) ∘ E_gl) (euc2ProdToEuc4 (u, 0)))
    rw [hev2.fderiv_eq]; refine hER_bij (euc2ProdToEuc4 (u, 0)) ?_
    have h0 : ψ_R (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by simp [ψ_R, hφn_zero]
    rw [h0]; exact hCol_reg u (hd₀_r.trans hu1) hu2

end InnerGlue

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_euc2BallDiffeo_fderiv_zero
#print axioms Poincare4DModern.Core.p1bStep2_restrict_smoothCap_inner
#print axioms Poincare4DModern.Core.p1bStep2_glue_inner_smoothCap
