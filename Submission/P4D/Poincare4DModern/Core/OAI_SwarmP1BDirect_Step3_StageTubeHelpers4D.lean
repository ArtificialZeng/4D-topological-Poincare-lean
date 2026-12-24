import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_PinchedBridgeReg4D
import Submission.P4D.Poincare4DModern.Core.OAI_A9_IntrinsicStageGlue4D
import Submission.P4D.Poincare4DModern.Core.BKKPR13_2ModelPuncturedTorusBing4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Module 4B2a: Stage Tube, Collar Margin & Open-Map Helpers

Compact geometric helpers supporting `OAIStageToSmoothModel4D` and `OAITowerToGrope4D`:
1. **`p1bStep3_oai_stage_openTube`**: uniform product tube `U_surf ×ˢ ball 0 ρ_tube ⊆ e_r.source ∩ r.chart ⁻¹' W`.
2. **`p1bStep3_sites_exists_eta`**: computes `η ∈ (0, 1/2)` with `‖p.center‖ + 2 * p.radius < 1 - η` for all sites.
3. **`p1bStep3_contMDiff_comp_chart` & `p1bStep3_open_image_of_contMDiff_bij`**: chain rule and
   open-map theorem for smooth regular `Φ : W ⊆ complexTwoSpace → M`.
4. **`p1bStep3_pinched_hits_seamInt`**: seam-annulus realization (`1 < ‖y‖ < 2` hits `modelPuncturedTorus4DInt`).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-- Uniform open product tube around `r.sites.zeroSection` inside `e_r.source ∩ r.chart ⁻¹' W`. -/
lemma p1bStep3_oai_stage_openTube (r : FramedSurface)
    {W : Set complexTwoSpace} (hWo : IsOpen W) (hr_W : r.image ⊆ W) :
    ∃ (e_r : OpenPartialHomeomorph (r.sites.ambientSurface × ℂ) complexTwoSpace)
      (U_surf : Set r.sites.ambientSurface) (O_base : Set ℂ) (O_tor : Set twoTorus) (ρ_tube : ℝ),
      r.sites.zeroSection ⊆ e_r.source ∧
      DiffeoOn (⇑e_r) e_r.source ∧
      (⇑e_r = r.chart) ∧
      IsOpen U_surf ∧ r.sites.surface ⊆ U_surf ∧ 0 < ρ_tube ∧
      U_surf ×ˢ ball (0 : ℂ) ρ_tube ⊆ e_r.source ∩ r.chart ⁻¹' W ∧
      IsOpen O_base ∧ r.sites.puncturedDisk ⊆ O_base ∧ O_base ⊆ r.sites.planeChartSource ∧
      r.sites.planeInclusion '' O_base ⊆ U_surf ∧
      IsOpen O_tor ∧ puncturedTorus ⊆ O_tor ∧ O_tor ⊆ torusChartSource ∧
      (∀ p ∈ r.sites.sites, r.sites.torusInclusion p '' O_tor ⊆ U_surf) := by
  classical
  let C := r.sites
  obtain ⟨e_r, hzero_src, he_dif, he_eq⟩ := r.diffeoOn.extends_to_partialHomeomorph C.isCompact_zeroSection
  let S_open : Set (C.ambientSurface × ℂ) := e_r.source ∩ e_r ⁻¹' W
  have hS_open : IsOpen S_open := e_r.continuousOn.isOpen_inter_preimage e_r.open_source hWo
  have hS_sub : C.surface ×ˢ ({(0 : ℂ)} : Set ℂ) ⊆ S_open := by
    rintro ⟨a, w⟩ ⟨ha, hw⟩
    have hw0 : w = 0 := hw; subst hw0
    have hmem : (a, (0 : ℂ)) ∈ C.zeroSection := ⟨ha, rfl⟩
    refine ⟨hzero_src hmem, ?_⟩
    rw [mem_preimage, congrFun he_eq _]
    exact hr_W (by rw [r.image_eq]; exact mem_image_of_mem _ hmem)
  obtain ⟨U_surf, V_norm, hU_open, hV_open, hU_sub, hV_sub, hprod_sub⟩ :=
    generalized_tube_lemma C.isCompact_surface isCompact_singleton hS_open hS_sub
  obtain ⟨ρ_tube, hρ_pos, hball_V⟩ := Metric.isOpen_iff.mp hV_open (0 : ℂ) (hV_sub rfl)
  let O_base : Set ℂ := C.planeChartSource ∩ C.planeInclusion ⁻¹' U_surf
  have hOb_open : IsOpen O_base :=
    C.diffeoOn_planeInclusion.cont.isOpen_inter_preimage C.open_planeChartSource hU_open
  have hOb_sub_surf : C.planeInclusion '' O_base ⊆ U_surf := by
    rintro _ ⟨z, ⟨_, hzU⟩, rfl⟩; exact hzU
  have hOb_pd : C.puncturedDisk ⊆ O_base := fun z hz =>
    ⟨C.puncturedDisk_subset_chart hz, hU_sub (C.plane_mem_surface hz)⟩
  let _instF : Fintype C.sites := C.finite.fintype
  let O_tor : Set twoTorus := torusChartSource ∩ ⋂ p : C.sites, C.torusInclusion p.1 ⁻¹' U_surf
  have hOt_open : IsOpen O_tor := by
    have h1 : IsOpen (torusChartSource ∩ ⋂ p : C.sites, (torusChartSource ∩ C.torusInclusion p.1 ⁻¹' U_surf)) :=
      open_torusChartSource.inter (isOpen_iInter_of_finite fun p =>
        (C.diffeoOn_torusInclusion p.2).cont.isOpen_inter_preimage open_torusChartSource hU_open)
    have hEq2 : O_tor = torusChartSource ∩ ⋂ p : C.sites, (torusChartSource ∩ C.torusInclusion p.1 ⁻¹' U_surf) := by
      ext t; simp only [O_tor, mem_inter_iff, mem_iInter]
      exact ⟨fun ⟨ht, hAll⟩ => ⟨ht, fun p => ⟨ht, hAll p⟩⟩, fun ⟨ht, hAll⟩ => ⟨ht, fun p => (hAll p).2⟩⟩
    rw [hEq2]; exact h1
  have hOt_pt : puncturedTorus ⊆ O_tor := fun t ht =>
    ⟨puncturedTorus_subset_chart ht, mem_iInter.mpr fun p => hU_sub (C.torus_mem_surface p.2 t ht)⟩
  have hOt_surf : ∀ p ∈ C.sites, C.torusInclusion p '' O_tor ⊆ U_surf := by
    rintro p hp _ ⟨t, ⟨_, hAll⟩, rfl⟩
    exact mem_iInter.mp hAll ⟨p, hp⟩
  refine ⟨e_r, U_surf, O_base, O_tor, ρ_tube, hzero_src, he_dif, he_eq,
    hU_open, hU_sub, hρ_pos, ?_, hOb_open, hOb_pd, inter_subset_left, hOb_sub_surf,
    hOt_open, hOt_pt, inter_subset_left, hOt_surf⟩
  intro x hx
  have hxS := hprod_sub ⟨hx.1, hball_V hx.2⟩
  exact ⟨hxS.1, by rw [mem_preimage, ← congrFun he_eq x]; exact hxS.2⟩

/-- Every OAI `HandleSites` admits `η ∈ (0, 1/2)` such that EVERY site `p ∈ C.sites` satisfies
`‖p.center‖ + 2 * p.radius < 1 - η` (hence `p.doubleDisk ⊆ ball 0 (1 - η)`). -/
lemma p1bStep3_sites_exists_eta (C : HandleSites) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧
      ∀ p ∈ C.sites, ‖p.center‖ + 2 * p.radius < 1 - η := by
  classical
  have hbd : ∀ p ∈ C.sites, ‖p.center‖ + 2 * p.radius < 1 := by
    intro p hp
    have hpr : 0 < p.radius := p.radius_pos
    by_cases hc : p.center = 0
    · have hmem : p.parametrize (2 : ℂ) ∈ p.doubleDisk := p.parametrize_mem_doubleDisk (by norm_num)
      have hlt : ‖p.parametrize (2 : ℂ)‖ < 1 := mem_ball_zero_iff.mp (C.contained p hp hmem)
      rw [ScaledDisk.parametrize, hc, zero_add, norm_smul, Real.norm_of_nonneg hpr.le] at hlt
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2] at hlt; rw [hc, norm_zero, zero_add]; linarith
    · let u : ℂ := ((2 / ‖p.center‖ : ℝ) : ℂ) * p.center
      have hu : ‖u‖ = 2 := by
        dsimp only [u]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hc)]
      have hmem : p.parametrize u ∈ p.doubleDisk := p.parametrize_mem_doubleDisk hu.le
      have hlt : ‖p.parametrize u‖ < 1 := mem_ball_zero_iff.mp (C.contained p hp hmem)
      have hpar : p.parametrize u = ((1 + (2 * p.radius) / ‖p.center‖ : ℝ) : ℂ) * p.center := by
        dsimp only [ScaledDisk.parametrize, u]; rw [Complex.real_smul]; push_cast; ring
      rw [hpar, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hlt
      have hmul : (1 + 2 * p.radius / ‖p.center‖) * ‖p.center‖ = ‖p.center‖ + 2 * p.radius := by
        field_simp [norm_ne_zero_iff.mpr hc]
      linarith
  let _instF : Fintype C.sites := C.finite.fintype
  let gaps : Finset ℝ := insert (1 / 2 : ℝ) (Finset.univ.image fun p : C.sites => 1 - (‖p.1.center‖ + 2 * p.1.radius))
  have hne : gaps.Nonempty := Finset.insert_nonempty _ _
  let η := (gaps.min' hne) / 2
  have hmin_pos : 0 < gaps.min' hne := by
    rw [Finset.lt_min'_iff]; intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · norm_num
    · rcases Finset.mem_image.mp hx' with ⟨p, -, rfl⟩; linarith [hbd p.1 p.2]
  have hmin_le : gaps.min' hne ≤ 1 / 2 := Finset.min'_le gaps _ (Finset.mem_insert_self _ _)
  refine ⟨η, half_pos hmin_pos, by dsimp [η]; linarith, fun p hp => ?_⟩
  have hle : gaps.min' hne ≤ 1 - (‖p.center‖ + 2 * p.radius) :=
    Finset.min'_le gaps _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_univ _, rfl⟩))
  dsimp only [η]; linarith

/-- Chain rule for `Φ ∘ g : Euc4 → M` where `Φ : W ⊆ complexTwoSpace → M` is smooth and regular. -/
lemma p1bStep3_contMDiff_comp_chart
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {Φ : complexTwoSpace → M} {W : Set complexTwoSpace} (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    {g : Euc4 → complexTwoSpace} {z₀ : Euc4}
    (hg_cd : ContDiffAt ℝ ∞ g z₀) (hg_bij : Function.Bijective (fderiv ℝ g z₀)) (hg_W : g z₀ ∈ W) :
    ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ ∘ g) z₀ ∧
    Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ (g z₀)) ∘ (Φ ∘ g)) z₀) := by
  have hΦ_at : ContMDiffAt (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ (g z₀) :=
    hΦ_cd.contMDiffAt (hWo.mem_nhds hg_W)
  refine ⟨hΦ_at.comp z₀ hg_cd.contMDiffAt, ?_⟩
  have hchart_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (Φ (g z₀))) (Φ (g z₀)) :=
    (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Φ (g z₀))).contMDiffAt
      ((chartAt Euc4 (Φ (g z₀))).open_source.mem_nhds (mem_chart_source _ _))
  have h1 : DifferentiableAt ℝ (chartAt Euc4 (Φ (g z₀)) ∘ Φ) (g z₀) :=
    ((hchart_at.comp (g z₀) hΦ_at).mdifferentiableAt (by simp)).differentiableAt
  have h2 : DifferentiableAt ℝ g z₀ := hg_cd.differentiableAt (by simp)
  change Function.Bijective (fderiv ℝ ((chartAt Euc4 (Φ (g z₀)) ∘ Φ) ∘ g) z₀)
  rw [fderiv_comp z₀ h1 h2]
  exact (hΦ_bij (g z₀) hg_W).comp hg_bij

/-- Any smooth regular map `Φ : W ⊆ complexTwoSpace → M` maps open subsets of `W` to open sets in `M`. -/
lemma p1bStep3_open_image_of_contMDiff_bij
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {Φ : complexTwoSpace → M} {W : Set complexTwoSpace} (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    {U : Set complexTwoSpace} (hUo : IsOpen U) (hUW : U ⊆ W) :
    IsOpen (Φ '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨y, hyU, rfl⟩
  have hyW : y ∈ W := hUW hyU
  have hΦ_at : ContMDiffAt (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ y :=
    hΦ_cd.contMDiffAt (hWo.mem_nhds hyW)
  let c := chartAt Euc4 (Φ y)
  have hc_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c (Φ y) :=
    (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Φ y)).contMDiffAt (c.open_source.mem_nhds (mem_chart_source _ _))
  have hcomp_cd : ContDiffAt ℝ ∞ (c ∘ Φ) y := contMDiffAt_iff_contDiffAt.mp (hc_at.comp y hΦ_at)
  let L_equiv : complexTwoSpace ≃L[ℝ] Euc4 :=
    ContinuousLinearEquiv.ofBijective (fderiv ℝ (c ∘ Φ) y)
      (LinearMap.ker_eq_bot.mpr (hΦ_bij y hyW).1) (LinearMap.range_eq_top.mpr (hΦ_bij y hyW).2)
  have hsf : HasStrictFDerivAt (c ∘ Φ) (L_equiv : complexTwoSpace →L[ℝ] Euc4) y :=
    hcomp_cd.hasStrictFDerivAt_fderiv (by simp)
  let ph := hsf.toOpenPartialHomeomorph (c ∘ Φ)
  have hy_src : y ∈ ph.source := hsf.mem_toOpenPartialHomeomorph_source
  let U' : Set complexTwoSpace := U ∩ (W ∩ Φ ⁻¹' c.source) ∩ ph.source
  have hU'_open : IsOpen U' :=
    (hUo.inter (hΦ_cd.continuousOn.isOpen_inter_preimage hWo c.open_source)).inter ph.open_source
  have hy_U' : y ∈ U' := ⟨⟨hyU, hyW, mem_chart_source Euc4 (Φ y)⟩, hy_src⟩
  have himg_open : IsOpen (ph '' U') := ph.isOpen_image_of_subset_source hU'_open inter_subset_right
  have hc_img_open : IsOpen (c.source ∩ c ⁻¹' (ph '' U')) :=
    c.continuousOn.isOpen_inter_preimage c.open_source himg_open
  refine Filter.mem_of_superset (hc_img_open.mem_nhds ⟨mem_chart_source Euc4 (Φ y), ⟨y, hy_U', rfl⟩⟩) ?_
  rintro m ⟨hm_src, q, hqU', hq_eq⟩
  exact ⟨q, hqU'.1.1, (c.injOn hm_src hqU'.1.2.2 hq_eq.symm).symm⟩

/-- Pointwise seam-annulus realization: for `1 < ‖y‖ < 2` and `‖v‖ < 1`, `diskInTorus y` lies in the
right half-circle where `circlePinchMap lam = id`, so `p1bStep3_oaiTorusPinchedMapSigned` hits
`(diskInTorus y, ⟨ρ * v 0, sgn * (ρ * v 1)⟩)` at a point of `modelPuncturedTorus4DInt`! -/
lemma p1bStep3_pinched_hits_seamInt {lam ρ sgn : ℝ} {y : ℂ} (hy1 : 1 < ‖y‖) (hy2 : ‖y‖ < 2)
    {v : Euc 2} (hv : ‖v‖ < 1) :
    ∃ z ∈ modelPuncturedTorus4DInt,
      p1bStep3_oaiTorusPinchedMapSigned lam ρ sgn z =
        (diskInTorus y, ⟨ρ * v 0, sgn * (ρ * v 1)⟩) := by
  let q : Euc 2 := (1 / 4 : ℝ) • euc2ToComplex_A9.symm y
  have hq_norm : ‖q‖ = ‖y‖ / 4 := by
    dsimp only [q]; rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
      LinearIsometryEquiv.norm_map]; ring
  have hq_lt1 : ‖q‖ < 1 := by linarith
  have hq0_le : |q 0| ≤ 1 / 2 := by
    have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0); linarith
  have hq1_le : |q 1| ≤ 1 / 2 := by
    have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1); linarith
  let sp := chordPairA3 q hq_lt1
  have hsp_int : sp ∈ torusPuncturedInt2D := by
    change (1 / 16 : ℝ) < ‖chordS1 (q 0) - torusBaseE0‖ ^ 2 + ‖chordS1 (q 1) - torusBaseE0‖ ^ 2
    rw [norm_sq_chordS1_sub_e0 (by linarith), norm_sq_chordS1_sub_e0 (by linarith)]
    have hqn : (q 0) ^ 2 + (q 1) ^ 2 = ‖q‖ ^ 2 := (euc2_norm_sq_expand q).symm
    rw [hqn, hq_norm]; nlinarith
  have hsp1_nonneg : 0 ≤ sp.1.1 0 := by
    change 0 ≤ 1 - (q 0) ^ 2 / 2
    have : (q 0) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by rw [← sq_abs (q 0)]; nlinarith [abs_nonneg (q 0)]
    nlinarith
  have hsp2_nonneg : 0 ≤ sp.2.1 0 := by
    change 0 ≤ 1 - (q 1) ^ 2 / 2
    have : (q 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by rw [← sq_abs (q 1)]; nlinarith [abs_nonneg (q 1)]
    nlinarith
  refine ⟨torusThickMap sp.1.1 sp.2.1 v, ⟨(sp, ⟨v, mem_closedBall_zero_iff.mpr hv.le⟩),
    ⟨hsp_int, mem_ball_zero_iff.mpr hv⟩, rfl⟩, ?_⟩
  have hθ : ‖sp.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp sp.1.2
  have hφ : ‖sp.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp sp.2.2
  unfold p1bStep3_oaiTorusPinchedMapSigned
  rw [p1bStep3_oaiTorusPinchedMap_torusThickMap hθ hφ hv.le]
  have hbr := oaiTorusBridge_A9_diskInTorus (z := y) hy2.le
  refine Prod.ext (Prod.ext ?_ ?_) (Complex.ext (by simp [p1bStep3_normalSign, euc2ToComplex_A9])
    (by simp [p1bStep3_normalSign, euc2ToComplex_A9]))
  · apply oaiCircleBridge_A9_bijective.1
    rw [p1bStep3_oaiCircleBridge_apply_pinchBridge]
    apply unitCircleEquivBoundaryS1_A9.injective
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
    apply Subtype.ext; dsimp only
    rw [circlePinchMap_eq_id_of_nonneg hsp1_nonneg]
    exact (congrArg (fun x : BoundaryS1 × BoundaryS1 => x.1.1) hbr).symm
  · apply oaiCircleBridge_A9_bijective.1
    rw [p1bStep3_oaiCircleBridge_apply_pinchBridge]
    apply unitCircleEquivBoundaryS1_A9.injective
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
    apply Subtype.ext; dsimp only
    rw [circlePinchMap_eq_id_of_nonneg hsp2_nonneg]
    exact (congrArg (fun x : BoundaryS1 × BoundaryS1 => x.2.1) hbr).symm

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_oai_stage_openTube
#print axioms Poincare4DModern.Core.p1bStep3_sites_exists_eta
#print axioms Poincare4DModern.Core.p1bStep3_open_image_of_contMDiff_bij
#print axioms Poincare4DModern.Core.p1bStep3_pinched_hits_seamInt
