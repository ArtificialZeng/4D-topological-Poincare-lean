import Poincare4DModern.Core.BKKPR17_18CapExitParent4D

/-! The actual cap exits the parent on a whole one-sided open
neighborhood, not merely on a fixed radial ray. The positive relative
radial derivative persists locally; monotonicity along the short
normalized radial segment controls every nearby outward parameter. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open scoped Manifold ContDiff RealInnerProductSpace Topology
open Poincare4DModern.DiffTop

private def exitNormalize (u : Euc2) : Euc2 := ‖u‖⁻¹ • u

private theorem exitNormalize_contAt {u : Euc2} (hu : u ≠ 0) :
    ContinuousAt exitNormalize u :=
  (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hu)).smul continuousAt_id

private theorem exitNormalize_unit {u : Euc2} (hu : u ≠ 0) :
    ‖exitNormalize u‖ = 1 := by
  rw [exitNormalize,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hu)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

private theorem exitNormalize_mul {u : Euc2} (hu : u ≠ 0) :
    ‖u‖ • exitNormalize u = u := by
  rw [exitNormalize,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu),one_smul]

/-- A scalar function fixing the unit circle and with positive radial
derivative at one point is strictly above its boundary value on the
entire nearby outward side of that point. -/
theorem exists_radial_positive_open_nhds
    {f : Euc2 → ℝ} {U : Set Euc2} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {θ : Euc2} (hθ : ‖θ‖ = 1) (hθU : θ ∈ U)
    (hSeam : ∀ u ∈ U, ‖u‖ = 1 → f u = 1)
    (hPos : 0 < fderiv ℝ f θ θ) :
    ∃ W : Set Euc2, IsOpen W ∧ θ ∈ W ∧ W ⊆ U ∧
      ∀ u ∈ W, 1 < ‖u‖ → 1 < f u := by
  have hθne : θ ≠ 0 := norm_ne_zero_iff.mp (by rw [hθ]; norm_num)
  have hNθ : exitNormalize θ = θ := by rw [exitNormalize,hθ,inv_one,one_smul]
  let P := fun u : Euc2 => fderiv ℝ f u (exitNormalize u)
  have hPcont : ContinuousAt P θ :=
    ((hf.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds hθU)).clm_apply
      (exitNormalize_contAt hθne)
  have hPθ : 0 < P θ := by simpa [P,hNθ] using hPos
  have hUg : ∀ᶠ u in 𝓝 θ, u ∈ U := hU.mem_nhds hθU
  have hPg : ∀ᶠ u in 𝓝 θ, 0 < P u := hPcont.preimage_mem_nhds (Ioi_mem_nhds hPθ)
  have hEv : {u : Euc2 | u ∈ U ∧ 0 < P u} ∈ 𝓝 θ := hUg.and hPg
  obtain ⟨ε,hε,hB⟩ := Metric.mem_nhds_iff.mp hEv
  have hNe : ∀ᶠ u in 𝓝 θ, exitNormalize u ∈ ball θ ε := by
    have h := (exitNormalize_contAt hθne).preimage_mem_nhds
      (show ball θ ε ∈ 𝓝 (exitNormalize θ) by rw [hNθ]; exact ball_mem_nhds _ hε)
    exact h
  have hBe : ∀ᶠ u in 𝓝 θ, u ∈ ball θ ε := ball_mem_nhds _ hε
  have hPair : {u : Euc2 | u ∈ ball θ ε ∧ exitNormalize u ∈ ball θ ε} ∈ 𝓝 θ :=
    hBe.and hNe
  obtain ⟨η,hη,hW⟩ := Metric.mem_nhds_iff.mp hPair
  refine ⟨ball θ η,isOpen_ball,mem_ball_self hη,
    fun u hu => (hB (hW hu).1).1,?_⟩
  intro u hu hr
  let v := exitNormalize u
  have hune : u ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hv1 : ‖v‖ = 1 := exitNormalize_unit hune
  have huv : ‖u‖ • v = u := exitNormalize_mul hune
  have hdiff : u-v = (‖u‖-1) • v := by rw [sub_smul,one_smul,huv]
  let γ := fun t : ℝ => v + t • (u-v)
  have hγcd : Continuous γ := by unfold γ; fun_prop
  have hγB (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : γ t ∈ ball θ ε := by
    have hEq : γ t = (1-t) • v + t • u := by
      dsimp [γ]; rw [smul_sub,sub_smul,one_smul]; abel
    rw [hEq]
    exact (convex_ball θ ε) (hW hu).2 (hW hu).1 (by linarith [ht.2]) ht.1 (by ring)
  have hγnorm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : exitNormalize (γ t) = v := by
    have hEq : γ t = (1 + t*(‖u‖-1)) • v := by
      dsimp [γ]; rw [hdiff,smul_smul,add_smul,one_smul]
    have hp : 0 < 1 + t*(‖u‖-1) := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hr.le)]
    rw [exitNormalize,hEq,norm_smul,Real.norm_eq_abs,abs_of_pos hp,hv1,mul_one,
      smul_smul,inv_mul_cancel₀ hp.ne',one_smul]
  have hmono : StrictMonoOn (f ∘ γ) (Icc (0:ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hf.continuousOn.comp hγcd.continuousOn (fun t ht => (hB (hγB t ht)).1)) ?_
    intro t ht
    rw [interior_Icc] at ht
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
    have hγd : HasDerivAt γ (u-v) t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const (u-v)).const_add v
    have hfd := (hf.contDiffAt (hU.mem_nhds (hB (hγB t ht')).1)).differentiableAt (by simp)
    rw [(hfd.hasFDerivAt.comp_hasDerivAt t hγd).deriv,hdiff,map_smul,smul_eq_mul]
    have hp := (hB (hγB t ht')).2
    change 0 < fderiv ℝ f (γ t) (exitNormalize (γ t)) at hp
    rw [hγnorm t ht'] at hp
    exact mul_pos (sub_pos.mpr hr) hp
  have h := hmono (show (0:ℝ) ∈ Icc 0 1 by norm_num)
    (show (1:ℝ) ∈ Icc 0 1 by norm_num) zero_lt_one
  have hvf : f v = 1 := hSeam v (hB (hW hu).2).1 hv1
  have hγ0 : γ 0 = v := by simp [γ]
  have hγ1 : γ 1 = u := by simp [γ]
  change f (γ 0) < f (γ 1) at h
  rwa [hγ0,hγ1,hvf] at h

private lemma exitNhd_normSq_deriv (T : Euc4 → Euc4) (z w : Euc4)
    (hu : ‖(euc4ToEuc2Prod z).1‖ = 1) (hT : T z = z)
    (hcd : ContDiffAt ℝ ∞ T z) :
    HasDerivAt (fun t : ℝ => ‖(euc4ToEuc2Prod (T (z+t•w))).1‖ ^ 2)
      (2 * inner ℝ (fderiv ℝ T z w) (collarRadUnit z)) 0 := by
  have hγ : HasDerivAt (fun t : ℝ => z+t•w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
  have hfd : HasFDerivAt T (fderiv ℝ T z) (z + (0 : ℝ) • w) := by
    rw [zero_smul,add_zero]
    exact (hcd.differentiableAt (by simp)).hasFDerivAt
  have hTγ : HasDerivAt (fun t : ℝ => T (z+t•w)) (fderiv ℝ T z w) 0 :=
    hfd.comp_hasDerivAt 0 hγ
  have h1d := euc4FstCLM.hasFDerivAt.comp_hasDerivAt 0 hTγ
  have h2d := h1d.inner ℝ h1d
  have hEqf : (fun t : ℝ =>
      inner ℝ ((euc4FstCLM ∘ fun s : ℝ => T (z+s•w)) t)
        ((euc4FstCLM ∘ fun s : ℝ => T (z+s•w)) t)) =
      (fun t : ℝ => ‖(euc4ToEuc2Prod (T (z+t•w))).1‖ ^ 2) :=
    funext fun _ => real_inner_self_eq_norm_sq _
  rw [hEqf] at h2d
  refine h2d.congr_deriv ?_
  simp only [Function.comp_apply,zero_smul,add_zero,hT,
    euc4FstCLM, ContinuousLinearMap.coe_mk',LinearMap.coe_mk,AddHom.coe_mk]
  have hin := inner_collarRadUnit z (fderiv ℝ T z w)
  simp only [hu,inv_one,one_smul] at hin
  have hcomm : inner ℝ (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod (fderiv ℝ T z w)).1 =
      inner ℝ (euc4ToEuc2Prod (fderiv ℝ T z w)).1 (euc4ToEuc2Prod z).1 :=
    real_inner_comm _ _
  linarith only [hin,hcomm]

private lemma exitNhd_eventually_gt_of_pos_deriv {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt f d 0) (hd : 0 < d) (h0 : f 0 = 1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 1 < f t := by
  have hmem := hf.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hd)
  filter_upwards [hmem,self_mem_nhdsWithin] with t ht ht0
  have hgt : 0 < t⁻¹ * (f t - 1) := by simpa [smul_eq_mul,h0] using ht
  have hpos : 0 < f t - 1 := by
    have h := mul_pos (show 0 < t from ht0) hgt
    rwa [← mul_assoc,mul_inv_cancel₀ (ne_of_gt ht0),one_mul] at h
  linarith

private theorem exitNhd_radial_derivative_pos
    {U : Set Euc4} {T : Euc4 → Euc4} {ρ : ℝ}
    (hU : IsOpen U) (hρ : 0 < ρ)
    (hK : {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} ⊆ U)
    (hcd : ContDiffOn ℝ ∞ T U)
    (hT : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ ρ → T z = z)
    {z : Euc4} (hz : ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ)
    (hinj : Injective (fderiv ℝ T z))
    (hin : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖(euc4ToEuc2Prod (T (z-t•collarRadUnit z))).1‖ < 1) :
    0 < inner ℝ (fderiv ℝ T z (collarRadUnit z)) (collarRadUnit z) := by
  let er := collarRadUnit z
  let v := fderiv ℝ T z er
  let d := inner ℝ v er
  have her : ‖er‖ = 1 :=
    norm_collarRadUnit (norm_ne_zero_iff.mp (by rw [hz.1]; norm_num))
  have hdne : d ≠ 0 := by
    intro hn
    have hvperp : inner ℝ v (collarRadUnit z) = 0 := hn
    have hfix : fderiv ℝ T z v = v :=
      fderiv_eq_id_on_tangent_of_eq_id_on_S1xD2 hU hρ hK hcd hT hz hvperp
    have he : v = er := hinj (hfix.trans rfl)
    have hcontr : (1:ℝ) = 0 := by
      calc (1:ℝ) = ‖er‖^2 := by rw [her]; ring
        _ = inner ℝ er er := (real_inner_self_eq_norm_sq _).symm
        _ = inner ℝ v er := by rw [he]
        _ = 0 := hn
    exact one_ne_zero hcontr
  have hcdz := hcd.contDiffAt (hU.mem_nhds (hK hz))
  have hTz := hT z hz.1 hz.2
  have hpos : 0 < d := by
    by_contra hn
    have hneg : d < 0 := lt_of_le_of_ne (le_of_not_gt hn) hdne
    have hf : HasDerivAt (fun t : ℝ => ‖(euc4ToEuc2Prod (T (z-t•er))).1‖ ^ 2) (-2*d) 0 := by
      have h := exitNhd_normSq_deriv T z (-er) hz.1 hTz hcdz
      simpa only [smul_neg,← sub_eq_add_neg,map_neg,inner_neg_left,mul_neg,neg_mul,d,v,er] using h
    have hf0 : (fun t : ℝ => ‖(euc4ToEuc2Prod (T (z-t•er))).1‖ ^ 2) 0 = 1 := by
      simp [hTz,hz.1]
    have hev := exitNhd_eventually_gt_of_pos_deriv hf (by linarith : 0 < -2*d) hf0
    obtain ⟨t,ht1,ht2⟩ := (hev.and hin).exists
    have hnon := norm_nonneg ((euc4ToEuc2Prod (T (z-t•er))).1)
    nlinarith
  exact hpos

private lemma exitNhd_seamCompact (ρ : ℝ) :
    IsCompact {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} := by
  have he :
      {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} =
      euc2ProdToEuc4 '' (sphere (0 : Euc2) 1 ×ˢ closedBall (0 : Euc2) ρ) := by
    ext z
    constructor
    · intro hz
      exact ⟨euc4ToEuc2Prod z,⟨mem_sphere_zero_iff_norm.mpr hz.1,mem_closedBall_zero_iff.mpr hz.2⟩,
        euc2ProdToEuc4_euc4ToEuc2Prod z⟩
    · rintro ⟨p,⟨hu,hv⟩,rfl⟩
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 p)).1‖ = 1 ∧
        ‖(euc4ToEuc2Prod (euc2ProdToEuc4 p)).2‖ ≤ ρ
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact ⟨mem_sphere_zero_iff_norm.mp hu,mem_closedBall_zero_iff.mp hv⟩
  rw [he]
  exact ((isCompact_sphere _ _).prod (isCompact_closedBall _ _)).image contDiff_euc2ProdToEuc4.continuous

section Ambient

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}

set_option maxHeartbeats 1000000 in
/-- At every boundary parameter, the radial extension of the actual
cap enters the interior of the same parent torus. Both native factors
are treated; no assertion that the cap germ is the chosen model chart
is made. -/
theorem SmoothCap4D.exists_parent_exitNeighborhood
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus) (side : Bool)
    {b_cap : FramedDiskBoundary M K} (D : SmoothCap4D b_cap)
    (hboundary : ∀ p : attachingRegion, b_cap.map p =
      S.torusMap j (if side then torusBasisBMap p else torusBasisAMap p))
    (hdisj : Disjoint (D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (θ : BoundaryS1) :
    ∃ W : Set Euc2, IsOpen W ∧ θ.1 ∈ W ∧
      ∀ u ∈ W, 1 < ‖u‖ → D.zeroSheetPush u ∈ S.toThickened.intSet := by
  let Kseam : Set Euc4 := {z | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧
    ‖(euc4ToEuc2Prod z).2‖ ≤ 1/2}
  let F_out : Euc4 → M := S.torusMap j ∘ capExitModel4D side
  let F_in : Euc4 → M := D.disc.extMap
  let Uout : Set Euc4 := capExitModelDom ∩
    (capExitModel4D side) ⁻¹' S.torusOpenDom j
  have hUout : IsOpen Uout :=
    (capExitModel4D_contDiffOn side).continuousOn.isOpen_inter_preimage capExitModelDom_open
      (S.isOpen_torusOpenDom j)
  have hSeamModel (z : Euc4) (hz : z ∈ Kseam) : capExitModel4D side z ∈ modelPuncturedTorus4D :=
    capExitModel4D_mem_torus side hz.1.ge (by rw [hz.1]; norm_num) (hz.2.trans (by norm_num))
  have hSeamU : Kseam ⊆ Uout := fun z hz =>
    ⟨capExitModelDom_of_band hz.1.ge (by rw [hz.1]; norm_num)
      (hz.2.trans (by norm_num)), S.torus_subset_dom j (hSeamModel z hz)⟩
  have hFout_cd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F_out Uout :=
    (S.contMDiffOn_torusMap j).comp
      ((capExitModel4D_contDiffOn side).contMDiffOn.mono inter_subset_left) (fun _ hz => hz.2)
  have hFout_bij : ∀ z ∈ Uout, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z) := by
    intro z hz
    let c := chartAt Euc4 (S.torusMap j (capExitModel4D side z))
    have hc : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ c
        (S.torusMap j (capExitModel4D side z)) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
    have hTcd : ContDiffAt ℝ ∞ (c ∘ S.torusMap j) (capExitModel4D side z) :=
      contMDiffAt_iff_contDiffAt.mp (hc.comp _ ((S.contMDiffOn_torusMap j).contMDiffAt
        ((S.isOpen_torusOpenDom j).mem_nhds hz.2)))
    have hMcd := (capExitModel4D_contDiffOn side).contDiffAt (capExitModelDom_open.mem_nhds hz.1)
    change Function.Bijective (fderiv ℝ ((c ∘ S.torusMap j) ∘ capExitModel4D side) z)
    rw [fderiv_comp z (hTcd.differentiableAt (by simp)) (hMcd.differentiableAt (by simp))]
    exact (S.bij_fderiv_torusMap j _ hz.2).comp (capExitModel4D_bijective_fderiv side hz.1)
  have hFout_inj : InjOn F_out Kseam := fun z hz w hw h =>
    capExitModel4D_injOn side (hSeamU hz).1 (hSeamU hw).1
      (S.injOn_torus j (hSeamModel z hz) (hSeamModel w hw) h)
  have hAgree (z : Euc4) (hz : z ∈ Kseam) : F_in z = F_out z := by
    let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1,
      mem_closedBall_zero_iff.mpr hz.1.le⟩,
      ⟨(euc4ToEuc2Prod z).2,mem_closedBall_zero_iff.mpr (hz.2.trans (by norm_num))⟩),
        mem_sphere_zero_iff_norm.mpr hz.1⟩
    have hp : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    rw [← hp]
    change D.disc.extMap (handleToEuc4 p.1) = S.torusMap j
      (capExitModel4D side (handleToEuc4 p.1))
    rw [D.disc.extMap_eq p.1,D.disc.agrees_boundary p,hboundary p,capExitModel4D_seam]
  obtain ⟨W,inv,hWo,hKW,hWU,hWinj,hWi,hi_cd,hi_left,hi_right⟩ :=
    exists_open_diffeo_of_compact_injOn hUout (exitNhd_seamCompact (1/2)) hSeamU
      hFout_cd hFout_bij hFout_inj
  let U : Set Euc4 := F_in ⁻¹' (F_out '' W)
  have hU : IsOpen U := hWi.preimage D.disc.contMDiff_extMap.continuous
  have hKU : Kseam ⊆ U := fun z hz => ⟨z,hKW hz,(hAgree z hz).symm⟩
  let T : Euc4 → Euc4 := inv ∘ F_in
  have hTcd : ContDiffOn ℝ ∞ T U :=
    contMDiffOn_iff_contDiffOn.mp
      (hi_cd.comp D.disc.contMDiff_extMap.contMDiffOn (fun _ hz => hz))
  have hTid (z : Euc4) (hz : z ∈ Kseam) : T z = z := by
    change inv (F_in z) = z
    rw [hAgree z hz,hi_left z (hKW hz)]
  have hT_out (z : Euc4) (hz : z ∈ U) : F_out (T z) = F_in z :=
    hi_right (F_in z) hz

  let p0 : StandardHandle := (boundaryS1ToD2 θ,⟨0,mem_closedBall_self zero_le_one⟩)
  let z0 := handleToEuc4 p0
  have hpair0 : euc4ToEuc2Prod z0 = (θ.1,0) :=
    euc4ToEuc2Prod_handleToEuc4 p0
  have hz0 : z0 ∈ Kseam := by
    change ‖(euc4ToEuc2Prod z0).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z0).2‖ ≤ 1/2
    rw [hpair0,norm_eq_one_of_boundaryS1 θ]
    simp
  have hTz0 := hTid z0 hz0
  -- The cap is regular at the actual seam point.  The identity
  -- F_out ∘ T = F_in implies injectivity of the transition derivative.
  let c := chartAt Euc4 (F_in z0)
  have hcsrc : F_in z0 ∈ c.source := mem_chart_source Euc4 _
  have hc_cd : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ c (F_in z0) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hcsrc
  have hOut_at : ContDiffAt ℝ ∞ (c ∘ F_out) (T z0) := by
    have hEq : F_out (T z0) = F_in z0 := hT_out z0 (hKU hz0)
    have hTZ : T z0 ∈ Uout := by rw [hTz0]; exact hSeamU hz0
    have hc' : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ c (F_out (T z0)) :=
      hEq.symm ▸ hc_cd
    exact contMDiffAt_iff_contDiffAt.mp
      (hc'.comp _ (hFout_cd.contMDiffAt (hUout.mem_nhds hTZ)))
  have hComp : (c ∘ F_out) ∘ T =ᶠ[𝓝 z0] c ∘ F_in := by
    filter_upwards [hU.mem_nhds (hKU hz0)] with z hz
    exact congrArg c (hT_out z hz)
  have hfd : fderiv ℝ (c ∘ F_in) z0 =
      (fderiv ℝ (c ∘ F_out) (T z0)).comp (fderiv ℝ T z0) := by
    rw [← hComp.fderiv_eq, fderiv_comp z0 (hOut_at.differentiableAt (by simp))
      ((hTcd.contDiffAt (hU.mem_nhds (hKU hz0))).differentiableAt (by simp))]
  have hinj : Injective (fderiv ℝ T z0) := by
    intro u v he
    have hD : Injective (fderiv ℝ (c ∘ F_in) z0) := (D.bij_fderiv p0).1
    apply hD
    rw [hfd]
    exact congrArg (fderiv ℝ (c ∘ F_out) (T z0)) he

  let er := collarRadUnit z0
  have her : er = z0 := by
    change collarRadUnit z0 = z0
    unfold collarRadUnit
    rw [hpair0]
    change euc2ProdToEuc4 (‖(θ : Euc2)‖⁻¹ • θ.1,0) = z0
    rw [norm_eq_one_of_boundaryS1 θ,inv_one,one_smul]
    simpa only [hpair0] using euc2ProdToEuc4_euc4ToEuc2Prod z0
  have hz0_eq : z0 = euc2ProdToEuc4 (θ.1,0) := by
    rw [← hpair0,euc2ProdToEuc4_euc4ToEuc2Prod]
  have hγplus (t : ℝ) : z0+t•er = euc2ProdToEuc4 ((1+t)•θ.1,0) := by
    rw [her,hz0_eq]
    change euc2ProdToEuc4CLM (θ.1,0) + t•euc2ProdToEuc4CLM (θ.1,0) =
      euc2ProdToEuc4CLM ((1+t)•θ.1,0)
    rw [← map_smul,← map_add]
    congr 1
    apply Prod.ext
    · simp [add_smul]
    · simp
  have hγminus (t : ℝ) : z0-t•er = euc2ProdToEuc4 ((1-t)•θ.1,0) := by
    rw [her,hz0_eq]
    change euc2ProdToEuc4CLM (θ.1,0) - t•euc2ProdToEuc4CLM (θ.1,0) =
      euc2ProdToEuc4CLM ((1-t)•θ.1,0)
    rw [← map_smul,← map_sub]
    congr 1
    apply Prod.ext
    · simp [sub_smul]
    · simp

  let O : Set Euc4 := {q | ‖(euc4ToEuc2Prod q).1‖ < 5/4 ∧
    ‖(euc4ToEuc2Prod q).2‖ < 1}
  have hO : IsOpen O :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hzO : T z0 ∈ O := by
    rw [hTz0]
    change ‖(euc4ToEuc2Prod z0).1‖ < 5/4 ∧ ‖(euc4ToEuc2Prod z0).2‖ < 1
    rw [hpair0,norm_eq_one_of_boundaryS1 θ]
    norm_num
  have hTcont := (hTcd.contDiffAt (hU.mem_nhds (hKU hz0))).continuousAt
  have huEv : ∀ᶠ q in 𝓝 z0, q ∈ U := hU.mem_nhds (hKU hz0)
  have hoEv : ∀ᶠ q in 𝓝 z0, T q ∈ O := hTcont.preimage_mem_nhds (hO.mem_nhds hzO)
  have hNear : ∀ᶠ q in 𝓝 z0, q ∈ U ∧ T q ∈ O := huEv.and hoEv
  have hmNear : ∀ᶠ t in 𝓝[>] (0 : ℝ), z0-t•er ∈ U ∧ T (z0-t•er) ∈ O := by
    have hc : ContinuousAt (fun t : ℝ => z0-t•er) 0 := by fun_prop
    have hTend : Tendsto (fun t : ℝ => z0-t•er) (𝓝 0) (𝓝 z0) := by
      simpa only [ContinuousAt,zero_smul,sub_zero] using hc
    have hv : ∀ᶠ t in 𝓝 (0:ℝ), z0-t•er ∈ U ∧ T (z0-t•er) ∈ O := hTend.eventually hNear
    exact hv.filter_mono nhdsWithin_le_nhds
  have hIn : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖(euc4ToEuc2Prod (T (z0-t•er))).1‖ < 1 := by
    have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1/2 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))
    filter_upwards [hmNear,self_mem_nhdsWithin,hsmall] with t ht ht0 ht1
    by_contra hn
    let q := T (z0-t•er)
    have hq : q ∈ O := ht.2
    have hModel := capExitModel4D_mem_torus side
      (le_of_not_gt hn) hq.1.le hq.2.le
    have hParent : F_out q ∈ S.toThickened.thickening := by
      rw [S.thickening_eq]
      exact Or.inr (mem_iUnion.mpr ⟨j,capExitModel4D side q,hModel,rfl⟩)
    have hnorm : ‖(1-t)•θ.1‖ < 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < 1-t),
        norm_eq_one_of_boundaryS1 θ,mul_one]
      linarith [show 0 < t from ht0]
    let p : StandardHandle := (⟨(1-t)•θ.1,mem_closedBall_zero_iff.mpr hnorm.le⟩,
      ⟨0,mem_closedBall_self zero_le_one⟩)
    have hcap : F_in (z0-t•er) ∈ D.disc.framing ''
        {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
      refine ⟨p,mem_ball_zero_iff.mpr hnorm,?_⟩
      rw [← D.disc.extMap_eq p]
      exact congrArg F_in (hγminus t).symm
    have he : F_out q = F_in (z0-t•er) := hT_out _ ht.1
    exact Set.disjoint_left.mp hdisj hcap (he ▸ hParent)

  have hPos := exitNhd_radial_derivative_pos hU (by norm_num : (0:ℝ) < 1/2)
    hKU hTcd (fun z hu hv => hTid z ⟨hu,hv⟩) hz0 hinj hIn
  let U₂ := zeroLocPush ⁻¹' (U ∩ T ⁻¹' O)
  let f := fun u : Euc2 => ‖(euc4ToEuc2Prod (T (zeroLocPush u))).1‖ ^ 2
  have hZeroCd : ContDiff ℝ ∞ zeroLocPush :=
    euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)
  have hU₂ : IsOpen U₂ :=
    (hTcd.continuousOn.isOpen_inter_preimage hU hO).preimage hZeroCd.continuous
  have hθU : θ.1 ∈ U₂ := by
    change zeroLocPush θ.1 ∈ U ∧ T (zeroLocPush θ.1) ∈ O
    change z0 ∈ U ∧ T z0 ∈ O
    exact ⟨hKU hz0,hzO⟩
  have hf : ContDiffOn ℝ ∞ f U₂ :=
    ((contDiff_norm_sq ℝ).comp euc4FstCLM.contDiff).contDiffOn.comp
      (hTcd.comp hZeroCd.contDiffOn (fun _ hz => hz.1)) (fun _ _ => mem_univ _)
  have hFseam (u : Euc2) (_ : u ∈ U₂) (hu : ‖u‖ = 1) : f u = 1 := by
    have hz : zeroLocPush u ∈ Kseam := by
      change ‖(euc4ToEuc2Prod (zeroLocPush u)).1‖ = 1 ∧
        ‖(euc4ToEuc2Prod (zeroLocPush u)).2‖ ≤ 1/2
      rw [zeroLocPush,euc4ToEuc2Prod_euc2ProdToEuc4]
      exact ⟨hu,by simp⟩
    change ‖(euc4ToEuc2Prod (T (zeroLocPush u))).1‖ ^ 2 = 1
    rw [hTid _ hz,zeroLocPush,euc4ToEuc2Prod_euc2ProdToEuc4,hu]
    norm_num
  have hfd : 0 < fderiv ℝ f θ.1 θ.1 := by
    have hγ : HasDerivAt (fun t : ℝ => (1+t)•θ.1) θ.1 0 := by
      simpa using (((hasDerivAt_id (0:ℝ)).const_add 1).smul_const θ.1)
    have hF := (hf.contDiffAt (hU₂.mem_nhds hθU)).differentiableAt (by simp)
    have hFγ : HasDerivAt (fun t : ℝ => f ((1+t)•θ.1)) (fderiv ℝ f θ.1 θ.1) 0 :=
      (show HasFDerivAt f (fderiv ℝ f θ.1) ((1+(0:ℝ))•θ.1) by
        simp only [add_zero,one_smul]; exact hF.hasFDerivAt).comp_hasDerivAt 0 hγ
    have hTγ := exitNhd_normSq_deriv T z0 er hz0.1 hTz0
      (hTcd.contDiffAt (hU.mem_nhds (hKU hz0)))
    have hEq : (fun t : ℝ => f ((1+t)•θ.1)) =
        (fun t : ℝ => ‖(euc4ToEuc2Prod (T (z0+t•er))).1‖ ^ 2) := by
      funext t
      change ‖(euc4ToEuc2Prod (T (euc2ProdToEuc4 ((1+t)•θ.1,0)))).1‖ ^ 2 = _
      rw [← hγplus t]
    rw [hEq] at hFγ
    rw [hFγ.unique hTγ]
    exact mul_pos (by norm_num) hPos
  obtain ⟨W₂,hW₂o,hθW,hW₂U,hFplus⟩ :=
    exists_radial_positive_open_nhds hU₂ hf (norm_eq_one_of_boundaryS1 θ) hθU hFseam hfd
  refine ⟨W₂,hW₂o,hθW,?_⟩
  intro u hu hplus
  let z := zeroLocPush u
  let q := T z
  have hzu : z ∈ U ∧ q ∈ O := hW₂U hu
  have hradSq : 1 < ‖(euc4ToEuc2Prod q).1‖ ^ 2 := hFplus u hu hplus
  have hrad : 1 < ‖(euc4ToEuc2Prod q).1‖ := by
    nlinarith [norm_nonneg (euc4ToEuc2Prod q).1]
  have hq := capExitModel4D_mem_torusInt side hrad hzu.2.1.le hzu.2.2.le
  have hInt : F_out q ∈ S.toThickened.intSet := by
    rw [S.intSet_eq]
    exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j,capExitModel4D side q,hq,rfl⟩))
  rw [hT_out z hzu.1] at hInt
  exact hInt

theorem SmoothCap4D.exists_parent_exitNeighborhoodA
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus)
    (D : SmoothCap4D (S.toThickened.basisA j))
    (hdisj : Disjoint (D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (θ : BoundaryS1) :
    ∃ W : Set Euc2, IsOpen W ∧ θ.1 ∈ W ∧
      ∀ u ∈ W, 1 < ‖u‖ → D.zeroSheetPush u ∈ S.toThickened.intSet :=
  SmoothCap4D.exists_parent_exitNeighborhood S j false D (S.basisA_eq j) hdisj θ

theorem SmoothCap4D.exists_parent_exitNeighborhoodB
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus)
    (D : SmoothCap4D (S.toThickened.basisB j))
    (hdisj : Disjoint (D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (θ : BoundaryS1) :
    ∃ W : Set Euc2, IsOpen W ∧ θ.1 ∈ W ∧
      ∀ u ∈ W, 1 < ‖u‖ → D.zeroSheetPush u ∈ S.toThickened.intSet :=
  SmoothCap4D.exists_parent_exitNeighborhood S j true D (S.basisB_eq j) hdisj θ

end Ambient

#print axioms exists_radial_positive_open_nhds
#print axioms SmoothCap4D.exists_parent_exitNeighborhoodA
#print axioms SmoothCap4D.exists_parent_exitNeighborhoodB

end Poincare4DModern.Core
