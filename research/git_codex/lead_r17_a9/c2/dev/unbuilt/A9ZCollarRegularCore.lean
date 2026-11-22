import A9ZCollarSeam
import A9XCoreImmersion5
import A9XDiskRegular6
import A9XPolarSource4
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option linter.style.haveILetI false
open Set Metric Topology Filter
open scoped ContDiff Manifold

namespace Poincare4D.A9Y
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount)
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center outerRadius)
open SmoothStageLead (eArg)
open ThreeStageSmoothAtlas (expI jSide jTau jPolar jPolarC jDisk jDiskInv jPolarOK
  jPar jSrc diskSource blockSrc cdisk cdisk_eq_diskChart jPolarC_OK jPolarC_rho_lt
  jPolarC_of_neg contDiff_jDisk jDiskInv_jDisk cda_jDiskInv jDisk_mem_dom)
open A9X

namespace CollarPortParams
variable {Q : LevelTree} {S : SmoothStage Q 2} {a : PortIndex Q 1} (P : CollarPortParams S a)

/-! ### Polar-chart transfer helper: regularity + off-boundary from any Euclidean chart -/

theorem regular_and_off_via_polar
    {u₀ τ₀ : ℝ} (hu₀ : 0 < u₀)
    (φ : letI := S.charts; PartialDiffeomorph 𝓘(ℝ, FourSpace) (𝓡∂ 4) FourSpace (Stage Q 2) ∞)
    (G : ℝ × ℝ → FourSpace) (hGmem : G (u₀, τ₀) ∈ φ.source)
    (hev : ∀ᶠ p in 𝓝 (u₀, τ₀), (P.collarCore (polarCoreSource P.r 0 (2 * Real.pi) p)).val = φ (G p))
    (hGcd : ContDiffAt ℝ ∞ G (u₀, τ₀)) (hGinj : Function.Injective (fderiv ℝ G (u₀, τ₀))) :
    letI := S.charts
    let z := polarCoreSource P.r 0 (2 * Real.pi) (u₀, τ₀)
    ContMDiffAt 𝓘(ℝ, Plane) (𝓡∂ 4) ∞ (fun w => (P.collarCore w).val) z ∧
      Function.Injective (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 4) (fun w => (P.collarCore w).val) z) ∧
      (P.collarCore z).val ∉ physicalBoundary Q 2 := by
  letI := S.charts; letI := S.manifold
  set pol := polarCoreSource P.r 0 (2 * Real.pi); set z := pol (u₀, τ₀)
  have hpol := polarCoreSource_regular P.r 0 (2 * Real.pi) P.r_pos (by positivity) (u₀, τ₀) hu₀
  let eL := (LinearEquiv.ofBijective (fderiv ℝ pol (u₀, τ₀)).toLinearMap hpol.2).toContinuousLinearEquiv
  have hfd : HasFDerivAt pol (eL : ℝ × ℝ →L[ℝ] Plane) (u₀, τ₀) := (hpol.1.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hpol.1.toOpenPartialHomeomorph pol hfd hn
  have hz_tgt : z ∈ e.target := hpol.1.image_mem_toOpenPartialHomeomorph_target hfd hn
  have he_inv : e.symm z = (u₀, τ₀) := hpol.1.localInverse_apply_image hfd hn
  have he_cd : ContDiffAt ℝ ∞ e.symm z := hpol.1.to_localInverse hfd hn
  have he_bij : Function.Injective (fderiv ℝ e.symm z) := by
    have hid : pol ∘ e.symm =ᶠ[𝓝 z] id := by
      filter_upwards [e.open_target.mem_nhds hz_tgt] with w hw; exact e.right_inv hw
    have h1 : fderiv ℝ (pol ∘ e.symm) z = ContinuousLinearMap.id ℝ Plane := by rw [hid.fderiv_eq, fderiv_id]
    have hcomp := fderiv_comp z (he_inv.symm ▸ (hpol.1.differentiableAt (by simp))) (he_cd.differentiableAt (by simp))
    rw [h1] at hcomp
    intro v₁ v₂ hv
    have e1 := congrArg (fun D : Plane →L[ℝ] Plane => D v₁) hcomp
    have e2 := congrArg (fun D : Plane →L[ℝ] Plane => D v₂) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at e1 e2
    exact e1.trans ((congrArg _ hv).trans e2.symm)
  have hGsymm_cd : ContDiffAt ℝ ∞ (G ∘ e.symm) z := (he_inv.symm ▸ hGcd).comp z he_cd
  have hGsymm_inj : Function.Injective (fderiv ℝ (G ∘ e.symm) z) := by
    rw [fderiv_comp z (he_inv.symm ▸ hGcd.differentiableAt (by simp)) (he_cd.differentiableAt (by simp)), he_inv]
    exact hGinj.comp he_bij
  have hEq : (fun w => (P.collarCore w).val) =ᶠ[𝓝 z] φ ∘ (G ∘ e.symm) := by
    have ht : Tendsto e.symm (𝓝 z) (𝓝 (u₀, τ₀)) := he_inv ▸ he_cd.continuousAt
    filter_upwards [e.open_target.mem_nhds hz_tgt, ht.eventually hev] with w hw hwe
    change (P.collarCore w).val = φ (G (e.symm w))
    have hpol_eq : pol (e.symm w) = w := e.right_inv hw
    rwa [hpol_eq] at hwe
  have hΦ := φ.isLocalDiffeomorphAt 𝓘(ℝ, FourSpace) (𝓡∂ 4) ∞ (he_inv.symm ▸ hGmem)
  have hGM : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, FourSpace) ∞ (G ∘ e.symm) z := contMDiffAt_iff_contDiffAt.mpr hGsymm_cd
  refine ⟨(hΦ.contMDiffAt.comp z hGM).congr_of_eventuallyEq hEq, ?_, ?_⟩
  · rw [hEq.mfderiv_eq, mfderiv_comp z (hΦ.mdifferentiableAt (by simp)) (hGM.mdifferentiableAt (by simp))]
    have hGi : Function.Injective (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, FourSpace) (G ∘ e.symm) z) := by rwa [mfderiv_eq_fderiv]
    exact (tangentSpaceCast (𝓡∂ 4) ((φ ∘ (G ∘ e.symm)) z) (P.collarCore z).val).injective.comp
      ((hΦ.isInvertible_mfderiv (by simp)).injective.comp hGi)
  · have hmem : (P.collarCore z).val ∈ φ.target := by rw [hev.self_of_nhds]; exact φ.map_source hGmem
    exact Row34R3.not_physicalBoundary_of_euclideanChart S φ.toOpenPartialHomeomorph hmem

theorem polar_norm_phase {u τ : ℝ} (hu : 0 < u) :
    ‖polarCoreSource P.r 0 (2 * Real.pi) (u, τ)‖ = P.r / u ∧
    polarCoreSource P.r 0 (2 * Real.pi) (u, τ) = (P.r / u) • eArg τ := by
  have hpos : 0 < P.r / u := div_pos P.r_pos hu
  have heq : polarCoreSource P.r 0 (2 * Real.pi) (u, τ) = (P.r / u) • eArg τ := by
    unfold polarCoreSource eArg; simp
  refine ⟨?_, heq⟩
  rw [heq]; change ‖(P.r / u) • (Circle.exp _ : ℂ)‖ = _
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hpos.le]

/-! ### Case 1: Seam annulus `r - ε_seam < ‖z‖ < r + D₀` -/

theorem regular_on_seam_annulus {z : Plane}
    (hlo : P.r - P.ε_seam < ‖z‖) (hhi : ‖z‖ < P.r + P.D₀) (hz0 : 0 < ‖z‖) :
    letI := S.charts
    ContMDiffAt 𝓘(ℝ, Plane) (𝓡∂ 4) ∞ (fun w => (P.collarCore w).val) z ∧
      Function.Injective (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 4) (fun w => (P.collarCore w).val) z) ∧
      (P.collarCore z).val ∉ physicalBoundary Q 2 := by
  letI := S.charts
  set u₀ := P.r / ‖z‖; set τ₀ := seamPhaseLift 0 z
  have hu₀ : 0 < u₀ := div_pos P.r_pos hz0
  have hz_pol : polarCoreSource P.r 0 (2 * Real.pi) (u₀, τ₀) = z := by
    rw [(P.polar_norm_phase hu₀).2, show P.r / u₀ = ‖z‖ by dsimp [u₀]; field_simp [P.r_pos.ne', hz0.ne']]
    exact seamPhaseLift_reconstruct 0 z
  obtain ⟨φ, hsrc, hφ⟩ := P.hΓ_chart τ₀
  let G : ℝ × ℝ → FourSpace := fun p => (⟨p.2, P.r - P.r / p.1⟩, 0)
  have hδpos : 0 < P.seamIdx.delta := lt_trans P.hε_pos P.hε_lt
  have hG0 : G (u₀, τ₀) = (⟨τ₀, P.r - ‖z‖⟩, 0) := by
    dsimp [G]; rw [show P.r / u₀ = ‖z‖ by dsimp [u₀]; field_simp [P.r_pos.ne', hz0.ne']]
  have hDlt : P.D₀ < P.ε_seam := by linarith [P.D₀_le_eps, P.hε_pos]
  have hGmem : G (u₀, τ₀) ∈ φ.source := by
    rw [hsrc, hG0]; refine ⟨by rw [abs_lt]; constructor <;> linarith, by simpa using hδpos, by simp⟩
  have hGcd : ContDiffAt ℝ ∞ G (u₀, τ₀) := by
    have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => P.r - P.r / p.1) (u₀, τ₀) :=
      contDiffAt_const.sub (contDiffAt_const.div contDiffAt_fst hu₀.ne')
    have heq : G = fun p => ((p.2 : ℂ) + ((P.r - P.r / p.1 : ℝ) : ℂ) * Complex.I, 0) :=
      funext fun p => Prod.ext (Complex.ext (by simp [G]) (by simp [G])) rfl
    rw [heq]
    exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_snd).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ h1).mul contDiffAt_const)).prodMk contDiffAt_const
  have hGinj : Function.Injective (fderiv ℝ G (u₀, τ₀)) := by
    have hd_im : HasFDerivAt (fun p : ℝ × ℝ => P.r - P.r / p.1)
        ((P.r / u₀ ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) (u₀, τ₀) := by
      have hdiv : HasDerivAt (fun x : ℝ => P.r - P.r / x) (P.r / u₀ ^ 2) u₀ := by
        have h1 := ((hasDerivAt_inv hu₀.ne').const_mul P.r).const_sub P.r
        exact h1.congr_deriv (by ring) |>.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun x => by ring))
      exact hdiv.comp_hasFDerivAt (u₀, τ₀) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hd_G : HasFDerivAt G
        ((Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ) +
          (Complex.I • Complex.ofRealCLM).comp ((P.r / u₀ ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ)).prod 0) (u₀, τ₀) := by
      have heq : G = fun p => ((p.2 : ℂ) + Complex.I * ((P.r - P.r / p.1 : ℝ) : ℂ), 0) :=
        funext fun p => Prod.ext (Complex.ext (by simp [G]) (by simp [G])) rfl
      rw [heq]
      refine ((Complex.ofRealCLM.hasFDerivAt.comp _ (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).add ?_).prodMk
        (hasFDerivAt_const 0 (u₀, τ₀))
      simpa [mul_comm] using (Complex.ofRealCLM.hasFDerivAt.comp _ hd_im).const_mul Complex.I
    rw [hd_G.fderiv, injective_iff_map_eq_zero]; rintro ⟨du, dτ⟩ hv
    have h1 := congrArg (fun x : FourSpace => x.1.re) hv
    have h2 := congrArg (fun x : FourSpace => x.1.im) hv
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.fst_apply, ContinuousLinearMap.snd_apply,
      Complex.ofRealCLM_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.smul_re, Complex.smul_im, Complex.I_re, Complex.I_im, smul_eq_mul, mul_zero, mul_one,
      zero_add, add_zero, Prod.fst_zero, Complex.zero_re, Complex.zero_im] at h1 h2
    exact Prod.ext ((mul_eq_zero.mp h2).resolve_left (div_pos P.r_pos (sq_pos_of_pos hu₀)).ne') h1
  have hev : ∀ᶠ p in 𝓝 (u₀, τ₀), (P.collarCore (polarCoreSource P.r 0 (2 * Real.pi) p)).val = φ (G p) := by
    have hc : ContinuousAt (fun p : ℝ × ℝ => P.r / p.1) (u₀, τ₀) := continuousAt_const.div continuousAt_fst hu₀.ne'
    have h0v : P.r / u₀ = ‖z‖ := by dsimp [u₀]; field_simp [P.r_pos.ne', hz0.ne']
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hu₀,
      hc.eventually (Ioi_mem_nhds (h0v.symm ▸ hlo)), hc.eventually (Iio_mem_nhds (h0v.symm ▸ hhi)),
      ((continuous_snd.sub continuous_const).abs.continuousAt.eventually (Iio_mem_nhds (by norm_num : |τ₀ - τ₀| < 1 / 4)))] with p hp1 hp2 hp3 hp4
    obtain ⟨hnorm, hpol_eq⟩ := P.polar_norm_phase hp1
    have hlift : seamPhaseLift τ₀ (polarCoreSource P.r 0 (2 * Real.pi) p) = p.2 := by
      rw [hpol_eq]; unfold seamPhaseLift
      have h1 : (P.r / p.1) • eArg p.2 = SSRimCharts.polar (P.r / p.1) (2 * Real.pi * p.2) := by
        simp [SSRimCharts.polar, eArg, Complex.real_smul]
      rw [h1, SSRimCharts.polar_argNear (div_pos P.r_pos hp1)
        (by rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]; nlinarith [Real.pi_pos])]
      field_simp [Real.pi_ne_zero]
    have hGm : G p ∈ φ.source := by
      rw [hsrc]; refine ⟨by change |P.r - P.r / p.1| < P.ε_seam; rw [abs_lt]; constructor <;> linarith, by simpa using hδpos, hp4⟩
    rw [P.collarCore_eq_seamGamma τ₀ (hnorm.symm ▸ hp2) (hnorm.symm ▸ hp3), hlift, hnorm, hφ (G p) hGm]
  simpa only [hz_pol] using P.regular_and_off_via_polar hu₀ φ G hGmem hev hGcd hGinj

/-! ### Case 2a–2b: Junction cones `|τ₀ - jTau j| < η_cone` -/

theorem regular_on_cone (j : Bool) {u₀ τ₀ : ℝ} (hu₀ : 0 < u₀) (hu₁ : u₀ < 1)
    (hτj : |τ₀ - jTau j| < P.η_cone) :
    letI := S.charts
    let z := polarCoreSource P.r 0 (2 * Real.pi) (u₀, τ₀)
    ContMDiffAt 𝓘(ℝ, Plane) (𝓡∂ 4) ∞ (fun w => (P.collarCore w).val) z ∧
      Function.Injective (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 4) (fun w => (P.collarCore w).val) z) ∧
      (P.collarCore z).val ∉ physicalBoundary Q 2 := by
  letI := S.charts
  obtain ⟨φ, hsrc, hφ⟩ := S.block_charts 1 one_le_two a.1 (some (a.2, j))
  let F : ℝ × ℝ → ℂ × ℂ := fun p =>
    scaleNorm (collarScaleProf P.r P.D₀ p.1) (jPolar P.b j (⟨p.2, -collarDepthProf P.r P.D₀ p.1⟩, 0))
  let G : ℝ × ℝ → FourSpace := fun p => jDisk P.b (center ((a.2, j) : Label (Q.kinkCount 1 a.1))) (F p)
  have hD0pos : 0 < collarDepthProf P.r P.D₀ u₀ := collarDepthProf_pos P.r_pos P.D₀_pos P.D₀_le_r hu₁
  have hq0_src : ((⟨τ₀, -collarDepthProf P.r P.D₀ u₀⟩, 0) : ℂ × ℂ) ∈ jSrc P.δ (if j then P.η_boxT else P.η_boxF) j := by
    simpa [dParam] using P.jSrc_mem_of_cone j zero_le_one le_rfl hu₁.le hτj
  obtain ⟨hFcd, hFinj⟩ := scaleNorm_jPolar_rank P.b j P.r_pos P.D₀_pos P.D₀_le_r (P.hbox j) ⟨hu₀, hu₁⟩ ⟨hq0_src, by simp [hD0pos]⟩
  have hok0 := jPolarC_OK P.b j (P.hbox j) hq0_src
  have hρ0 := jPolarC_rho_lt P.b j (P.hbox j) hq0_src (by simp [hD0pos])
  rw [jPolarC_of_neg P.b j (by simp [hD0pos])] at hok0 hρ0
  have hF0_ok : jPolarOK P.b (F (u₀, τ₀)) := jPolarOK_scaleNorm P.b hok0 (collarScaleProf_pos P.r_pos P.D₀_pos P.D₀_le_r hu₀ hu₁.le)
  have hGmem : G (u₀, τ₀) ∈ φ.source := by
    rw [hsrc]; obtain ⟨hs0, hs1⟩ := collarScaleProf_bounds P.r_pos P.D₀_pos P.D₀_le_r hu₀.le hu₁.le
    exact jDisk_scaleNorm_diskSource P.b (a.2, j) hok0 hs0 hs1 hρ0
  have hGcd : ContDiffAt ℝ ∞ G (u₀, τ₀) := (contDiff_jDisk P.b _).contDiffAt.comp (u₀, τ₀) hFcd
  have hdom_open : IsOpen {p : ℝ × ℝ | p.1 ∈ Ioo 0 1 ∧ |p.2 - jTau j| < P.η_cone} :=
    (isOpen_Ioo.preimage continuous_fst).inter (isOpen_lt ((continuous_snd.sub continuous_const).abs) continuous_const)
  have hGinj : Function.Injective (fderiv ℝ G (u₀, τ₀)) := by
    have hinv_cd := cda_jDiskInv P.b (center ((a.2, j) : Label (Q.kinkCount 1 a.1))) (jDisk_mem_dom P.b _ hF0_ok)
    have hev_inv : jDiskInv P.b (center ((a.2, j) : Label (Q.kinkCount 1 a.1))) ∘ G =ᶠ[𝓝 (u₀, τ₀)] F := by
      filter_upwards [hdom_open.mem_nhds ⟨⟨hu₀, hu₁⟩, hτj⟩] with p ⟨hp1, hp2⟩
      have hDp := collarDepthProf_pos P.r_pos P.D₀_pos P.D₀_le_r hp1.2
      have hok := jPolarC_OK P.b j (P.hbox j) (by simpa [dParam] using P.jSrc_mem_of_cone j zero_le_one le_rfl hp1.2.le hp2)
      rw [jPolarC_of_neg P.b j (by simp [hDp])] at hok
      exact jDiskInv_jDisk P.b _ (jPolarOK_scaleNorm P.b hok (collarScaleProf_pos P.r_pos P.D₀_pos P.D₀_le_r hp1.1 hp1.2.le))
    have hcomp := fderiv_comp (u₀, τ₀) (hinv_cd.differentiableAt (by simp)) (hGcd.differentiableAt (by simp))
    rw [hev_inv.fderiv_eq] at hcomp
    intro v₁ v₂ hv; apply hFinj
    have e1 := congrArg (fun D : ℝ × ℝ →L[ℝ] ℂ × ℂ => D v₁) hcomp
    have e2 := congrArg (fun D : ℝ × ℝ →L[ℝ] ℂ × ℂ => D v₂) hcomp
    simp only [ContinuousLinearMap.comp_apply] at e1 e2; rw [e1, e2, hv]
  have hev : ∀ᶠ p in 𝓝 (u₀, τ₀), (P.collarCore (polarCoreSource P.r 0 (2 * Real.pi) p)).val = φ (G p) := by
    filter_upwards [hdom_open.mem_nhds ⟨⟨hu₀, hu₁⟩, hτj⟩] with p ⟨hp1, hp2⟩
    obtain ⟨hnorm, hpeq⟩ := P.polar_norm_phase hp1.1
    have hrle : P.r ≤ ‖polarCoreSource P.r 0 (2 * Real.pi) p‖ := by rw [hnorm]; exact (le_div_iff₀ hp1.1).mpr (by nlinarith [P.r_pos, hp1.2])
    have hDp := collarDepthProf_pos P.r_pos P.D₀_pos P.D₀_le_r hp1.2
    have hru : P.r / ‖polarCoreSource P.r 0 (2 * Real.pi) p‖ = p.1 := by rw [hnorm]; field_simp [P.r_pos.ne', hp1.1.ne']
    have hcone_eq : (P.collarCore (polarCoreSource P.r 0 (2 * Real.pi) p)).val =
        P.conePiece j 1 p.1 p.2 zero_le_one le_rfl hp1.1.le hp1.2.le hp2 := by
      cases j
      · simp only [jTau, Bool.false_eq_true, ite_false, sub_zero] at hp2
        rcases le_or_gt 0 p.2 with h0 | h0
        · have hτI : p.2 ∈ Icc (0 : ℝ) 1 := ⟨h0, by linarith [(abs_lt.mp hp2).2, P.η_cone_le]⟩
          rw [P.collarCore_eq_cylRaw hrle ⟨p.2, hτI⟩ (by rw [hnorm]; exact hpeq)]
          have huI : (⟨P.r / ‖polarCoreSource P.r 0 (2 * Real.pi) p‖, _⟩ : unitInterval) = ⟨p.1, hp1.1.le, hp1.2.le⟩ := Subtype.ext hru
          rw [huI, P.collarCylRaw_eq_cone_false 1 ⟨p.1, hp1.1.le, hp1.2.le⟩ ⟨p.2, hτI⟩ (abs_lt.mp hp2).2]
        · have hτI : p.2 + 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [(abs_lt.mp hp2).1, P.η_cone_le], by linarith⟩
          have heArg : eArg (p.2 + 1) = eArg p.2 := by
            unfold eArg; rw [show 2 * Real.pi * (p.2 + 1) = 2 * Real.pi * p.2 + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
              Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
          rw [P.collarCore_eq_cylRaw hrle ⟨p.2 + 1, hτI⟩ (by rw [hnorm, heArg]; exact hpeq)]
          have huI : (⟨P.r / ‖polarCoreSource P.r 0 (2 * Real.pi) p‖, _⟩ : unitInterval) = ⟨p.1, hp1.1.le, hp1.2.le⟩ := Subtype.ext hru
          rw [huI, P.collarCylRaw_eq_outside 1 ⟨p.1, hp1.1.le, hp1.2.le⟩ ⟨p.2 + 1, hτI⟩ (by linarith [(abs_lt.mp hp2).1, P.η_cone_le])]
          have hco := P.conePiece_eq_outsidePiece false zero_le_one le_rfl hp1.1.le hp1.2.le
            (show p.2 + 1 ∈ Icc (1 / 2 : ℝ) 1 by constructor <;> linarith [(abs_lt.mp hp2).1, P.η_cone_le]) (by simpa [jTau] using hp2)
          rw [← hco]; unfold conePiece; congr 3; apply Subtype.ext; dsimp only; ring_nf
      · simp only [jTau, ite_true] at hp2
        have hτI : p.2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [(abs_lt.mp hp2).1, P.η_cone_le], by linarith [(abs_lt.mp hp2).2, P.η_cone_le]⟩
        rw [P.collarCore_eq_cylRaw hrle ⟨p.2, hτI⟩ (by rw [hnorm]; exact hpeq)]
        have huI : (⟨P.r / ‖polarCoreSource P.r 0 (2 * Real.pi) p‖, _⟩ : unitInterval) = ⟨p.1, hp1.1.le, hp1.2.le⟩ := Subtype.ext hru
        rw [huI]
        rcases le_or_gt p.2 (1 / 2) with hle | hlt
        · exact P.collarCylRaw_eq_cone_true 1 ⟨p.1, hp1.1.le, hp1.2.le⟩ ⟨p.2, hτI⟩ (by linarith [(abs_lt.mp hp2).1]) hle
        · rw [P.collarCylRaw_eq_outside 1 ⟨p.1, hp1.1.le, hp1.2.le⟩ ⟨p.2, hτI⟩ hlt.le]
          exact (P.conePiece_eq_outsidePiece true zero_le_one le_rfl hp1.1.le hp1.2.le ⟨hlt.le, hτI.2⟩ (by simpa [jTau] using hp2)).symm
    rw [hcone_eq]; unfold conePiece
    have hsrc_p := P.jSrc_mem_of_cone j zero_le_one le_rfl hp1.2.le hp2
    have hok := jPolarC_OK P.b j (P.hbox j) (by simpa [dParam] using hsrc_p)
    have hρ := jPolarC_rho_lt P.b j (P.hbox j) (by simpa [dParam] using hsrc_p) (by simp [hDp])
    rw [jPolarC_of_neg P.b j (by simp [hDp])] at hok hρ
    obtain ⟨hs0, hs1⟩ := collarScaleProf_bounds P.r_pos P.D₀_pos P.D₀_le_r hp1.1.le hp1.2.le
    have hGpm : G p ∈ blockSrc (some (a.2, j)) := jDisk_scaleNorm_diskSource P.b (a.2, j) hok hs0 hs1 hρ
    have hGp_eq : jDisk P.b (center ((a.2, j) : Label (Q.kinkCount 1 a.1)))
        (scaleNorm (P.sParam 1 p.1) (jPolarC P.b j (⟨p.2, -P.dParam 1 p.1⟩, 0))) = G p := by
      dsimp [G, F]; rw [show P.sParam 1 p.1 = collarScaleProf P.r P.D₀ p.1 by unfold sParam; ring,
        show P.dParam 1 p.1 = collarDepthProf P.r P.D₀ p.1 by unfold dParam; ring, jPolarC_of_neg P.b j (by simp [hDp])]
    rw [hφ (G p) hGpm]; congr 1; rw [cdisk_eq_diskChart _ _ _ (hGp_eq.symm ▸ hGpm)]
    change ThreeStageSmoothAtlas.diskChart _ _ _ = ThreeStageSmoothAtlas.diskChart _ _ _
    congr 1; exact Subtype.ext hGp_eq
  exact P.regular_and_off_via_polar hu₀ φ G hGmem hev hGcd hGinj

end CollarPortParams
end Poincare4D.A9Y
