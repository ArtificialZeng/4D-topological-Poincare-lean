import A9ZCollarRegularCore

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
open ThreeStageSmoothAtlas (blockSrc blockMap diskChart_diskPoint)
open A9X

namespace CollarPortParams
variable {Q : LevelTree} {S : SmoothStage Q 2} {a : PortIndex Q 1} (P : CollarPortParams S a)

/-! ### Case 2c: Local interior `η_cone / 2 < τ₀ < 1/2 - η_cone / 2` -/

private theorem regular_on_local {u₀ τ₀ : ℝ} (hu₀ : 0 < u₀) (hu₁ : u₀ < 1)
    (hτlo : P.η_cone / 2 < τ₀) (hτhi : τ₀ < 1 / 2 - P.η_cone / 2) :
    letI := S.charts
    let z := polarCoreSource P.r 0 (2 * Real.pi) (u₀, τ₀)
    ContMDiffAt 𝓘(ℝ, Plane) (𝓡∂ 4) ∞ (fun w => (P.collarCore w).val) z ∧
      Function.Injective (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 4) (fun w => (P.collarCore w).val) z) ∧
      (P.collarCore z).val ∉ physicalBoundary Q 2 := by
  letI := S.charts
  have hτ0 : 0 ≤ τ₀ := by linarith [P.η_cone_pos]
  have hτh : τ₀ < 1 / 2 := by linarith [P.η_cone_pos]
  obtain ⟨hd0, hd1⟩ := collarDepthProf_bounds P.r_pos P.D₀_pos P.D₀_le_r hu₁.le
  have hDp := collarDepthProf_pos P.r_pos P.D₀_pos P.D₀_le_r hu₁
  obtain ⟨hl1, hl2, hu1b, hu2b, hmin⟩ := collarRadii_local_bounds P.b hd0 (hd1.trans P.D₀_le_64) hτ0 hτh.le
  obtain ⟨hn1, hn2⟩ := localArcCoreMap_norms P.r_pos P.D₀_pos P.D₀_le_r P.D₀_le_64 (b := P.b) hu₀.le hu₁.le hτ0 hτh.le
  obtain ⟨hs1_lo, hs1_hi⟩ := s1Prof_bounds P.r_pos P.D₀_pos P.D₀_le_r (τ := τ₀) hu₀.le hu₁.le
  obtain ⟨hs2_lo, hs2_hi⟩ := s2Prof_bounds P.r_pos P.D₀_pos P.D₀_le_r (τ := τ₀) hu₀.le hu₁.le
  have hr1_nn : 0 ≤ ThreeStageSmoothAtlas.collarRadius1 (collarDepthProf P.r P.D₀ u₀) (localSigma P.b (collarDepthProf P.r P.D₀ u₀) τ₀) := by linarith [P.D₀_lt_norm]
  have hr2_nn : 0 ≤ ThreeStageSmoothAtlas.collarRadius2 (collarDepthProf P.r P.D₀ u₀) (localSigma P.b (collarDepthProf P.r P.D₀ u₀) τ₀) := by linarith [P.D₀_lt_norm]
  have hR1lt : localArcR1 P.b P.r P.D₀ u₀ τ₀ < portRadius :=
    lt_of_le_of_lt ((mul_le_of_le_one_left hr1_nn hs1_hi).trans hu1b) (by linarith [hDp])
  have hR2lt : localArcR2 P.b P.r P.D₀ u₀ τ₀ < portRadius :=
    lt_of_le_of_lt ((mul_le_of_le_one_left hr2_nn hs2_hi).trans hu2b) (by linarith [hDp])
  let j : Bool := if localArcR2 P.b P.r P.D₀ u₀ τ₀ < normalRadius then false else true
  obtain ⟨φ, hsrc, hφ⟩ := S.block_charts 1 one_le_two a.1 (some (a.2, j))
  let L : Ambient →L[ℝ] FourSpace :=
    if j then (KinkyPlumbing.signedSwap P.b : Ambient →L[ℝ] FourSpace) else ContinuousLinearMap.id ℝ FourSpace
  let G : ℝ × ℝ → FourSpace := fun p => L (localArcCoreMap P.b P.r P.D₀ p) + (center ((a.2, j) : Label (Q.kinkCount 1 a.1)), 0)
  have hGmem : G (u₀, τ₀) ∈ φ.source := by
    rw [hsrc]; change dist (G (u₀, τ₀)).1 (center ((a.2, j) : Label (Q.kinkCount 1 a.1))) < 1 / 2 ∧ ‖(G (u₀, τ₀)).2‖ < normalRadius
    dsimp [G, L]; rw [dist_eq_norm, add_sub_cancel_right, add_zero]
    by_cases hR2n : localArcR2 P.b P.r P.D₀ u₀ τ₀ < normalRadius
    · simp only [j, ite_eq_left hR2n, Bool.false_eq_true, ite_false, ContinuousLinearMap.id_apply, hn1, hn2]
      exact ⟨hR1lt.trans (by norm_num [portRadius]), hR2n⟩
    · have hR1n : localArcR1 P.b P.r P.D₀ u₀ τ₀ < normalRadius := by
        rcases hmin with h | h
        · exact lt_of_le_of_lt ((mul_le_of_le_one_left hr1_nn hs1_hi).trans h) (by linarith [hDp])
        · exact absurd (lt_of_le_of_lt ((mul_le_of_le_one_left hr2_nn hs2_hi).trans h) (by linarith [hDp])) hR2n
      simp only [j, ite_eq_right hR2n, ite_true]
      change ‖KinkyPlumbing.planeTwist P.b (localArcCoreMap P.b P.r P.D₀ (u₀, τ₀)).2‖ < 1 / 2 ∧
        ‖KinkyPlumbing.planeTwist P.b (localArcCoreMap P.b P.r P.D₀ (u₀, τ₀)).1‖ < normalRadius
      rw [KinkyPlumbing.norm_planeTwist, KinkyPlumbing.norm_planeTwist, hn1, hn2]
      exact ⟨hR2lt.trans (by norm_num [portRadius]), hR1n⟩
  have hloc_cd := localArcCoreMap_contDiffAt P.r_pos P.D₀_pos P.D₀_le_r P.D₀_le_64 (b := P.b) (τ := τ₀) hu₀ hu₁
  have hGcd : ContDiffAt ℝ ∞ G (u₀, τ₀) := (L.contDiff.contDiffAt.comp _ hloc_cd).add contDiffAt_const
  have hGinj : Function.Injective (fderiv ℝ G (u₀, τ₀)) := by
    obtain ⟨_, hRinj⟩ := localArcRadii_rank P.r_pos P.D₀_pos P.D₀_le_r P.D₀_le_64 (b := P.b) hu₀ hu₁ hτ0 hτh.le
    have hLinj : Function.Injective L := by
      cases hj : j <;> simp only [L, hj, ite_true, Bool.false_eq_true, ite_false]
      · exact Function.injective_id
      · exact (KinkyPlumbing.signedSwap P.b).injective
    have hG_fd : fderiv ℝ G (u₀, τ₀) = L.comp (fderiv ℝ (localArcCoreMap P.b P.r P.D₀) (u₀, τ₀)) :=
      ((L.hasFDerivAt.comp _ (hloc_cd.differentiableAt (by simp)).hasFDerivAt).add_const _).fderiv
    rw [hG_fd]; refine hLinj.comp fun v₁ v₂ hv => ?_; apply hRinj
    have hr1p : 0 < localArcR1 P.b P.r P.D₀ u₀ τ₀ :=
      mul_pos ((collarScaleProf_pos P.r_pos P.D₀_pos P.D₀_le_r hu₀ hu₁.le).trans_le hs1_lo) (by linarith [P.D₀_lt_norm])
    have hr2p : 0 < localArcR2 P.b P.r P.D₀ u₀ τ₀ :=
      mul_pos ((collarScaleProf_pos P.r_pos P.D₀_pos P.D₀_le_r hu₀ hu₁.le).trans_le hs2_lo) (by linarith [P.D₀_lt_norm])
    have hn_diff : DifferentiableAt ℝ (fun x : Ambient => (‖x.1‖, ‖x.2‖)) (localArcCoreMap P.b P.r P.D₀ (u₀, τ₀)) :=
      (differentiableAt_fst.norm ℝ (norm_pos_iff.mp (hn1.symm ▸ hr1p))).prodMk
        (differentiableAt_snd.norm ℝ (norm_pos_iff.mp (hn2.symm ▸ hr2p)))
    have hev_R : (fun x : ℝ × ℝ => (localArcR1 P.b P.r P.D₀ x.1 x.2, localArcR2 P.b P.r P.D₀ x.1 x.2)) =ᶠ[𝓝 (u₀, τ₀)]
        (fun x : Ambient => (‖x.1‖, ‖x.2‖)) ∘ localArcCoreMap P.b P.r P.D₀ := by
      have hopen : IsOpen (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (1 / 2)) := isOpen_Ioo.prod isOpen_Ioo
      filter_upwards [hopen.mem_nhds ⟨⟨hu₀, hu₁⟩, ⟨by linarith [P.η_cone_pos, hτlo], hτh⟩⟩] with x ⟨hx1, hx2⟩
      have hns := localArcCoreMap_norms P.r_pos P.D₀_pos P.D₀_le_r P.D₀_le_64 (b := P.b) hx1.1.le hx1.2.le hx2.1.le hx2.2.le
      exact Prod.ext hns.1.symm hns.2.symm
    rw [hev_R.fderiv_eq, fderiv_comp (u₀, τ₀) hn_diff (hloc_cd.differentiableAt (by simp))]
    simp only [ContinuousLinearMap.comp_apply]; exact congrArg _ hv
  have hev : ∀ᶠ p in 𝓝 (u₀, τ₀), (P.collarCore (polarCoreSource P.r 0 (2 * Real.pi) p)).val = φ (G p) := by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨hu₀, hu₁⟩, ⟨hτlo, hτhi⟩⟩,
      hGcd.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hGmem)] with p ⟨hp1, hp2⟩ hGp
    obtain ⟨hnorm, hpeq⟩ := P.polar_norm_phase hp1.1
    have hrle : P.r ≤ ‖polarCoreSource P.r 0 (2 * Real.pi) p‖ := by rw [hnorm]; exact (le_div_iff₀ hp1.1).mpr (by nlinarith [P.r_pos, hp1.2])
    have hτI : p.2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hp2.1, P.η_cone_pos], by linarith [hp2.2, P.η_cone_pos]⟩
    have hru : P.r / ‖polarCoreSource P.r 0 (2 * Real.pi) p‖ = p.1 := by rw [hnorm]; field_simp [P.r_pos.ne', hp1.1.ne']
    rw [P.collarCore_eq_cylRaw hrle ⟨p.2, hτI⟩ (by rw [hnorm]; exact hpeq)]
    have huI : (⟨P.r / ‖polarCoreSource P.r 0 (2 * Real.pi) p‖,
        div_nonneg P.r_pos.le (P.r_pos.trans_le hrle).le, (div_le_one (P.r_pos.trans_le hrle)).mpr hrle⟩ : unitInterval) =
        ⟨p.1, hp1.1.le, hp1.2.le⟩ := Subtype.ext hru
    rw [huI, P.collarCylRaw_eq_local 1 ⟨p.1, hp1.1.le, hp1.2.le⟩ ⟨p.2, hτI⟩ hp2.1.le hp2.2.le, hφ (G p) (hsrc ▸ hGp)]
    unfold localPiece; congr 1
    have hloc_eq : localArcScaled P.b (P.s1Param 1 p.1 p.2) (P.s2Param 1 p.1 p.2) (P.dParam 1 p.1) p.2 = localArcCoreMap P.b P.r P.D₀ p := by
      unfold localArcCoreMap s1Param s2Param sParam dParam s1Prof s2Prof; simp
    let x := (KinkyPlumbing.closedPlumbingHomeomorph P.b (by norm_num : normalRadius ≤ portRadius)).symm
      ⟨localArcScaled P.b (P.s1Param 1 p.1 p.2) (P.s2Param 1 p.1 p.2) (P.dParam 1 p.1) p.2,
       P.local_cross_mem zero_le_one le_rfl hp1.1.le hp1.2.le ⟨by linarith [hp2.1, P.η_cone_pos], by linarith [hp2.2, P.η_cone_pos]⟩⟩
    have hGeq : ThreeStageSmoothAtlas.diskPoint (Q.sign 1 a.1) (a.2, j) x = G p := by
      unfold ThreeStageSmoothAtlas.diskPoint ThreeStageSmoothAtlas.portMap
      dsimp only [x]; rw [ThreeStageSmoothAtlas.homeo, Homeomorph.apply_symm_apply]; dsimp only; rw [hloc_eq]
    have hGpm' : ThreeStageSmoothAtlas.diskPoint (Q.sign 1 a.1) (a.2, j) x ∈ ThreeStageSmoothAtlas.diskSource (a.2, j) := by
      rw [hGeq]; change G p ∈ blockSrc (some (a.2, j)); rwa [← hsrc]
    exact (diskChart_diskPoint (Q.sign 1 a.1) (a.2, j) x hGpm').symm.trans (congrArg _ (Subtype.ext hGeq))
  exact P.regular_and_off_via_polar hu₀ φ G hGmem hev hGcd hGinj

theorem outsideBase_norm_lt {τ : ℝ} (hτ : τ ∈ Icc (1 / 2 : ℝ) 1) :
    ‖FiniteKinkGeneratorTubes.blockCenter a.2 + BoundaryPeriodicOutside.gamma (2 - 2 * τ) 0‖ <
      outerRadius (Q.kinkCount 1 a.1) := by
  set t := 2 - 2 * τ; set s := t * (1 - t)
  have hs0 : 0 ≤ s := mul_nonneg (by dsimp [t]; linarith [hτ.2]) (by dsimp [t]; linarith [hτ.1])
  have hs1 : s ≤ 1 / 4 := by dsimp [s]; nlinarith [sq_nonneg (t - 1 / 2)]
  have hre2 : (BoundaryPeriodicOutside.gamma t 0).re ^ 2 ≤ 1 := by
    rw [BoundaryPeriodicOutside.gamma_core_re]; unfold BoundaryPeriodicOutside.smoothstep
    rw [show 1 - 2 * (3 * t ^ 2 - 2 * t ^ 3) = (1 - 2 * t) * (1 + 2 * s) by dsimp [s]; ring, mul_pow,
      show (1 - 2 * t) ^ 2 = 1 - 4 * s by dsimp [s]; ring]; nlinarith [sq_nonneg s]
  have him2 : (BoundaryPeriodicOutside.gamma t 0).im ^ 2 ≤ 1 / 4 := by rw [BoundaryPeriodicOutside.gamma_core_im]; norm_num [portRadius]; nlinarith
  have hg : ‖BoundaryPeriodicOutside.gamma t 0‖ ≤ 3 / 2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hb : ‖FiniteKinkGeneratorTubes.blockCenter a.2‖ = 4 * (a.2.val : ℝ) := by
    unfold FiniteKinkGeneratorTubes.blockCenter; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hlt : (a.2.val : ℝ) < (Q.kinkCount 1 a.1 : ℝ) := Nat.cast_lt.mpr a.2.isLt
  unfold outerRadius; exact lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add hb.le hg)) (by linarith)

private theorem regular_on_outside {u₀ τ₀ : ℝ} (hu₀ : 0 < u₀) (hu₁ : u₀ < 1)
    (hτlo : 1 / 2 < τ₀) (hτhi : τ₀ < 1) :
    letI := S.charts
    let z := polarCoreSource P.r 0 (2 * Real.pi) (u₀, τ₀)
    ContMDiffAt 𝓘(ℝ, Plane) (𝓡∂ 4) ∞ (fun w => (P.collarCore w).val) z ∧
      Function.Injective (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 4) (fun w => (P.collarCore w).val) z) ∧
      (P.collarCore z).val ∉ physicalBoundary Q 2 := by
  letI := S.charts
  obtain ⟨φ, hsrc, hφ⟩ := S.block_charts 1 one_le_two a.1 none
  let G : ℝ × ℝ → FourSpace := fun p =>
    (FiniteKinkGeneratorTubes.blockCenter a.2 + BoundaryPeriodicOutside.gamma (2 - 2 * p.2) 0,
     collarHeightProf P.r P.D₀ p.1 • Complex.I)
  have hG_mem : ∀ {u τ : ℝ}, u ∈ Ioo 0 1 → τ ∈ Ioo (1 / 2) 1 → G (u, τ) ∈ blockSrc (n := Q.kinkCount 1 a.1) none := fun {u τ} hu hτ => by
    obtain ⟨hh0, hh1⟩ := collarHeightProf_bounds P.r_pos P.D₀_pos P.D₀_le_r P.D₀_lt_norm hu.1 hu.2
    refine ⟨⟨outsideBase_norm_lt (a := a) ⟨hτ.1.le, hτ.2.le⟩, fun l => ?_⟩, ?_⟩
    · have him_l : (center l).im = 0 := by
        rcases l with ⟨k, b'⟩; rw [← FiniteKinkGeneratorTubes.center_formula]; cases b' <;> simp [FiniteKinkGeneratorTubes.blockCenter, GlobalSelfPlumbing.center]
      have him_b : (FiniteKinkGeneratorTubes.blockCenter a.2).im = 0 := by simp [FiniteKinkGeneratorTubes.blockCenter]
      have him_g : portRadius < (BoundaryPeriodicOutside.gamma (2 - 2 * τ) 0).im := by
        rw [BoundaryPeriodicOutside.gamma_core_im]; norm_num [portRadius]; nlinarith [hτ.1, hτ.2]
      have hle : |(FiniteKinkGeneratorTubes.blockCenter a.2 + BoundaryPeriodicOutside.gamma (2 - 2 * τ) 0).im - (center l).im| ≤
          dist (FiniteKinkGeneratorTubes.blockCenter a.2 + BoundaryPeriodicOutside.gamma (2 - 2 * τ) 0) (center l) := by
        rw [dist_eq_norm, ← Complex.sub_im]; exact Complex.abs_im_le_norm _
      rw [Complex.add_im, him_b, zero_add, him_l, sub_zero, abs_of_pos (lt_trans (by norm_num [portRadius]) him_g)] at hle
      exact lt_of_lt_of_le him_g hle
    · dsimp [G]; rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hh0.le]; exact hh1
  have hGmem : G (u₀, τ₀) ∈ φ.source := hsrc.symm ▸ hG_mem ⟨hu₀, hu₁⟩ ⟨hτlo, hτhi⟩
  have hG_poly : G = fun p =>
      (FiniteKinkGeneratorTubes.blockCenter a.2 +
        (((1 - 6 * (2 - 2 * p.2) ^ 2 + 4 * (2 - 2 * p.2) ^ 3 : ℝ) : ℂ) +
          ((portRadius * (1 + 3 * (2 - 2 * p.2) * (1 - (2 - 2 * p.2))) : ℝ) : ℂ) * Complex.I),
       (collarHeightProf P.r P.D₀ p.1 : ℂ) * Complex.I) := by
    funext p; dsimp [G]; refine Prod.ext (congrArg (FiniteKinkGeneratorTubes.blockCenter a.2 + ·) (Complex.ext ?_ ?_)) rfl
    · rw [BoundaryPeriodicOutside.gamma_core_re]; unfold BoundaryPeriodicOutside.smoothstep
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]; ring
    · rw [BoundaryPeriodicOutside.gamma_core_im]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.ofReal_re, Complex.I_im]; ring
  have hGcd : ContDiffAt ℝ ∞ G (u₀, τ₀) := by
    rw [hG_poly]
    have hp1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (1 - 6 * (2 - 2 * p.2) ^ 2 + 4 * (2 - 2 * p.2) ^ 3 : ℝ)) := by fun_prop
    have hp2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => portRadius * (1 + 3 * (2 - 2 * p.2) * (1 - (2 - 2 * p.2)))) := by fun_prop
    have hp3 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => collarHeightProf P.r P.D₀ p.1) := (contDiff_collarHeightProf P.r_pos P.D₀_pos P.D₀_le_r).comp contDiff_fst
    exact ((contDiff_const.add ((Complex.ofRealCLM.contDiff.comp hp1).add ((Complex.ofRealCLM.contDiff.comp hp2).mul contDiff_const))).prodMk
      ((Complex.ofRealCLM.contDiff.comp hp3).mul contDiff_const)).contDiffAt
  have hGinj : Function.Injective (fderiv ℝ G (u₀, τ₀)) := by
    have hre1 : HasFDerivAt (fun p : ℝ × ℝ => (G p).1.re)
        ((24 * (2 - 2 * τ₀) * (1 - (2 - 2 * τ₀))) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u₀, τ₀) := by
      have hfun : (fun p : ℝ × ℝ => (G p).1.re) = fun p =>
          (FiniteKinkGeneratorTubes.blockCenter a.2).re + (1 - 6 * (2 - 2 * p.2) ^ 2 + 4 * (2 - 2 * p.2) ^ 3) := by
        funext p; rw [hG_poly]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero]; ring
      rw [hfun]
      have ht : HasDerivAt (fun x : ℝ => 2 - 2 * x) (-2) τ₀ := ((hasDerivAt_id τ₀).const_mul 2).const_sub 2 |>.congr_deriv (by ring)
      have hd : HasDerivAt (fun x : ℝ => (FiniteKinkGeneratorTubes.blockCenter a.2).re + (1 - 6 * (2 - 2 * x) ^ 2 + 4 * (2 - 2 * x) ^ 3))
          (24 * (2 - 2 * τ₀) * (1 - (2 - 2 * τ₀))) τ₀ :=
        (((((ht.pow 2).const_mul 6).const_sub 1).add ((ht.pow 3).const_mul 4)).const_add (FiniteKinkGeneratorTubes.blockCenter a.2).re).congr_deriv (by ring)
      change HasFDerivAt ((fun x : ℝ => (FiniteKinkGeneratorTubes.blockCenter a.2).re + (1 - 6 * (2 - 2 * x) ^ 2 + 4 * (2 - 2 * x) ^ 3)) ∘ Prod.snd) _ (u₀, τ₀)
      exact hd.comp_hasFDerivAt (u₀, τ₀) hasFDerivAt_snd
    have him2 : HasFDerivAt (fun p : ℝ × ℝ => (G p).2.im)
        ((deriv (collarHeightProf P.r P.D₀) u₀) • ContinuousLinearMap.fst ℝ ℝ ℝ) (u₀, τ₀) := by
      have hfun : (fun p : ℝ × ℝ => (G p).2.im) = fun p => collarHeightProf P.r P.D₀ p.1 := by funext p; rw [hG_poly]; simp
      rw [hfun]
      change HasFDerivAt ((collarHeightProf P.r P.D₀) ∘ Prod.fst) _ (u₀, τ₀)
      exact ((contDiff_collarHeightProf P.r_pos P.D₀_pos P.D₀_le_r).differentiable (by simp) u₀).hasDerivAt.comp_hasFDerivAt
        (u₀, τ₀) hasFDerivAt_fst
    rw [injective_iff_map_eq_zero]; rintro ⟨du, dτ⟩ hv
    have h1 := congrArg (fun D : ℝ × ℝ →L[ℝ] ℝ => D (du, dτ))
      (((Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt.comp (u₀, τ₀) (hGcd.differentiableAt (by simp)).hasFDerivAt).unique hre1)
    have h2 := congrArg (fun D : ℝ × ℝ →L[ℝ] ℝ => D (du, dτ))
      (((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt.comp (u₀, τ₀) (hGcd.differentiableAt (by simp)).hasFDerivAt).unique him2)
    simp only [ContinuousLinearMap.comp_apply, hv, map_zero, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at h1 h2
    have hc1 : 0 < 24 * (2 - 2 * τ₀) * (1 - (2 - 2 * τ₀)) := by nlinarith
    have hc2 : 0 < deriv (collarHeightProf P.r P.D₀) u₀ := deriv_collarHeightProf_pos P.r_pos P.D₀_pos P.D₀_le_r P.D₀_lt_norm hu₀ hu₁.le
    exact Prod.ext ((mul_eq_zero.mp h2.symm).resolve_left hc2.ne') ((mul_eq_zero.mp h1.symm).resolve_left hc1.ne')
  have hev : ∀ᶠ p in 𝓝 (u₀, τ₀), (P.collarCore (polarCoreSource P.r 0 (2 * Real.pi) p)).val = φ (G p) := by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨hu₀, hu₁⟩, ⟨hτlo, hτhi⟩⟩] with p ⟨hp1, hp2⟩
    obtain ⟨hnorm, hpeq⟩ := P.polar_norm_phase hp1.1
    have hrle : P.r ≤ ‖polarCoreSource P.r 0 (2 * Real.pi) p‖ := by rw [hnorm]; exact (le_div_iff₀ hp1.1).mpr (by nlinarith [P.r_pos, hp1.2])
    have hτI : p.2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hp2.1], hp2.2.le⟩
    have hru : P.r / ‖polarCoreSource P.r 0 (2 * Real.pi) p‖ = p.1 := by rw [hnorm]; field_simp [P.r_pos.ne', hp1.1.ne']
    rw [P.collarCore_eq_cylRaw hrle ⟨p.2, hτI⟩ (by rw [hnorm]; exact hpeq)]
    have huI : (⟨P.r / ‖polarCoreSource P.r 0 (2 * Real.pi) p‖,
        div_nonneg P.r_pos.le (P.r_pos.trans_le hrle).le, (div_le_one (P.r_pos.trans_le hrle)).mpr hrle⟩ : unitInterval) =
        ⟨p.1, hp1.1.le, hp1.2.le⟩ := Subtype.ext hru
    rw [huI, P.collarCylRaw_eq_outside 1 ⟨p.1, hp1.1.le, hp1.2.le⟩ ⟨p.2, hτI⟩ hp2.1.le, hφ (G p) (hG_mem hp1 hp2)]
    unfold outsidePiece; congr 1
    change FiniteKinkPlumbing.outsideInclusion _ (P.outsidePoint 1 p.1 p.2 zero_le_one le_rfl hp1.1.le hp1.2.le ⟨hp2.1.le, hp2.2.le⟩) =
      FiniteKinkPlumbing.outsideInclusion _ _
    have ho := P.outsidePoint_coords zero_le_one le_rfl hp1.1.le hp1.2.le ⟨hp2.1.le, hp2.2.le⟩
    have hθ : BoundaryPeriodicFamily.normalAngle P.b (2 - 2 * p.2) 0 0 = Real.pi / 2 := by unfold BoundaryPeriodicFamily.normalAngle; ring
    have hsc : P.sParam 1 p.1 * (normalRadius - P.dParam 1 p.1) = collarHeightProf P.r P.D₀ p.1 := by unfold collarHeightProf sParam dParam; ring
    congr 1; refine Prod.ext (Subtype.ext ho.1) (Subtype.ext ?_)
    rw [ho.2, hθ, hsc]; exact congrArg ((collarHeightProf P.r P.D₀ p.1) • ·) circleExp_halfPi
  exact P.regular_and_off_via_polar hu₀ φ G hGmem hev hGcd hGinj

theorem collarCore_stageRegular_and_off_boundary (z : Plane) :
    letI := S.charts
    ContMDiffAt 𝓘(ℝ, Plane) (𝓡∂ 4) ∞ (fun w => (P.collarCore w).val) z ∧
      Function.Injective (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 4) (fun w => (P.collarCore w).val) z) ∧
      (P.collarCore z).val ∉ physicalBoundary Q 2 := by
  letI := S.charts
  rcases lt_trichotomy ‖z‖ P.r with hlt | heq | hgt
  · have hev : (fun w => (P.collarCore w).val) =ᶠ[𝓝 z] fun w => (joinedCore a w).val := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with w hw
      exact (P.collarCore_disk ⟨w, mem_closedBall_zero_iff.mpr hw.le⟩).trans
        (joinTrack_disk a 1 ⟨w, mem_closedBall_zero_iff.mpr hw.le⟩).symm
    obtain ⟨hcd, hinj⟩ := joinedCore_regular_in_strict_disk S a z hlt
    refine ⟨hcd.congr_of_eventuallyEq hev, ?_, ?_⟩
    · rw [hev.mfderiv_eq]; exact (tangentSpaceCast (𝓡∂ 4) _ _).injective.comp hinj
    · have hzeq : (P.collarCore z).val = (joinedCore a z).val := hev.self_of_nhds
      rw [hzeq]; exact joinTrack_off_physicalBoundary S a 1 z
  · exact P.regular_on_seam_annulus (by linarith [P.hε_pos]) (by linarith [P.D₀_pos]) (heq.symm ▸ P.r_pos)
  · set u₀ := P.r / ‖z‖; set τ₁ := Int.fract (seamPhaseLift 0 z)
    have hzpos : 0 < ‖z‖ := P.r_pos.trans hgt; have hu₀ : 0 < u₀ := div_pos P.r_pos hzpos; have hu₁ : u₀ < 1 := (div_lt_one hzpos).mpr hgt
    have hτ10 : 0 ≤ τ₁ := Int.fract_nonneg _; have hτ11 : τ₁ < 1 := Int.fract_lt_one _
    have hpol_eq_z : ∀ k : ℤ, polarCoreSource P.r 0 (2 * Real.pi) (u₀, τ₁ + k) = z := fun k => by
      rw [(P.polar_norm_phase hu₀).2, show P.r / u₀ = ‖z‖ by dsimp [u₀]; field_simp [P.r_pos.ne', hzpos.ne']]
      have he : eArg (τ₁ + k) = eArg (seamPhaseLift 0 z) := by
        unfold eArg
        rw [show 2 * Real.pi * (τ₁ + k) = 2 * Real.pi * seamPhaseLift 0 z + ((k - ⌊seamPhaseLift 0 z⌋ : ℤ) : ℤ) * (2 * Real.pi) by dsimp [τ₁]; rw [Int.fract]; push_cast; ring,
          Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
      rw [he, seamPhaseLift_reconstruct 0 z]
    have hpol0 : polarCoreSource P.r 0 (2 * Real.pi) (u₀, τ₁) = z := by simpa using hpol_eq_z 0
    have hpolM : polarCoreSource P.r 0 (2 * Real.pi) (u₀, τ₁ - 1) = z := by have h := hpol_eq_z (-1); rwa [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg] at h
    by_cases h1 : τ₁ < P.η_cone
    · have hres := P.regular_on_cone false (u₀ := u₀) (τ₀ := τ₁) hu₀ hu₁ (by simp [ThreeStageSmoothAtlas.jTau, abs_of_nonneg hτ10, h1]); rwa [hpol0] at hres
    · by_cases h2 : 1 - P.η_cone < τ₁
      · have hres := P.regular_on_cone false (u₀ := u₀) (τ₀ := τ₁ - 1) hu₀ hu₁ (by simp only [ThreeStageSmoothAtlas.jTau, Bool.false_eq_true, ite_false, sub_zero]; rw [abs_lt]; constructor <;> linarith); rwa [hpolM] at hres
      · by_cases h3 : |τ₁ - 1 / 2| < P.η_cone
        · have hres := P.regular_on_cone true (u₀ := u₀) (τ₀ := τ₁) hu₀ hu₁ (by simpa [ThreeStageSmoothAtlas.jTau] using h3); rwa [hpol0] at hres
        · rcases lt_or_ge τ₁ (1 / 2) with hloc | hout
          · have hhi : τ₁ < 1 / 2 - P.η_cone / 2 := by have := not_lt.mp h3; rw [abs_of_neg (by linarith)] at this; linarith [P.η_cone_pos]
            have hres := P.regular_on_local (u₀ := u₀) (τ₀ := τ₁) hu₀ hu₁ (by linarith [not_lt.mp h1, P.η_cone_pos]) hhi; rwa [hpol0] at hres
          · have hlo : 1 / 2 < τ₁ := lt_of_le_of_ne hout fun hEq => h3 (by rw [← hEq, sub_self, abs_zero]; exact P.η_cone_pos)
            have hres := P.regular_on_outside (u₀ := u₀) (τ₀ := τ₁) hu₀ hu₁ hlo hτ11; rwa [hpol0] at hres

theorem collarCore_off_boundary (z : Plane) : (P.collarCore z).val ∉ physicalBoundary Q 2 :=
  (P.collarCore_stageRegular_and_off_boundary z).2.2

def collarCoreImmersion (C : OrientedCharts FourSpace (Handle Q)) (hC : RootChartsCompatible S C)
    (hcover : ∀ x : Stage Q 2, x ∉ physicalBoundary Q 2 → x.val ∈ C.regular) :
    ImmersedSurface (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C) P.collarCore where
  source := standardCharts Plane
  image_regular z _ := hcover _ (P.collarCore_off_boundary z)
  smooth z _ := by
    letI := S.charts; letI := S.manifold
    obtain ⟨hg, _, hoff⟩ := P.collarCore_stageRegular_and_off_boundary z
    obtain ⟨hf, _⟩ := hC (P.collarCore z).val (hcover _ hoff)
    change ContDiffAt ℝ ∞ ((fun x : Stage Q 2 => C.chart (P.collarCore z).val.val x.val) ∘ (fun w => (P.collarCore w).val)) z
    exact contMDiffAt_iff_contDiffAt.mp (hf.comp z hg)
  rank_two z _ := by
    letI := S.charts; letI := S.manifold
    obtain ⟨hg, hgr, hoff⟩ := P.collarCore_stageRegular_and_off_boundary z
    obtain ⟨hf, hfr⟩ := hC (P.collarCore z).val (hcover _ hoff)
    have hd : Function.Injective (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, FourSpace)
        ((fun x : Stage Q 2 => C.chart (P.collarCore z).val.val x.val) ∘ (fun w => (P.collarCore w).val)) z) := by
      rw [mfderiv_comp z (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))]
      exact hfr.1.comp hgr
    rwa [mfderiv_eq_fderiv] at hd

end CollarPortParams
end Poincare4D.A9Y
