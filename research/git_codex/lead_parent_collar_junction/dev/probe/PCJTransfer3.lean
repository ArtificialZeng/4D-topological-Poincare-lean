import PCJWeight2

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas

private theorem pcj_strip_formula3 (negative j : Bool) (lam : ℝ → ℝ) (η : ℝ) (q : ℂ × ℂ)
    (hW : 0 < regDepth lam (-q.1.im) q.2) (v : ℂ × ℂ) :
    pcjStripD2 (2 * jRL negative) j (pcjConeY2 j lam q) (pcjDepthT2 lam q) (pcjCutoffT2 j lam η q) v =
      pcjLocalD2 negative j (pcjCutoffT2 j lam η q) v +
      (1 - Real.smoothTransition (pcjConeY2 j lam q)) •
        (mB j v - pcjLocalD2 negative j (pcjCutoffT2 j lam η q) v) +
      (-(stD (pcjConeY2 j lam q) / regDepth lam (-q.1.im) q.2) *
        (2 * jSide j * v.1.re + pcjConeY2 j lam q * pcjDepthT2 lam q * v.1.im)) •
      (((⟨jSide j * (2 * jRL negative - 3 / 2) * (q.1.re - jTau j) + regDepth lam (-q.1.im) q.2, 0⟩ : ℂ), 0) : ℂ × ℂ) := by
  cases j <;> refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
  all_goals simp [pcjStripD2, pcjLocalD2, mB, pcjSlope, pcjConeY2, jSide, jTau] <;>
    field_simp [hW.ne'] <;> ring

/-- Actual coercivity packet; all constants precede delta and the profile. -/
theorem pcj_actual_uniform_packet3 (negative : Bool) {ρ : ℝ} (hρ : ρ < 1 / 16) :
    ∃ η c p : ℝ, 0 < η ∧ η ≤ 1 / 32 ∧ 0 < c ∧ 0 < p ∧ p ≤ 1 ∧
      ∀ j : Bool, ∀ (δ : ℝ) (lam : ℝ → ℝ) (L κ : ℝ), 0 < δ → δ < ρ →
        IsProfile lam δ L κ → L ≤ c → κ ≤ c * η →
        ContDiffOn ℝ ∞ (jPolarR2 negative j lam η) (jBoxR2 j δ ρ η) ∧
        ∀ q ∈ jBoxR2 j δ ρ η ∩ {q | q.1.im ≤ 0}, ∀ v,
          p / 16 * nsq v ≤ jPair p j (fderiv ℝ (jPolarR2 negative j lam η) q v) v := by
  let a := 2 * jRL negative
  have ha : 1 / 2 ≤ a := by dsimp [a]; linarith [(jRL_bounds negative).1]
  have ha2 : 0 ≤ a + 2 := by linarith
  have hB := jB_nonneg
  let C := 1 + (a + 2) * jB
  have hC : 1 ≤ C := by dsimp [C]; nlinarith [mul_nonneg ha2 hB]
  let p := 1 / (2 * C ^ 2)
  have hp0 : 0 < p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := by dsimp [p]; apply (div_le_one (by positivity)).2; nlinarith
  obtain ⟨B, hBcut, hCut⟩ := pcj_cutoff_bound
  let Ke := 5 + 16 * jB
  let Kc := 3 + 4 * B + (a + 6) * jB
  have hKe : 0 < Ke := by dsimp [Ke]; positivity
  have hKc : 0 < Kc := by
    dsimp [Kc]
    have ha6 : 0 ≤ a + 6 := by linarith
    nlinarith [mul_nonneg ha6 hB]
  let ε := p / (128 * Ke)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨r0, hr0, hsoft0⟩ := pcj_joint_uniform2 negative false hρ hε
  obtain ⟨r1, hr1, hsoft1⟩ := pcj_joint_uniform2 negative true hρ hε
  let r := min r0 r1
  have hr : 0 < r := lt_min hr0 hr1
  have hsoft : ∀ j : Bool, ∀ (q : ℂ × ℂ) (W : ℝ),
      ‖q.1 - (jTau j : ℂ)‖ < r → |W| < r → ‖q.2‖ ≤ ρ →
      pcjJetReg2 (q, W) ∈ goodL negative ∧ q ∈ goodB j ∧
      ‖fderiv ℝ (pcjLocalJet2 negative j) (q, W) - pcjJetA2 negative j‖ ≤ ε ∧
      ‖fderiv ℝ (jOut negative j) q - LB negative j‖ ≤ ε := by
    intro j q W hq hW hζ
    cases j
    · exact hsoft0 q W (hq.trans_le (min_le_left _ _)) (hW.trans_le (min_le_left _ _)) hζ
    · exact hsoft1 q W (hq.trans_le (min_le_right _ _)) (hW.trans_le (min_le_right _ _)) hζ
  obtain ⟨cs, hcs, hcsC, _, hcsBudget⟩ := pcj_exists_strip_threshold2 ha
  let c := min cs (p / (128 * Kc))
  have hc : 0 < c := lt_min hcs (by positivity)
  have hc1 : c ≤ 1 := (min_le_left _ _).trans (hcsC.trans (by norm_num [pcjC]))
  have hcBudget : c * (a + 2) * jB ≤ 1 / 16 := by
    calc
      _ ≤ cs * (a + 2) * jB := by gcongr; exact min_le_left _ _
      _ ≤ _ := hcsBudget
  let η := min (r / 8) pcjEta
  have hη : 0 < η := lt_min (by positivity) pcj_constants.1
  have hη32 : η ≤ 1 / 32 := (min_le_right _ _).trans pcj_constants.2.1
  have hηr : 2 * η < r := by have hh := min_le_left (r / 8) pcjEta; dsimp [η]; linarith
  refine ⟨η, c, p, hη, hη32, hc, hp0, hp1, ?_⟩
  intro j δ lam L κ hδ hδρ hp hL hκ
  have hkη : κ ≤ η := by nlinarith
  have hNear : ∀ q ∈ jBoxR2 j δ ρ η,
      ‖q.1 - (jTau j : ℂ)‖ < r ∧ |regDepth lam (-q.1.im) q.2| < r := by
    intro q hq
    constructor
    · have hn := Complex.norm_le_abs_re_add_abs_im (q.1 - (jTau j : ℂ))
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero] at hn
      linarith [hq.1, hq.2.1]
    · rw [abs_of_nonneg (pcj_regDepth_nonneg _ _ _)]
      have hb := pcj_regDepth_le hp (-q.1.im) q.2
      rw [abs_neg] at hb
      linarith [hq.2.1]
  have hGeom : ∀ q ∈ jBoxR2 j δ ρ η,
      pcjRegPoint lam q ∈ goodL negative ∧ q ∈ goodB j ∧
      ‖fderiv ℝ (pcjLocalJet2 negative j) (pcjProfileLift2 lam q) - pcjJetA2 negative j‖ ≤ ε ∧
      ‖fderiv ℝ (jOut negative j) q - LB negative j‖ ≤ ε := by
    intro q hq
    have hs := hsoft j q (regDepth lam (-q.1.im) q.2) (hNear q hq).1 (hNear q hq).2 hq.2.2.1.le
    simpa only [pcjJetReg2_apply, pcjRegPoint, pcjProfileLift2] using hs
  have hsmooth : ContDiffOn ℝ ∞ (jPolarR2 negative j lam η) (jBoxR2 j δ ρ η) := by
    intro q hq
    exact (pcj_cda_jPolarR2 negative j hη hδ hp (pcj_regDepth_pos hp hq)
      (hGeom q hq).1 (hGeom q hq).2.1).contDiffWithinAt
  refine ⟨hsmooth, ?_⟩
  intro q hq v
  let W := regDepth lam (-q.1.im) q.2
  let y := pcjConeY2 j lam q
  let t := pcjDepthT2 lam q
  let u := pcjCutoffT2 j lam η q
  have hW : 0 < W := pcj_regDepth_pos hp hq.1
  have hW0 : regDepth lam (-q.1.im) q.2 ≠ 0 := hW.ne'
  have hu : 0 ≤ u ∧ u ≤ 1 := pcj_effective_ratio hp hq.1 hq.2
  have hE := pcj_strip_budget2 ha (le_refl a) hcBudget hp hη hκ hq.1 hq.2
  have hcr : |pcjCr a y u| ≤ C := pcj_cr_bound ha (le_refl a) hu.1 hu.2 hB (stD_le_jB y)
  have hm := pcj_strip_coercive2 ha hC hp0 (le_refl p) hcr hE j v
  have hlocal := pcj_local_error_bound2 negative j hδ hη hp hε.le hBcut hκ hq.1 hq.2
    (hGeom q hq.1).1 (hGeom q hq.1).2.2.1 (hCut η hη j q) v
  have hout : ‖fderiv ℝ (jOut negative j) q v - mB j v‖ ≤ ε * ‖v‖ := by
    have h := (fderiv ℝ (jOut negative j) q - LB negative j).le_opNorm v
    have he := (mul_le_mul_of_nonneg_right (hGeom q hq.1).2.2.2 (norm_nonneg v))
    simpa only [sub_apply, LB_apply] using h.trans he
  have hT := pcj_joint_taylor2 negative j hρ (hsoft j) q W (hNear q hq.1).1 (hNear q hq.1).2 hq.1.2.2.1.le
  have hweight := pcj_weight_deriv_bound2 (j := j) hδ hp hq.1 hq.2 v
  have hwformula := pcj_weight_deriv2 (j := j) hδ hp hW v
  have herror : |jPair p j (fderiv ℝ (jPolarR2 negative j lam η) q v - pcjStripD2 a j y t u v) v| ≤ p / 16 * nsq v := by
    have hmod := pcj_strip_formula3 negative j lam η q hW v
    have hActive : stD y ≠ 0 → ‖q.1 - (jTau j : ℂ)‖ ≤ 2 * W := by
      intro hd
      have hy := stD_support hd
      have hSX : 0 ≤ jSide j * (q.1.re - jTau j) := by
        have hh := (le_div_iff₀ hW).mp hy.1
        nlinarith
      have hAbs : |q.1.re - jTau j| = jSide j * (q.1.re - jTau j) := by
        have hh : |q.1.re - jTau j| = |jSide j * (q.1.re - jTau j)| := by rw [abs_mul, abs_jSide, one_mul]
        rw [hh, abs_of_nonneg hSX]
      have hUpper : 2 * jSide j * (q.1.re - jTau j) ≤ W := (div_le_one hW).mp hy.2
      have hDepth := pcj_depth_le lam (-q.1.im) q.2
      rw [abs_neg] at hDepth
      have hn := Complex.norm_le_abs_re_add_abs_im (q.1 - (jTau j : ℂ))
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero] at hn
      rw [hAbs] at hn
      nlinarith
    have hCore : stD y ≠ 0 → ‖jOut negative j q - pcjLocalJet2 negative j (q, W) -
        ((⟨jSide j * (a - 3 / 2) * (q.1.re - jTau j) + W, 0⟩ : ℂ), 0)‖ ≤ 4 * ε * W := by
      intro hd
      have hn : max ‖q.1 - (jTau j : ℂ)‖ |W| ≤ 2 * W := by
        rw [abs_of_pos hW]
        exact max_le (hActive hd) (by linarith)
      exact hT.trans (by nlinarith)
    let base : ℂ × ℂ := (1, 0)
    let J : ℂ × ℂ := ((⟨jSide j * (a - 3 / 2) * (q.1.re - jTau j) + W, 0⟩ : ℂ), 0)
    let A0 := pcjLocalD2 negative j u v
    let EL := fderiv ℝ (jLocalR2 negative j lam η) q v - A0
    let EB := fderiv ℝ (jOut negative j) q v - mB j v
    let EJ := jOut negative j q - jLocalR2 negative j lam η q - J
    let w := jWeightR j lam q
    let dw := fderiv ℝ (jWeightR j lam) q v
    let dW := fderiv ℝ (fun z : ℂ × ℂ => regDepth lam (-z.1.im) z.2) q v
    let dwn := -(stD y / W) * (2 * jSide j * v.1.re + y * t * v.1.im)
    let Aerr := ε * (1 + L) + L + 2 * B * c
    have hL0 := pcj_L_nonneg hp
    have hL1 : L ≤ 1 := hL.trans hc1
    have hLE : ‖EL‖ ≤ Aerr * ‖v‖ := hlocal
    have hBE : ‖EB‖ ≤ ε * ‖v‖ := hout
    have hwf : dw = -(stD y / W) * (2 * jSide j * v.1.re - y * dW) := hwformula
    have hwEq : w = 1 - Real.smoothTransition y := by dsimp [w, jWeightR]; rw [if_pos hW]; rfl
    have hw0 : 0 ≤ w := by rw [hwEq]; linarith [Real.smoothTransition.le_one y]
    have hw1 : w ≤ 1 := by rw [hwEq]; linarith [Real.smoothTransition.nonneg y]
    have hSmul : ‖w • (EB - EL)‖ ≤ |w| * (‖EB‖ + ‖EL‖) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg w)
    have hBase : ‖EL + w • (EB - EL)‖ ≤ (2 * Aerr + ε) * ‖v‖ := by
      calc
        _ ≤ ‖EL‖ + ‖w • (EB - EL)‖ := norm_add_le _ _
        _ ≤ ‖EL‖ + |w| * (‖EB‖ + ‖EL‖) := add_le_add (le_refl ‖EL‖) hSmul
        _ ≤ Aerr * ‖v‖ + 1 * (ε * ‖v‖ + Aerr * ‖v‖) := by rw [abs_of_nonneg hw0]; gcongr
        _ = _ := by ring
    have hProducts : |dw| * ‖EJ‖ + |dw - dwn| * ‖J‖ ≤
        (jB * (3 + L) * (4 * ε + c) + jB * L * (a + 2)) * ‖v‖ := by
      by_cases hd : stD y = 0
      · have hdw : dw = 0 := by rw [hwf, hd] <;> ring
        have hdn : dwn = 0 := by dsimp [dwn]; rw [hd] <;> ring
        rw [hdw, hdn]
        simp only [sub_self, abs_zero, zero_mul, zero_add]
        positivity
      have hy := stD_support hd
      have hy0 := hy.1
      have hy1 := hy.2
      let φ := jCut η (q.1.re - jTau j)
      let R := (1 - φ) * (W + q.1.im)
      have hφ0 : 0 ≤ φ := Real.smoothTransition.nonneg _
      have hφ1 : φ ≤ 1 := Real.smoothTransition.le_one _
      have hDle := pcj_depth_le lam (-q.1.im) q.2
      rw [abs_of_nonneg (neg_nonneg.mpr hq.2)] at hDle
      have hRn : 0 ≤ R := mul_nonneg (sub_nonneg.mpr hφ1) (by linarith)
      have hR : |R| ≤ c * W := by
        rw [abs_of_nonneg hRn]
        by_cases hφ : φ = 1
        · dsimp [R]; rw [hφ]; simp; positivity
        · have hgap := pcj_active_ratio_gap2 hp hη hq.1 hq.2 hd hφ
          have hcR : κ / η ≤ c := (div_le_iff₀ hη).2 hκ
          have heR : R = (u - t) * W := by
            dsimp [R, φ, u, t, pcjCutoffT2, pcjDepthT2, W]
            field_simp [hW.ne', hW0]
            <;> ring
          rw [heR]
          exact mul_le_mul_of_nonneg_right (hgap.2.trans hcR) hW.le
      have hLH : jLocalR2 negative j lam η q - pcjLocalJet2 negative j (q, W) = R • base := by
        rw [pcj_local_jet_identity2]
        change (pcjLocalJet2 negative j (q, W) + ((⟨R, 0⟩ : ℂ), 0)) -
          pcjLocalJet2 negative j (q, W) = R • base
        have hcancel (z z' : ℂ × ℂ) : z + z' - z = z' := by abel
        rw [hcancel]
        refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
        all_goals simp [base] <;> ring
      have hLHn : ‖jLocalR2 negative j lam η q - pcjLocalJet2 negative j (q, W)‖ ≤ c * W := by
        rw [hLH, norm_smul]
        simpa [base, Prod.norm_def, Real.norm_eq_abs] using hR
      have hEJ : ‖EJ‖ ≤ (4 * ε + c) * W := by
        have he : EJ = (jOut negative j q - pcjLocalJet2 negative j (q, W) - J) -
            (jLocalR2 negative j lam η q - pcjLocalJet2 negative j (q, W)) := by dsimp [EJ]; abel
        rw [he]
        exact (norm_sub_le _ _).trans (by nlinarith [hCore hd, hLHn])
      let k := 1 + (a - 3 / 2) * y / 2
      have hk0 : 0 ≤ k := by dsimp [k]; nlinarith
      have hk1 : k ≤ a + 2 := by dsimp [k]; rcases le_total a (3 / 2) with h | h <;> nlinarith
      have hJrep : J = (W * k) • base := by
        refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
        all_goals simp [J, k, y, pcjConeY2, base, W] <;> field_simp [hW.ne', hW0] <;> ring
      have hJn : ‖J‖ ≤ (a + 2) * W := by
        rw [hJrep, norm_smul]
        simpa [base, Prod.norm_def, Real.norm_eq_abs, abs_mul, abs_of_pos hW, abs_of_nonneg hk0, mul_comm] using
          mul_le_mul_of_nonneg_left hk1 hW.le
      have hDiff : |dw - dwn| ≤ (jB / W) * (L * ‖v‖) := by
        have he : dw - dwn = (stD y / W) * y * (dW + t * v.1.im) := by rw [hwf]; dsimp [dwn] <;> ring
        have hdn := pcj_depth_remainder2 hδ hp hW v
        rw [he, abs_mul, abs_of_nonneg (mul_nonneg (div_nonneg (stD_nonneg y) hW.le) hy0)]
        calc
          _ ≤ (jB / W) * 1 * (L * ‖v‖) := by gcongr; exact stD_le_jB y
          _ = _ := by ring
      have hP1 : |dw| * ‖EJ‖ ≤ jB * (3 + L) * (4 * ε + c) * ‖v‖ := by
        calc
          _ ≤ ((jB / W) * ((3 + L) * ‖v‖)) * ((4 * ε + c) * W) :=
            mul_le_mul hweight hEJ (norm_nonneg _) (by positivity)
          _ = _ := by field_simp [hW.ne', hW0] <;> ring
      have hP2 : |dw - dwn| * ‖J‖ ≤ jB * L * (a + 2) * ‖v‖ := by
        calc
          _ ≤ ((jB / W) * (L * ‖v‖)) * ((a + 2) * W) := mul_le_mul hDiff hJn (norm_nonneg _) (by positivity)
          _ = _ := by field_simp [hW.ne', hW0] <;> ring
      nlinarith
    have hmEq : pcjStripD2 a j y t u v = A0 + w • (mB j v - A0) + dwn • J := by
      rw [hwEq]
      exact hmod
    have heVec : fderiv ℝ (jPolarR2 negative j lam η) q v - pcjStripD2 a j y t u v =
        EL + w • (EB - EL) + dw • EJ + (dw - dwn) • J := by
      rw [pcj_fderiv_blend negative j hη hδ hp hW (hGeom q hq.1).1 (hGeom q hq.1).2.1, hmEq]
      simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply]
      dsimp [EL, EB, EJ, dw, w]
      module
    have hN : ‖fderiv ℝ (jPolarR2 negative j lam η) q v - pcjStripD2 a j y t u v‖ ≤
        (2 * Aerr + ε + jB * (3 + L) * (4 * ε + c) + jB * L * (a + 2)) * ‖v‖ := by
      rw [heVec]
      have ht1 := norm_add_le (EL + w • (EB - EL)) (dw • EJ)
      have ht2 := norm_add_le (EL + w • (EB - EL) + dw • EJ) ((dw - dwn) • J)
      simp only [norm_smul, Real.norm_eq_abs] at ht1 ht2
      nlinarith [hBase, hProducts]
    have hA : Aerr ≤ 2 * ε + (1 + 2 * B) * c := by
      have he := mul_le_mul_of_nonneg_left (by linarith : 1 + L ≤ 2) hε.le
      dsimp [Aerr]
      nlinarith
    have hP : jB * (3 + L) * (4 * ε + c) ≤ 4 * jB * (4 * ε + c) := by
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith : 3 + L ≤ 4) hB)
        (by positivity : 0 ≤ 4 * ε + c)
      simpa only [mul_comm jB (4 : ℝ)] using hh
    have hQ : jB * L * (a + 2) ≤ jB * c * (a + 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL hB) ha2
    have hConstants : 2 * Aerr + ε + jB * (3 + L) * (4 * ε + c) + jB * L * (a + 2) ≤ Ke * ε + Kc * c := by
      dsimp [Ke, Kc]
      nlinarith
    have heBudget : Ke * ε = p / 128 := by dsimp [ε]; field_simp [hKe.ne'] <;> ring
    have hcBudget2 : Kc * c ≤ p / 128 := by
      calc
        _ ≤ Kc * (p / (128 * Kc)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hKc.le
        _ = _ := by field_simp [hKc.ne'] <;> ring
    have hNB : ‖fderiv ℝ (jPolarR2 negative j lam η) q v - pcjStripD2 a j y t u v‖ ≤ (p / 64) * ‖v‖ :=
      hN.trans (mul_le_mul_of_nonneg_right (by linarith [heBudget, hcBudget2]) (norm_nonneg v))
    calc
      _ ≤ 4 * ‖fderiv ℝ (jPolarR2 negative j lam η) q v - pcjStripD2 a j y t u v‖ * ‖v‖ := abs_jPair_le hp0.le hp1 j _ v
      _ ≤ 4 * ((p / 64) * ‖v‖) * ‖v‖ := by gcongr
      _ ≤ _ := by nlinarith [norm_sq_le_nsq v]

  rw [jPair_sub] at herror
  have hneg := neg_abs_le (jPair p j (fderiv ℝ (jPolarR2 negative j lam η) q v) v -
    jPair p j (pcjStripD2 a j y t u v) v)
  nlinarith [hm]

end Poincare4D.ParentCollarLead
