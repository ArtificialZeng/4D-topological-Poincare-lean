import PCA2SmallData
import PCA2ConeControl

/-! Actual cone membership from preselected uniform geometric control. -/
noncomputable section
set_option autoImplicit false
open Set Metric
namespace Poincare4D.ParentCollarLead
namespace PCA2
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (leftParameter rightParameter)

/-- One geometric threshold for both junctions of a fixed sign. -/
theorem exists_common_control (negative : Bool) : ∃ a : ℝ, 0 < a ∧ ∀ j p ζ,
    ‖p‖ < a → ‖ζ‖ ≤ 1 / 16 →
    |localBaseParam negative j p ζ - portRadius| < 1 / 32 ∧
    |outsideBaseParam j p ζ - portRadius| < 1 / 32 := by
  obtain ⟨a, ha, hF⟩ := exists_radial_control negative false
  obtain ⟨b, hb, hT⟩ := exists_radial_control negative true
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro j p ζ hp hζ
  cases j with
  | false => exact hF p ζ (hp.trans_le (min_le_left _ _)) hζ
  | true => exact hT p ζ (hp.trans_le (min_le_right _ _)) hζ

def controlRadius (negative : Bool) : ℝ := (exists_common_control negative).choose

theorem controlRadius_pos (negative : Bool) : 0 < controlRadius negative :=
  (exists_common_control negative).choose_spec.1

theorem controlRadius_spec (negative j : Bool) (p : RadialParam) (ζ : ℂ)
    (hp : ‖p‖ < controlRadius negative) (hζ : ‖ζ‖ ≤ 1 / 16) :
    |localBaseParam negative j p ζ - portRadius| < 1 / 32 ∧
    |outsideBaseParam j p ζ - portRadius| < 1 / 32 :=
  (exists_common_control negative).choose_spec.2 j p ζ hp hζ

theorem localBaseParam_actual (negative j : Bool) (lam : ℝ → ℝ) (q : ℂ × ℂ) :
    localBaseParam negative j (-q.1.im, lam ‖q.2‖, q.1.re - jTau j) q.2 =
      (jLocalR negative j lam q).1.re := by
  have hx : (⟨jTau j + (q.1.re - jTau j), - -q.1.im⟩ : ℂ) = q.1 := by
    apply Complex.ext <;> dsimp <;> ring
  unfold localBaseParam
  rw [hx]
  simp only [jLocalR, regDepth]

theorem outsideBaseParam_actual (negative j : Bool) (lam : ℝ → ℝ) (q : ℂ × ℂ) :
    outsideBaseParam j (-q.1.im, lam ‖q.2‖, q.1.re - jTau j) q.2 =
      (jOut negative j q).1.re := by
  have hx : jTau j + (q.1.re - jTau j) = q.1.re := by ring
  simp only [outsideBaseParam, jOut, jOutT, hx]

/-- A local port-base radius larger than normalRadius forces the other row to be the small row. -/
theorem local_normal_bounds (negative j : Bool) (lam : ℝ → ℝ) (q : ℂ × ℂ)
    (hD : 0 ≤ -q.1.im) (hb : normalRadius < (jLocalR negative j lam q).1.re) :
    normalRadius - -q.1.im ≤ (jLocalR negative j lam q).1.im ∧
      (jLocalR negative j lam q).1.im ≤ normalRadius - (-q.1.im) / 2 := by
  let σ := (collarBase negative (regDepth lam (-q.1.im) q.2)
    (AffineMap.lineMap (leftParameter negative) (rightParameter negative) (2 * q.1.re), q.2.re)).1
  obtain ⟨h1, h2, _, _, hmin⟩ := collarRadius_bounds hD σ
  cases j with
  | false =>
    change normalRadius < collarRadius1 (-q.1.im) σ at hb
    change normalRadius - -q.1.im ≤ collarRadius2 (-q.1.im) σ ∧ _
    rcases hmin with hbad | hgood
    · exact False.elim (hb.not_ge (hbad.trans (sub_le_self _ (div_nonneg hD (by norm_num)))))
    · exact ⟨h2, hgood⟩
  | true =>
    change normalRadius < collarRadius2 (-q.1.im) σ at hb
    change normalRadius - -q.1.im ≤ collarRadius1 (-q.1.im) σ ∧ _
    rcases hmin with hgood | hbad
    · exact ⟨h1, hgood⟩
    · exact False.elim (hb.not_ge (hbad.trans (sub_le_self _ (div_nonneg hD (by norm_num)))))

theorem jWeightR_bounds (j : Bool) (lam : ℝ → ℝ) (q : ℂ × ℂ) :
    0 ≤ jWeightR j lam q ∧ jWeightR j lam q ≤ 1 := by
  by_cases hd : 0 < regDepth lam (-q.1.im) q.2
  · simp only [jWeightR, ite_eq_left hd]
    have h0 := Real.smoothTransition.nonneg (2 * jSide j * (q.1.re - jTau j) / regDepth lam (-q.1.im) q.2)
    have h1 := Real.smoothTransition.le_one (2 * jSide j * (q.1.re - jTau j) / regDepth lam (-q.1.im) q.2)
    constructor <;> linarith
  · simp only [jWeightR, ite_eq_right hd]
    split_ifs <;> norm_num

/-- The normal row retains the true-depth boundary estimate throughout the blend. -/
theorem cone_normal_bounds (negative j : Bool) (lam : ℝ → ℝ) (η : ℝ) (q : ℂ × ℂ)
    (hD : 0 ≤ -q.1.im) (hb : normalRadius < (jLocalR negative j lam q).1.re) :
    normalRadius - -q.1.im ≤ (jPolarR2 negative j lam η q).1.im ∧
      (jPolarR2 negative j lam η q).1.im ≤ normalRadius - (-q.1.im) / 2 := by
  obtain ⟨hl, hu⟩ := local_normal_bounds negative j lam q hD hb
  obtain ⟨hw0, hw1⟩ := jWeightR_bounds j lam q
  have hn : (jPolarR2 negative j lam η q).1.im =
      (1 - jWeightR j lam q) * (jLocalR negative j lam q).1.im +
        jWeightR j lam q * (normalRadius - -q.1.im) := by
    simp [jPolarR2, jLocalR2, jOut]
    ring
  rw [hn]
  constructor <;> nlinarith [
    mul_nonneg (sub_nonneg.mpr hw1) (sub_nonneg.mpr hl),
    mul_nonneg (sub_nonneg.mpr hw1) (sub_nonneg.mpr hu), mul_nonneg hw0 hD]

/-- The port normal has boundary norm exactly at true depth zero. -/
theorem cone_normal_boundary (negative j : Bool) (lam : ℝ → ℝ) (η : ℝ) (q : ℂ × ℂ)
    (hD : 0 ≤ -q.1.im) (hDn : -q.1.im ≤ normalRadius)
    (hb : normalRadius < (jLocalR negative j lam q).1.re) :
    |(jPolarR2 negative j lam η q).1.im| = normalRadius ↔ q.1.im = 0 := by
  obtain ⟨hl, hu⟩ := cone_normal_bounds negative j lam η q hD hb
  have hn : 0 ≤ (jPolarR2 negative j lam η q).1.im := (sub_nonneg.mpr hDn).trans hl
  rw [abs_of_nonneg hn]
  constructor
  · intro he
    rw [he] at hu
    have hn' : 0 ≤ q.1.im := by linarith only [hu]
    exact le_antisymm (neg_nonneg.mp hD) hn'
  · intro he
    simp only [he, neg_zero, zero_div, sub_zero] at hl hu
    exact le_antisymm hu hl

/-- Geometric control of the two unblended rows, exposed for the boundary/separation proofs. -/
theorem cone_original_rows {negative : Bool} {δ ρ ε₀ η₁ : ℝ}
    (P : SmallPreparation negative δ ρ ε₀ η₁)
    (hscale : P.data.η ≤ controlRadius negative / 2) (j : Bool) (q : ℂ × ℂ)
    (hq : q ∈ parentSide δ P.data.ε)
    (hlo : 0 ≤ jSide j * (q.1.re - jTau j)) (hhi : jSide j * (q.1.re - jTau j) < P.data.η) :
    |(jLocalR negative j P.data.lam q).1.re - portRadius| < 1 / 32 ∧
      |(jOut negative j q).1.re - portRadius| < 1 / 32 := by
  let η := P.data.η
  let κ := P.data.κ
  let lam := P.data.lam
  let D := -q.1.im
  have hη : 0 < η := P.data.η_pos
  have hD : 0 ≤ D := neg_nonneg.mpr hq.2
  have hDε : D < P.data.ε := (neg_le_abs _).trans_lt hq.1.1
  have hκ : κ < η / 16 := by
    have h := (div_lt_iff₀ hη).mp P.kappa_bound
    change P.data.κ < P.data.η / 16
    nlinarith [h]
  have hell : 0 ≤ lam ‖q.2‖ := profile_nonneg P.data.profile _
  have hellκ : lam ‖q.2‖ ≤ κ := P.data.profile.2.2.2.2 _
  have hx : |q.1.re - jTau j| < η := by
    cases j with
    | false =>
      simp only [jSide, Bool.false_eq_true, ↓reduceIte, one_mul] at hlo hhi
      rw [abs_of_nonneg hlo]
      exact hhi
    | true =>
      simp only [jSide, ↓reduceIte, neg_one_mul] at hlo hhi
      rw [abs_of_nonpos (by linarith)]
      exact hhi
  have hp : ‖((D, lam ‖q.2‖, q.1.re - jTau j) : RadialParam)‖ < controlRadius negative := by
    have hpη : ‖((D, lam ‖q.2‖, q.1.re - jTau j) : RadialParam)‖ < η := by
      simp only [Prod.norm_def, Real.norm_eq_abs, max_lt_iff]
      exact ⟨by rw [abs_of_nonneg hD]; linarith [P.epsilon_bound],
        by rw [abs_of_nonneg hell]; linarith, hx⟩
    exact hpη.trans_le (hscale.trans (by linarith [controlRadius_pos negative]))
  have hζ : ‖q.2‖ ≤ 1 / 16 := hq.1.2.1.le.trans P.data.ε_small
  obtain ⟨hl, ho⟩ := controlRadius_spec negative j _ q.2 hp hζ
  rw [localBaseParam_actual] at hl
  rw [outsideBaseParam_actual negative j lam q] at ho
  exact ⟨hl, ho⟩

/-- Uniform scalar radial bounds for every parent cone point; no core exclusion is necessary. -/
theorem cone_polar_bounds {negative : Bool} {δ ρ ε₀ η₁ : ℝ}
    (P : SmallPreparation negative δ ρ ε₀ η₁)
    (hscale : P.data.η ≤ controlRadius negative / 2) (j : Bool) (q : ℂ × ℂ)
    (hq : q ∈ parentSide δ P.data.ε)
    (hlo : 0 ≤ jSide j * (q.1.re - jTau j)) (hhi : jSide j * (q.1.re - jTau j) < P.data.η) :
    normalRadius < (jPolarR2 negative j P.data.lam P.data.η q).1.re ∧
    (jPolarR2 negative j P.data.lam P.data.η q).1.re < 1 / 2 ∧
    |(jPolarR2 negative j P.data.lam P.data.η q).1.im| ≤ normalRadius := by
  let η := P.data.η
  let κ := P.data.κ
  let lam := P.data.lam
  let D := -q.1.im
  have hη : 0 < η := P.data.η_pos
  have hD : 0 ≤ D := neg_nonneg.mpr hq.2
  have hDε : D < P.data.ε := (neg_le_abs _).trans_lt hq.1.1
  have hκ : κ < η / 16 := by
    have h := (div_lt_iff₀ hη).mp P.kappa_bound
    change P.data.κ < P.data.η / 16
    nlinarith [h]
  have hell : 0 ≤ lam ‖q.2‖ := profile_nonneg P.data.profile _
  have hellκ : lam ‖q.2‖ ≤ κ := P.data.profile.2.2.2.2 _
  have hx : |q.1.re - jTau j| < η := by
    cases j with
    | false =>
      simp only [jSide, Bool.false_eq_true, ↓reduceIte, one_mul] at hlo hhi
      rw [abs_of_nonneg hlo]
      exact hhi
    | true =>
      simp only [jSide, ↓reduceIte, neg_one_mul] at hlo hhi
      rw [abs_of_nonpos (by linarith)]
      exact hhi
  have hp : ‖((D, lam ‖q.2‖, q.1.re - jTau j) : RadialParam)‖ < controlRadius negative := by
    have hpη : ‖((D, lam ‖q.2‖, q.1.re - jTau j) : RadialParam)‖ < η := by
      simp only [Prod.norm_def, Real.norm_eq_abs, max_lt_iff]
      exact ⟨by rw [abs_of_nonneg hD]; linarith [P.epsilon_bound],
        by rw [abs_of_nonneg hell]; linarith, hx⟩
    exact hpη.trans_le (hscale.trans (by linarith [controlRadius_pos negative]))
  have hζ : ‖q.2‖ ≤ 1 / 16 := hq.1.2.1.le.trans P.data.ε_small
  obtain ⟨hl, ho⟩ := controlRadius_spec negative j _ q.2 hp hζ
  rw [localBaseParam_actual] at hl
  rw [outsideBaseParam_actual negative j lam q] at ho
  obtain ⟨hll, hlu⟩ := abs_lt.mp hl
  obtain ⟨hol, hou⟩ := abs_lt.mp ho
  have hb : normalRadius < (jLocalR negative j lam q).1.re := by norm_num [normalRadius, portRadius] at *; linarith
  obtain ⟨hnlo, hnhi⟩ := local_normal_bounds negative j lam q hD hb
  have hdiff0 : 0 ≤ regDepth lam D q.2 - D := by
    have hd : D ≤ regDepth lam D q.2 := by
      calc D = Real.sqrt (D ^ 2) := (Real.sqrt_sq hD).symm
           _ ≤ Real.sqrt (D ^ 2 + lam ‖q.2‖ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (lam ‖q.2‖)])
    linarith
  have hdiffκ : regDepth lam D q.2 - D ≤ κ := by linarith [regDepth_le_add P.data.profile hD q.2]
  have hc0 := Real.smoothTransition.nonneg (2 - 2 * |q.1.re - jTau j| / η)
  have hc1 := Real.smoothTransition.le_one (2 - 2 * |q.1.re - jTau j| / η)
  have hcut : 0 ≤ jCut η (q.1.re - jTau j) * (regDepth lam D q.2 - D) ∧
      jCut η (q.1.re - jTau j) * (regDepth lam D q.2 - D) ≤ κ := by
    exact ⟨mul_nonneg hc0 hdiff0,
      (mul_le_mul_of_nonneg_right hc1 hdiff0).trans (by simpa using hdiffκ)⟩
  have hκ32 : κ < 1 / 32 := by
    have hc := P.eta_cap
    norm_num [etaCap] at hc
    linarith
  have hLc : normalRadius < (jLocalR2 negative j lam η q).1.re := by
    change normalRadius < (jLocalR negative j lam q).1.re - _
    norm_num [normalRadius, portRadius] at *
    linarith [hcut.2]
  have hLu : (jLocalR2 negative j lam η q).1.re < 1 / 2 := by
    change (jLocalR negative j lam q).1.re - _ < 1 / 2
    norm_num [portRadius] at hlu
    linarith [hcut.1]
  have hOc : normalRadius < (jOut negative j q).1.re := by norm_num [normalRadius, portRadius] at *; linarith
  have hOu : (jOut negative j q).1.re < 1 / 2 := by norm_num [portRadius] at hou; linarith
  obtain ⟨hw0, hw1⟩ := jWeightR_bounds j lam q
  have hbase : (jPolarR2 negative j lam η q).1.re =
      (1 - jWeightR j lam q) * (jLocalR2 negative j lam η q).1.re + jWeightR j lam q * (jOut negative j q).1.re := by
    simp [jPolarR2]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hbase]
    exact comb_gt hLc hOc hw0 hw1
  · rw [hbase]
    exact comb_lt hLu hOu hw0 hw1
  · have hnormal : (jPolarR2 negative j lam η q).1.im =
        (1 - jWeightR j lam q) * (jLocalR negative j lam q).1.im + jWeightR j lam q * (normalRadius - D) := by
      simp [jPolarR2, jLocalR2, jOut]
      ring
    have hDn : D ≤ normalRadius := by
      have hc := P.eta_cap
      norm_num [etaCap, normalRadius] at *
      linarith [P.epsilon_bound]
    have hn0 : 0 ≤ (jLocalR negative j lam q).1.im := le_trans (sub_nonneg.mpr hDn) hnlo
    have hn1 : (jLocalR negative j lam q).1.im ≤ normalRadius := hnhi.trans (sub_le_self _ (div_nonneg hD (by norm_num)))
    rw [hnormal, abs_le]
    constructor <;> nlinarith [mul_nonneg hw0 (sub_nonneg.mpr hDn),
      mul_nonneg (sub_nonneg.mpr hw1) hn0,
      mul_nonneg (sub_nonneg.mpr hw1) (sub_nonneg.mpr hn1), mul_nonneg hw0 hD]

theorem cone_membership {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ρ ε₀ η₁ : ℝ}
    (P : SmallPreparation (sign k) (ExplicitFiniteGeneratorTubes.radius sign k) ρ ε₀ η₁)
    (hscale : P.data.η ≤ controlRadius (sign k) / 2) (j : Bool) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) P.data.ε)
    (hlo : 0 ≤ jSide j * (q.1.re - jTau j)) (hhi : jSide j * (q.1.re - jTau j) < P.data.η) :
    jDisk (sign k) (FiniteKinkPorts.center (k, j)) (jPolarR2 (sign k) j P.data.lam P.data.η q) ∈ cReg (k, j) := by
  obtain ⟨hl, hu, hn⟩ := cone_polar_bounds P hscale j q hq hlo hhi
  exact disk_mem_of_polar (sign k) j k _ hl hu hn

end PCA2
end Poincare4D.ParentCollarLead
