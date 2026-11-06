import TwistedFramingTarget

/-!
# CL-ACTUAL-TWISTED-LONGITUDE-FRAMING: proofs

The original inward collar normal `collarNormal u = normalG (sOf u)` (`WhiteheadSpanningDiskTubeCollar`) is, on the
whole unwrapped circle, `conj (normalG σ) = e^{i(c σ - π)}`. The correction `c` is
`AI (ΘI σ) - arg (WI (ΘI σ))` up to the middle of hook A and `arg (WI (ΘIII σ)) - AI (ΘIII σ)` after it. It vanishes
at the ends of the period, so it descends to a continuous function on the circle. Hence
`relativeFrame σ = e^{2iσ} · e^{i(c - π)} = e^{iψ σ}` with `ψ σ = 2σ - π + c`, and `ψ (σ + 2π) = ψ σ + 4π`. A
continuous rotation `φ` would make `(φ σ - ψ σ) / 2π` a continuous integer-valued function that drops by `2` over a
period. The intermediate value theorem excludes that.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTwistedLongitudeFraming

open Set Metric Topology Real
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualTwistedClaspDisk (twistedLongitude)

/-! ### The direction of the arc core -/

theorem WI_mem_slitPlane (θ : ℝ) : WI θ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases h : 0 < (WI θ).re
  · exact Or.inl h
  · right
    have := WI_re_add_im θ
    intro h0
    rw [h0] at this
    linarith [not_lt.1 h]

/-- The argument of the arc-I core direction. -/
def omegaI (θ : ℝ) : ℝ := Complex.arg (WI θ)

theorem continuous_omegaI : Continuous omegaI :=
  continuous_iff_continuousAt.2 fun θ =>
    (Complex.continuousAt_arg (WI_mem_slitPlane θ)).comp continuous_WI.continuousAt

theorem unitWI_eq_exp (θ : ℝ) : unitWI θ = Complex.exp ((omegaI θ : ℂ) * Complex.I) := by
  have h := Complex.norm_mul_exp_arg_mul_I (WI θ)
  rw [unitWI, div_eq_iff (Complex.ofReal_ne_zero.2 (norm_WI_pos θ).ne'), mul_comm]
  exact h.symm

theorem omegaI_of_le {θ : ℝ} (h : θ ≤ 3 / 8 - 1 / 128) : omegaI θ = π / 2 := by
  rw [omegaI, WI_of_le h, liq, Complex.arg_real_mul _ (by norm_num : (0 : ℝ) < 1 / 4), Complex.arg_I]

theorem omegaI_of_ge {θ : ℝ} (h : 3 / 8 + 1 / 128 ≤ θ) : omegaI θ = 0 := by
  rw [omegaI, WI_of_ge h, lq]
  exact Complex.arg_ofReal_of_nonneg (by norm_num)

/-! ### The correction and its descent to the circle -/

/-- The bounded correction of the relative angle on the unwrapped circle. -/
def corrG (σ : ℝ) : ℝ :=
  if σ ≤ normalMid then AI (ΘI σ) - omegaI (ΘI σ) else omegaI (ΘIII σ) - AI (ΘIII σ)

theorem continuous_corrG : Continuous corrG := by
  have hπ := pi_gt'
  refine Continuous.if_le ((continuous_AI.comp continuous_ΘI).sub (continuous_omegaI.comp continuous_ΘI))
    ((continuous_omegaI.comp continuous_ΘIII).sub (continuous_AI.comp continuous_ΘIII))
    continuous_id continuous_const ?_
  intro σ h
  have h' : σ = normalMid := h
  show AI (ΘI σ) - omegaI (ΘI σ) = omegaI (ΘIII σ) - AI (ΘIII σ)
  rw [h', ΘI_normalMid, ΘIII_normalMid, AI_of_ge (by linarith), omegaI_of_ge (by linarith)]

theorem corrG_sW4 : corrG sW4 = 0 := by
  have hπ := pi_gt'
  have hle : sW4 ≤ normalMid := by
    unfold normalMid sW4 sW1 sW2; linarith
  have hΘ : ΘI sW4 = -15 / 128 := by unfold ΘI sW4; ring
  simp only [corrG, hle, ↓reduceIte, hΘ]
  rw [AI_of_le (by norm_num), omegaI_of_le (by norm_num), sub_self]

theorem corrG_sW4_add : corrG (sW4 + 2 * π) = 0 := by
  have hπ := pi_gt'
  have hle : ¬ sW4 + 2 * π ≤ normalMid := by
    unfold normalMid sW4 sW1 sW2; linarith
  have hΘ : ΘIII (sW4 + 2 * π) = -2 * π + 15 / 128 := by unfold ΘIII sW4; ring
  simp only [corrG, hle, ↓reduceIte, hΘ]
  rw [AI_of_le (by linarith), omegaI_of_le (by linarith), sub_self]

/-- The correction on the circle of source angles. -/
def corrCircle : Real.Angle → ℝ := AddCircle.liftIco (2 * π) sW4 corrG

theorem continuous_corrCircle : Continuous corrCircle :=
  AddCircle.liftIco_continuous (by rw [corrG_sW4, corrG_sW4_add]) continuous_corrG.continuousOn

theorem corrCircle_coe {σ : ℝ} (h1 : sW4 < σ) (h2 : σ ≤ sW4 + 2 * π) :
    corrCircle (σ : Real.Angle) = corrG σ := by
  rcases lt_or_eq_of_le h2 with h2 | h2
  · exact AddCircle.liftIco_coe_apply ⟨h1.le, h2⟩
  · subst h2
    have e : ((sW4 + 2 * π : ℝ) : Real.Angle) = (sW4 : Real.Angle) := by
      rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
    rw [e, corrG_sW4_add]
    have := AddCircle.liftIco_coe_apply (p := 2 * π) (a := sW4) (f := corrG) (x := sW4)
      ⟨le_rfl, by linarith [Real.two_pi_pos]⟩
    exact this.trans corrG_sW4

theorem corrCircle_eq (u : Real.Angle) : corrCircle u = corrG (sOf u) := by
  conv_lhs => rw [← coe_sOf u]
  exact corrCircle_coe (sOf_mem u).1 (sOf_mem u).2

/-! ### The conjugate normal is a pure phase -/

theorem conj_exp_mul_I (x : ℝ) :
    (starRingEnd ℂ) (Complex.exp ((x : ℂ) * Complex.I)) = Complex.exp (((-x : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

theorem exp_mul_exp (a b : ℝ) :
    Complex.exp ((a : ℂ) * Complex.I) * Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp (((a + b : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem neg_exp_mul_I (x : ℝ) :
    -Complex.exp ((x : ℂ) * Complex.I) = Complex.exp (((x - π : ℝ) : ℂ) * Complex.I) := by
  have h : Complex.exp (((x - π : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((x : ℂ) * Complex.I) * Complex.exp (-((π : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h, Complex.exp_neg, Complex.exp_pi_mul_I]
  simp

theorem exp_neg_I_eq (α : ℝ) :
    Complex.exp (-((α : ℂ) * Complex.I)) = Complex.exp (((-α : ℝ) : ℂ) * Complex.I) := by
  congr 1
  push_cast
  ring

theorem conj_normalG (σ : ℝ) :
    (starRingEnd ℂ) (normalG σ) = Complex.exp (((corrG σ - π : ℝ) : ℂ) * Complex.I) := by
  unfold normalG corrG
  split_ifs with h
  · simp only [arcINormal, frameInv, Bool.false_eq_true, ↓reduceIte]
    rw [unitWI_eq_exp, exp_neg_I_eq, map_mul, map_neg, conj_exp_mul_I, conj_exp_mul_I, mul_neg, exp_mul_exp,
      neg_exp_mul_I]
    congr 1
    push_cast
    ring
  · simp only [arcIIINormal, frameInv, ↓reduceIte]
    rw [unitWI_eq_exp, exp_neg_I_eq, Complex.conj_conj, exp_mul_exp, AIII]
    congr 1
    push_cast
    ring

/-! ### The explicit lift -/

/-- The explicit continuous lift of the relative direction. -/
def psi (σ : ℝ) : ℝ := 2 * σ - π + corrCircle (σ : Real.Angle)

theorem continuous_psi : Continuous psi :=
  ((continuous_const.mul continuous_id).sub continuous_const).add
    (continuous_corrCircle.comp Real.Angle.continuous_coe)

theorem coe_add_two_pi (σ : ℝ) : ((σ + 2 * π : ℝ) : Real.Angle) = (σ : Real.Angle) := by
  rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]

theorem psi_add (σ : ℝ) : psi (σ + 2 * π) = psi σ + 4 * π := by
  unfold psi
  rw [coe_add_two_pi]
  ring

theorem toCircle_sq (σ : ℝ) :
    (((σ : Real.Angle).toCircle : ℂ)) ^ 2 = Complex.exp (((2 * σ : ℝ) : ℂ) * Complex.I) := by
  rw [Real.Angle.toCircle_coe, Circle.coe_exp, sq, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem relativeFrame_coe (σ : ℝ) :
    relativeFrame (σ : Real.Angle) = Complex.exp ((psi σ : ℂ) * Complex.I) := by
  rw [relativeFrame, toCircle_sq, collarNormal_eq, conj_normalG, exp_mul_exp, psi, corrCircle_eq]
  congr 1
  push_cast
  ring

/-- **Relative degree two** (frozen `relativeDegreeTwoTarget`). -/
theorem relativeDegreeTwo_holds : relativeDegreeTwoTarget :=
  ⟨psi, continuous_psi, psi_add, relativeFrame_coe⟩

/-! ### The two longitudes in the same chart -/

theorem conj_mul_collarNormal (u : Real.Angle) : (starRingEnd ℂ) (collarNormal u) * collarNormal u = 1 := by
  rw [Complex.conj_mul', norm_collarNormal]
  simp

/-- (frozen `twistedLongitude_frameTarget`) -/
theorem twistedLongitude_frame_holds : twistedLongitude_frameTarget := by
  intro u
  show tubeChart (u, ((u.toCircle : ℂ)) ^ 2) = _
  rw [relativeFrame, mul_assoc, conj_mul_collarNormal, mul_one]

/-! ### No collar rotation -/

theorem rotation_lift {φ : Real.Angle → ℝ}
    (hrot : ∀ u : Real.Angle, Complex.exp ((φ u : ℂ) * Complex.I) * collarNormal u = ((u.toCircle : ℂ) ^ 2))
    (σ : ℝ) : ∃ n : ℤ, φ (σ : Real.Angle) = psi σ + n * (2 * π) := by
  have h1 : Complex.exp ((φ (σ : Real.Angle) : ℂ) * Complex.I) = Complex.exp ((psi σ : ℂ) * Complex.I) := by
    rw [← relativeFrame_coe, relativeFrame, ← hrot, mul_assoc, Complex.mul_conj', norm_collarNormal]
    simp
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simpa using this

/-- **No collar rotation** (frozen `noCollarRotationTarget`). -/
theorem noCollarRotation_holds : noCollarRotationTarget := by
  rintro ⟨φ, hφ, hrot⟩
  have hπ : 0 < 2 * π := Real.two_pi_pos
  set f : ℝ → ℝ := fun σ => (φ (σ : Real.Angle) - psi σ) / (2 * π) with hf
  have hfc : Continuous f :=
    ((hφ.comp Real.Angle.continuous_coe).sub continuous_psi).div_const _
  have hint : ∀ σ : ℝ, ∃ n : ℤ, f σ = n := by
    intro σ
    obtain ⟨n, hn⟩ := rotation_lift hrot σ
    refine ⟨n, ?_⟩
    simp only [hf, hn]
    field_simp
    ring
  have hshift : ∀ σ : ℝ, f (σ + 2 * π) = f σ - 2 := by
    intro σ
    simp only [hf, coe_add_two_pi, psi_add]
    field_simp
    ring
  obtain ⟨n₀, h0⟩ := hint 0
  have h2 : f (2 * π) = n₀ - 2 := by
    have := hshift 0
    rw [zero_add] at this
    rw [this, h0]
  have hmem : ((n₀ : ℝ) - 1 / 2) ∈ Icc (f (2 * π)) (f 0) := by
    rw [h2, h0]
    constructor <;> linarith
  obtain ⟨σ, -, hσ⟩ := intermediate_value_Icc' hπ.le hfc.continuousOn hmem
  obtain ⟨m, hm⟩ := hint σ
  rw [hm] at hσ
  have : ((2 * m : ℤ) : ℝ) = ((2 * n₀ - 1 : ℤ) : ℝ) := by
    push_cast
    linarith
  have := Int.cast_injective this
  omega

end Poincare4D.ActualTwistedLongitudeFraming
