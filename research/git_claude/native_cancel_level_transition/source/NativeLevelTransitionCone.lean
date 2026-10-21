import NativeLevelTransitionTarget

/-!
# CL-NATIVE-LEVEL-TRANSITION helper: generic positive-inner (cone) lemma

These are source ports of reference `stable435/.../Cancellation/Setup/CancelField.lean:28-150`
(`CancelModel.exists_pos_norm_le_of_injective`, `CancelModel.exists_pos_inner_of_injective`) and of
`CancelTransverse.lean:204-224` (`ModelField.morseNorm_sq_eq_sum`, `hasDerivAt_morseNorm_sq_half`). They are pure
finite-dimensional calculus, with no `Boundaryless`. The reference CancelField/CancelModel bank has no prebuilt
object in this lane, so the proofs are ported here rather than imported.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.LevelTransitionCone
open DifferentialGeometry.Topology.Morse.CellAttachment

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Port of reference `CancelField.lean:28`. -/
theorem exists_pos_norm_le_of_injective (L : E →L[ℝ] F) (hinj : Function.Injective L) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ≤ ‖L v‖ := by
  by_cases hE : ∃ v : E, v ≠ 0
  · obtain ⟨v₀, hv₀⟩ := hE
    have hcont : Continuous fun v : E => ‖L v‖ := L.continuous.norm
    have hsph : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
    have hne : (Metric.sphere (0 : E) 1).Nonempty :=
      ⟨‖v₀‖⁻¹ • v₀, by simp [norm_smul, norm_ne_zero_iff.2 hv₀]⟩
    obtain ⟨w, hw, hmin⟩ := hsph.exists_isMinOn hne hcont.continuousOn
    have hw1 : ‖w‖ = 1 := by simpa using hw
    have hwne : w ≠ 0 := by rintro rfl; simp at hw1
    have hLw : 0 < ‖L w‖ := norm_pos_iff.2 fun h => hwne (hinj (by rw [h, map_zero]))
    refine ⟨‖L w‖, hLw, fun v => ?_⟩
    by_cases hv : v = 0
    · subst hv; simp
    · have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
      have hmem : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
        simp [norm_smul, hnv.ne']
      have h1 : ‖L w‖ ≤ ‖v‖⁻¹ * ‖L v‖ := by
        have := hmin hmem
        simpa [map_smul, norm_smul, abs_of_pos (inv_pos.2 hnv)] using this
      have h2 : ‖L w‖ * ‖v‖ ≤ ‖v‖⁻¹ * ‖L v‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_right h1 hnv.le
      have h3 : ‖v‖⁻¹ * ‖L v‖ * ‖v‖ = ‖L v‖ := by field_simp
      linarith
  · refine ⟨1, one_pos, fun v => ?_⟩
    have hv : v = 0 := by_contra fun h => hE ⟨v, h⟩
    rw [hv]; simp

/-- Port of reference `CancelField.lean:57`. -/
theorem exists_pos_inner_of_injective {P : E → F} {r : ℝ} (hr : 0 < r)
    (hP : ContDiffOn ℝ 1 P (Metric.ball 0 r)) (h0 : P 0 = 0)
    (hinj : Function.Injective (fderiv ℝ P 0)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ v, v ≠ 0 → ‖v‖ < δ₀ →
      0 < ⟪P v, fderiv ℝ P v v⟫ := by
  set L := fderiv ℝ P 0 with hL
  obtain ⟨c, hc, hcL⟩ := exists_pos_norm_le_of_injective L hinj
  have hball : Metric.ball (0 : E) r ∈ 𝓝 0 :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)
  have hder : HasFDerivAt P L 0 :=
    ((hP.differentiableOn one_ne_zero).differentiableAt hball).hasFDerivAt
  have hcontD : ContinuousAt (fderiv ℝ P) 0 :=
    (hP.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).continuousAt hball
  set ε := min (c / 2) (c ^ 2 / (8 * (‖L‖ + 1))) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hεc : ε ≤ c / 2 := min_le_left _ _
  have hεL : 2 * ε * ‖L‖ ≤ c ^ 2 / 4 := by
    have h1 : ε ≤ c ^ 2 / (8 * (‖L‖ + 1)) := min_le_right _ _
    have h2 : 0 ≤ ‖L‖ := norm_nonneg _
    have h3 : c ^ 2 / (8 * (‖L‖ + 1)) * ‖L‖ ≤ c ^ 2 / 8 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg c]
    nlinarith
  have hlo := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hder)
  have hbound := Asymptotics.isLittleO_iff.1 hlo hε0
  rw [Metric.eventually_nhds_iff] at hbound
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := hbound
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := Metric.continuousAt_iff.1 hcontD ε hε0
  refine ⟨min (min δ₁ δ₂) r, by positivity, fun v hv hvδ => ?_⟩
  have hv1 : ‖v‖ < δ₁ := lt_of_lt_of_le hvδ ((min_le_left _ _).trans (min_le_left _ _))
  have hv2 : ‖v‖ < δ₂ := lt_of_lt_of_le hvδ ((min_le_left _ _).trans (min_le_right _ _))
  have ha := hδ₁' (show dist v 0 < δ₁ by simpa using hv1)
  simp only [zero_add, h0, sub_zero] at ha
  have hb' := hδ₂' (show dist v 0 < δ₂ by simpa using hv2)
  rw [dist_eq_norm] at hb'
  set a := P v - L v with ha_def
  set b := fderiv ℝ P v v - L v with hb_def
  have hbb : ‖b‖ ≤ ε * ‖v‖ := by
    have : b = (fderiv ℝ P v - L) v := by simp [hb_def]
    rw [this]
    calc ‖(fderiv ℝ P v - L) v‖ ≤ ‖fderiv ℝ P v - L‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ε * ‖v‖ := mul_le_mul_of_nonneg_right hb'.le (norm_nonneg _)
  have hPv : P v = L v + a := by simp [ha_def]
  have hDv : fderiv ℝ P v v = L v + b := by simp [hb_def]
  rw [hPv, hDv, inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq]
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hLv : ‖L v‖ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
  have hcv := hcL v
  have i1 := abs_real_inner_le_norm (L v) b
  have i2 := abs_real_inner_le_norm a (L v)
  have i3 := abs_real_inner_le_norm a b
  have e1 : -(‖L v‖ * ‖b‖) ≤ ⟪L v, b⟫ := (abs_le.1 i1).1
  have e2 : -(‖a‖ * ‖L v‖) ≤ ⟪a, L v⟫ := (abs_le.1 i2).1
  have e3 : -(‖a‖ * ‖b‖) ≤ ⟪a, b⟫ := (abs_le.1 i3).1
  have hLb : ‖L v‖ * ‖b‖ ≤ ‖L‖ * ‖v‖ * (ε * ‖v‖) :=
    mul_le_mul hLv hbb (norm_nonneg _) (by positivity)
  have haL : ‖a‖ * ‖L v‖ ≤ ε * ‖v‖ * (‖L‖ * ‖v‖) :=
    mul_le_mul ha hLv (norm_nonneg _) (by positivity)
  have hab : ‖a‖ * ‖b‖ ≤ ε * ‖v‖ * (ε * ‖v‖) :=
    mul_le_mul ha hbb (norm_nonneg _) (by positivity)
  have hc2 : c ^ 2 * ‖v‖ ^ 2 ≤ ‖L v‖ ^ 2 := by
    have := mul_le_mul hcv hcv (by positivity) (norm_nonneg _)
    nlinarith
  have hεε : ε * ε ≤ c ^ 2 / 4 := by nlinarith
  have hv2' : 0 < ‖v‖ ^ 2 := by positivity
  have key : ‖L v‖ ^ 2 -
      (‖L‖ * ‖v‖ * (ε * ‖v‖) + ε * ‖v‖ * (‖L‖ * ‖v‖) + ε * ‖v‖ * (ε * ‖v‖)) ≤
      ‖L v‖ ^ 2 + ⟪L v, b⟫ + (⟪a, L v⟫ + ⟪a, b⟫) := by
    linarith [e1, e2, e3, hLb, haL, hab]
  have hsum : ‖L‖ * ‖v‖ * (ε * ‖v‖) + ε * ‖v‖ * (‖L‖ * ‖v‖) +
      ε * ‖v‖ * (ε * ‖v‖) = (2 * ε * ‖L‖ + ε * ε) * ‖v‖ ^ 2 := by ring
  have hsum' : (2 * ε * ‖L‖ + ε * ε) * ‖v‖ ^ 2 ≤
      (c ^ 2 / 4 + c ^ 2 / 4) * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (add_le_add hεL hεε) hv2'.le
  have hpos := mul_pos (pow_pos hc 2) hv2'
  linarith [key, hc2, hsum, hsum', hpos]

/-- Port of reference `CancelTransverse.lean:204`. -/
theorem morseNorm_sq_eq_sum {n : ℕ} (y : Fin n → ℝ) : morseNorm n y ^ 2 = ∑ i, y i ^ 2 := by
  change ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ ^ 2 = _
  simpa using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))

/-- Port of reference `CancelTransverse.lean:208`. -/
theorem hasDerivAt_morseNorm_sq_half {n : ℕ} {ρ : ℝ → Fin n → ℝ} {ρ' : Fin n → ℝ} {t : ℝ}
    (hρ : HasDerivAt ρ ρ' t) :
    HasDerivAt (fun r => morseNorm n (ρ r) ^ 2 / 2) (∑ i, ρ t i * ρ' i) t := by
  have h : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun r => ρ r i * ρ r i) (ρ' i * ρ t i + ρ t i * ρ' i) t := fun i _ =>
    (hasDerivAt_pi.1 hρ i).mul (hasDerivAt_pi.1 hρ i)
  have h2 := (HasDerivAt.sum h).div_const 2
  have hfun : (fun r => morseNorm n (ρ r) ^ 2 / 2) = fun r => (∑ i, ρ r i * ρ r i) / 2 := by
    funext r
    rw [morseNorm_sq_eq_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hfun]
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)).congr_deriv ?_
  · simp [Finset.sum_apply]
  · rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring

end Poincare4D.NativeRelativeCriticalSwap.LevelTransitionCone
