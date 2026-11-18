import ActualWhiteheadAdjacentCore

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum
open Set Metric Real Topology Filter
open BingShrinking.Whitehead

private theorem WI_ne_zero' (s : ℝ) : WI s ≠ 0 := by
  intro h
  have he := WI_re_add_im s
  rw [h,Complex.zero_re,Complex.zero_im] at he
  norm_num at he

private theorem real_coordinate_recovers (x : ℝ × ℂ)
    (h : (straightenedLiftCoordinate x).im = 0) :
    x = liftedSpan (x.1,(straightenedLiftCoordinate x).re) := by
  refine Prod.ext (by rfl) ?_
  have he : straightenedLiftCoordinate x = ((straightenedLiftCoordinate x).re : ℂ) :=
    Complex.ext (by simp) (by simpa using h)
  change x.2 = ((straightenedLiftCoordinate x).re : ℂ) * WI x.1
  rw [← he, straightenedLiftCoordinate,div_mul_cancel₀ _ (WI_ne_zero' _)]

/-- The whole cut of the raw detector is the exact lifted disk. -/
theorem liftDetector_not_mem_slit_iff (x : ℝ × ℂ) :
    liftDetector x ∉ Complex.slitPlane ↔ x ∈ liftedSpan '' spanDomain := by
  rw [Complex.mem_slitPlane_iff,not_or,not_lt,not_not]
  constructor
  · rintro ⟨hR,hI⟩
    have hi : (straightenedLiftCoordinate x).im = 0 := by
      simpa [liftDetector,Complex.mul_im] using hI
    have hR' : capsuleGauge (x.1,(straightenedLiftCoordinate x).re) ≤ 1 := by
      simp [liftDetector,Complex.mul_re] at hR
      linarith
    exact ⟨_,(capsuleGauge_le_one_iff _).mp hR',(real_coordinate_recovers x hi).symm⟩
  · rintro ⟨p,hp,rfl⟩
    rw [liftDetector,straightenedLiftCoordinate_read]
    have hg := (capsuleGauge_le_one_iff p).mpr hp
    refine ⟨?_,?_⟩
    · simp
      change capsuleGauge p ≤ 1
      exact hg
    · simp

/-- The original core has no other detector-cut intersection. -/
theorem adjacent_detector_cut_iff (u : Real.Angle) :
    liftDetector (adjacentCore u) ∉ Complex.slitPlane ↔ u = (cB : Real.Angle) := by
  rw [liftDetector_not_mem_slit_iff]
  constructor
  · intro hd
    have ha : adjacentCore u ∈ shiftPeriod '' (liftedSpan '' spanEdge) := by
      rw [← adjacentCore_range]
      exact mem_range_self u
    have h : adjacentCore u ∈ liftedSpan '' spanDomain ∩ (shiftPeriod '' (liftedSpan '' spanEdge)) := ⟨hd,ha⟩
    rw [liftedSpan_inter_nextEdge,mem_singleton_iff,← adjacentCore_clasp] at h
    exact injective_adjacentCore h
  · intro hu
    subst u
    rw [adjacentCore_clasp]
    have h : claspLiftPoint ∈ liftedSpan '' spanDomain ∩ (shiftPeriod '' (liftedSpan '' spanEdge)) := by
      rw [liftedSpan_inter_nextEdge]
      exact mem_singleton _
    exact h.1

/-- Literal imaginary coordinate of the composed detector on the original hook. -/
theorem adjacent_detector_hook_im {σ : ℝ} (h1 : sW3 ≤ σ) (h2 : σ ≤ sW4 + 2 * π) :
    (liftDetector (adjacentCore (σ : Real.Angle))).im = Real.sin (φB σ) := by
  let t := Real.sin (φB σ)
  have hs : WI (spanA - spanCap t + 2 * π) = lq := by
    apply WI_of_ge
    have hcap : spanCap t ≤ (1 / 128 : ℝ) := spanCap_le t
    unfold spanA
    linarith [pi_gt']
  rw [adjacentCore_hook h1 h2,shiftedLeftHook_formula]
  change (liftDetector (spanA - spanCap t + 2 * π,((t / 4 : ℝ) : ℂ) * Complex.I)).im = t
  have hp : straightenedLiftCoordinate
      (spanA - spanCap t + 2 * π,((t / 4 : ℝ) : ℂ) * Complex.I) = (t : ℂ) * Complex.I := by
    change (((t / 4 : ℝ) : ℂ) * Complex.I) / WI (spanA - spanCap t + 2 * π) = _
    rw [hs,lq]
    push_cast
    ring
  unfold liftDetector
  rw [hp]
  simp [Complex.mul_im]

/-- The loop begins at the opposite source angle and crosses at time 1/2. -/
def adjacentSigma (t : unitInterval) : ℝ := cB + 2 * π * ((t : ℝ) - 1 / 2)

def adjacentMidTime : unitInterval := ⟨1 / 2,by norm_num,by norm_num⟩

def adjacentAtTime (t : unitInterval) : ℝ × ℂ := adjacentCore (adjacentSigma t : Real.Angle)

def adjacentValue (t : unitInterval) : ℂ := liftDetector (adjacentAtTime t)

theorem continuous_adjacentSigma : Continuous adjacentSigma :=
  continuous_const.add (continuous_const.mul (continuous_subtype_val.sub continuous_const))

theorem continuous_adjacentAtTime : Continuous adjacentAtTime :=
  continuous_adjacentCore.comp (Real.Angle.continuous_coe.comp continuous_adjacentSigma)

theorem continuous_adjacentValue : Continuous adjacentValue :=
  continuous_liftDetector.comp continuous_adjacentAtTime

theorem adjacentAtTime_endpoints : adjacentAtTime 1 = adjacentAtTime 0 := by
  have he : adjacentSigma 1 = adjacentSigma 0 + 2 * π := by
    simp [adjacentSigma]
    ring
  unfold adjacentAtTime
  rw [he,Real.Angle.coe_add,Real.Angle.coe_two_pi,add_zero]

theorem adjacentValue_endpoints : adjacentValue 1 = adjacentValue 0 :=
  congrArg liftDetector adjacentAtTime_endpoints

theorem adjacentValue_ne_zero (t : unitInterval) : adjacentValue t ≠ 0 :=
  fun h => adjacentCore_avoids_edge _ ((liftDetector_zero_iff _).mp h)

theorem adjacentSigma_mid : adjacentSigma adjacentMidTime = cB := by
  simp [adjacentSigma,adjacentMidTime]

private theorem adjacentSigma_angle_eq_iff (t : unitInterval) :
    (adjacentSigma t : Real.Angle) = (cB : Real.Angle) ↔ t = adjacentMidTime := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h
    have he : (t : ℝ) - 1 / 2 = (k : ℝ) := by
      apply mul_left_cancel₀ (ne_of_gt (by positivity : 0 < 2 * π))
      unfold adjacentSigma at hk
      linarith
    have h0 : (-1 : ℤ) < k := by
      exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by linarith [t.property.1])
    have h1 : k < (1 : ℤ) := by
      exact_mod_cast (show (k : ℝ) < (1 : ℝ) by linarith [t.property.2])
    have hk0 : k = 0 := by omega
    rw [hk0,Int.cast_zero,sub_eq_zero] at he
    exact Subtype.ext he
  · rintro rfl
    rw [adjacentSigma_mid]

theorem adjacentValue_on_cut_iff (t : unitInterval) :
    adjacentValue t ∉ Complex.slitPlane ↔ t = adjacentMidTime :=
  (adjacent_detector_cut_iff _).trans (adjacentSigma_angle_eq_iff t)

theorem adjacentValue_mid_real :
    (adjacentValue adjacentMidTime).re < 0 ∧ (adjacentValue adjacentMidTime).im = 0 := by
  have h := (adjacentValue_on_cut_iff adjacentMidTime).mpr rfl
  rw [Complex.mem_slitPlane_iff,not_or,not_lt,not_not] at h
  refine ⟨lt_of_le_of_ne h.1 ?_,h.2⟩
  intro heq
  exact adjacentValue_ne_zero _ (Complex.ext (by simpa using heq) (by simpa using h.2))

/-- On an actual open time neighborhood the two sides of the original
hook have opposite detector imaginary signs. -/
theorem adjacentValue_eventually_signs :
    ∀ᶠ t : unitInterval in 𝓝 adjacentMidTime,
      (((t : ℝ) < 1 / 2 → (adjacentValue t).im < 0) ∧
       (1 / 2 < (t : ℝ) → 0 < (adjacentValue t).im)) := by
  have hL : sW3 < cB := by unfold cB; linarith [LH_pos]
  have hR : cB < sW4 + 2 * π := by
    rw [sW4_eq]
    unfold cB
    linarith [LH_pos]
  have hn : ∀ᶠ t : unitInterval in 𝓝 adjacentMidTime, adjacentSigma t ∈ Ioo sW3 (sW4 + 2 * π) :=
    continuous_adjacentSigma.continuousAt (isOpen_Ioo.mem_nhds (by rw [adjacentSigma_mid]; exact ⟨hL,hR⟩))
  filter_upwards [hn] with t ht
  unfold adjacentValue adjacentAtTime
  rw [adjacent_detector_hook_im ht.1.le ht.2.le]
  obtain ⟨hφA,hφB⟩ := φB_mem ht.1.le ht.2.le
  constructor
  · intro h
    apply Real.sin_neg_of_neg_of_neg_pi_lt _ (by linarith [Real.pi_pos])
    unfold φB adjacentSigma
    rw [add_sub_cancel_left]
    exact mul_neg_of_pos_of_neg κH_pos (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr h))
  · intro h
    apply Real.sin_pos_of_pos_of_lt_pi _ (by linarith [Real.pi_pos])
    unfold φB adjacentSigma
    rw [add_sub_cancel_left]
    exact mul_pos κH_pos (mul_pos (by positivity) (sub_pos.mpr h))

end Poincare4D.ActualDesignDatum
