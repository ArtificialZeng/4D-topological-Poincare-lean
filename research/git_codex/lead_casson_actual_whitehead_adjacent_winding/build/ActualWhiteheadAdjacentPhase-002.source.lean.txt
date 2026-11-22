import ActualWhiteheadAdjacentCut
import Poincare4D.NativeWindingTransport

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum
open Set Real Topology Filter
open BingShrinking.Whitehead

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

/-- The actual normalized detector reads on the original translated core. -/
def adjacentCircleValue (t : unitInterval) : Circle :=
  normalizedLiftDetector ⟨adjacentAtTime t,adjacentCore_avoids_edge _⟩

theorem continuous_adjacentCircleValue : Continuous adjacentCircleValue :=
  normalizedLiftDetector.continuous.comp (continuous_adjacentAtTime.subtype_mk _)

def adjacentAngleValue (t : unitInterval) : Real.Angle :=
  AddCircle.homeomorphCircle'.symm (adjacentCircleValue t)

theorem continuous_adjacentAngleValue : Continuous adjacentAngleValue :=
  AddCircle.homeomorphCircle'.symm.continuous.comp continuous_adjacentCircleValue

theorem adjacentAngleValue_arg (t : unitInterval) :
    adjacentAngleValue t = ((Complex.arg (adjacentValue t) : ℝ) : Real.Angle) := by
  apply AddCircle.homeomorphCircle'.injective
  change AddCircle.homeomorphCircle' (AddCircle.homeomorphCircle'.symm _) = _
  rw [Homeomorph.apply_symm_apply,AddCircle.homeomorphCircle'_apply]
  apply Subtype.ext
  change adjacentValue t / (‖adjacentValue t‖ : ℂ) =
    ((((Complex.arg (adjacentValue t) : ℝ) : Real.Angle).toCircle : Circle) : ℂ)
  rw [Real.Angle.toCircle_coe,Circle.coe_exp]
  apply (div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (adjacentValue_ne_zero t)))).mpr
  rw [mul_comm]
  exact (Complex.norm_mul_exp_arg_mul_I (adjacentValue t)).symm

/-- Increasing source angle crosses the negative detector cut from below.
The real lift uses the continuous choice (-π) at that crossing. -/
def adjacentRealPhase (t : unitInterval) : ℝ :=
  if (t : ℝ) < 1 / 2 then Complex.arg (adjacentValue t)
  else if (t : ℝ) = 1 / 2 then -π else Complex.arg (adjacentValue t) - 2 * π

private theorem adjacentValue_mid_arg :
    Complex.arg (adjacentValue adjacentMidTime) = π := by
  have h := adjacentValue_mid_real
  have he : adjacentValue adjacentMidTime = (((adjacentValue adjacentMidTime).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simpa using h.2)
  rw [he]
  exact Complex.arg_ofReal_of_neg h.1

private theorem adjacentValue_mid_neg_arg :
    Complex.arg (-adjacentValue adjacentMidTime) = 0 := by
  have h := adjacentValue_mid_real
  have he : -adjacentValue adjacentMidTime = ((-(adjacentValue adjacentMidTime).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [h.2])
  rw [he]
  exact Complex.arg_ofReal_of_nonneg (neg_nonneg.mpr h.1.le)

theorem adjacentRealPhase_lifts (t : unitInterval) :
    (adjacentRealPhase t : Real.Angle) = adjacentAngleValue t := by
  rw [adjacentAngleValue_arg]
  by_cases ht : (t : ℝ) < 1 / 2
  · rw [adjacentRealPhase,ite_eq_left ht]
  · by_cases hm : (t : ℝ) = 1 / 2
    · have he : t = adjacentMidTime := Subtype.ext hm
      rw [he,adjacentValue_mid_arg]
      change ((if (1 / 2 : ℝ) < 1 / 2 then _ else if (1 / 2 : ℝ) = 1 / 2 then -π else _ : ℝ) :
        Real.Angle) = (π : Real.Angle)
      simp only [lt_self_iff_false,ite_false,ite_true]
      rw [show -π = π - 2 * π by ring,Real.Angle.coe_sub,Real.Angle.coe_two_pi,sub_zero]
    · simp only [adjacentRealPhase,ht,hm,ite_false,Real.Angle.coe_sub,Real.Angle.coe_two_pi,sub_zero]

/-- At the unique cut crossing both one-sided principal arguments agree
with the same real branch of the opposite complex coordinate. -/
theorem adjacentRealPhase_eventually_recentered :
    adjacentRealPhase =ᶠ[𝓝 adjacentMidTime] (fun t => Complex.arg (-adjacentValue t) - π) := by
  filter_upwards [adjacentValue_eventually_signs] with t ht
  rcases lt_trichotomy (t : ℝ) (1 / 2) with h | h | h
  · have hi : 0 < (-adjacentValue t).im := by simpa using neg_pos.mpr (ht.1 h)
    have ha := Complex.arg_neg_eq_arg_sub_pi_of_im_pos hi
    rw [adjacentRealPhase,ite_eq_left h]
    simpa only [neg_neg] using ha
  · have he : t = adjacentMidTime := Subtype.ext h
    subst t
    have hm : (adjacentMidTime : ℝ) = 1 / 2 := rfl
    have hnot : ¬ (adjacentMidTime : ℝ) < 1 / 2 := by rw [hm]; exact lt_irrefl _
    rw [adjacentRealPhase,ite_eq_right hnot,ite_eq_left hm,adjacentValue_mid_neg_arg,zero_sub]
  · have ha := Complex.arg_neg_eq_arg_sub_pi_of_im_pos (ht.2 h)
    simp only [adjacentRealPhase,not_lt.mpr h.le,ne_of_gt h,ite_false]
    linarith

theorem continuous_adjacentRealPhase : Continuous adjacentRealPhase := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy (t : ℝ) (1 / 2) with h | h | h
  · have hn : t ≠ adjacentMidTime := fun he => lt_irrefl _ (he ▸ h)
    have hs : adjacentValue t ∈ Complex.slitPlane :=
      not_not.mp (fun h' => hn ((adjacentValue_on_cut_iff t).mp h'))
    have hc := (Complex.continuousAt_arg hs).comp continuous_adjacentValue.continuousAt
    apply hc.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_subtype_val continuous_const).mem_nhds h] with y hy
    rw [adjacentRealPhase,ite_eq_left hy]
    rfl
  · have he : t = adjacentMidTime := Subtype.ext h
    subst t
    have hs : -adjacentValue adjacentMidTime ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      exact Or.inl (by simpa using neg_pos.mpr adjacentValue_mid_real.1)
    have harg : ContinuousAt (fun y : unitInterval => Complex.arg (-adjacentValue y)) adjacentMidTime :=
      (Complex.continuousAt_arg hs).comp (f := fun y : unitInterval => -adjacentValue y)
        (continuous_adjacentValue.neg.continuousAt (x := adjacentMidTime))
    exact (harg.sub (continuousAt_const (y := π))).congr_of_eventuallyEq
      adjacentRealPhase_eventually_recentered
  · have hn : t ≠ adjacentMidTime := fun he => lt_irrefl _ (he ▸ h)
    have hs : adjacentValue t ∈ Complex.slitPlane :=
      not_not.mp (fun h' => hn ((adjacentValue_on_cut_iff t).mp h'))
    have hc := ((Complex.continuousAt_arg hs).comp continuous_adjacentValue.continuousAt).sub
      (continuousAt_const (y := 2 * π))
    apply hc.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const continuous_subtype_val).mem_nhds h] with y hy
    rw [adjacentRealPhase,ite_eq_right (not_lt.mpr hy.le),ite_eq_right (ne_of_gt hy)]
    rfl

theorem adjacentRealPhase_endpoint : adjacentRealPhase 1 - adjacentRealPhase 0 = -(2 * π) := by
  have h0 : ((0 : unitInterval) : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < ((1 : unitInterval) : ℝ) := by norm_num
  simp only [adjacentRealPhase,h0,not_lt.mpr h1.le,ne_of_gt h1,ite_true,ite_false,adjacentValue_endpoints]
  ring

theorem adjacentAngleValue_endpoints : adjacentAngleValue 1 = adjacentAngleValue 0 := by
  rw [adjacentAngleValue_arg,adjacentAngleValue_arg,adjacentValue_endpoints]

def adjacentDetectorLoop : Path (adjacentAngleValue 0) (adjacentAngleValue 0) where
  toFun := adjacentAngleValue
  continuous_toFun := continuous_adjacentAngleValue
  source' := rfl
  target' := adjacentAngleValue_endpoints

/-- Signed winding of the actual adjacent lifted core under the actual
normalized detector, in the original increasing source angle. -/
theorem adjacentDetector_winding :
    AddCircle.windingNumber (FundamentalGroup.fromPath ⟦adjacentDetectorLoop⟧) = -1 := by
  let f : C(unitInterval,ℝ) := ⟨adjacentRealPhase,continuous_adjacentRealPhase⟩
  have hf : ((↑) : ℝ → Real.Angle) ∘ f = adjacentDetectorLoop := funext adjacentRealPhase_lifts
  have h := AddCircle.windingNumber_eq_div adjacentDetectorLoop f hf
  apply Int.cast_injective (α := ℝ)
  refine h.trans ?_
  change (adjacentRealPhase 1 - adjacentRealPhase 0) / (2 * π) = ((-1 : ℤ) : ℝ)
  rw [adjacentRealPhase_endpoint,neg_div,div_self (by positivity : (2 * π : ℝ) ≠ 0)]
  norm_num

end Poincare4D.ActualDesignDatum
