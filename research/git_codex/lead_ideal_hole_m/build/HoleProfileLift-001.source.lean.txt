import HoleFibreCoordinates

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.IdealDesign.HoleFibre

theorem tubeMix_normal {u : Real.Angle} {r n : ℝ} {x : TubeDomain}
    (hx : x.val = (u, ((r : ℂ) + (n : ℂ) * Complex.I) * collarNormal u)) (t : unitInterval) :
    (tubeMix (t, x)).val = (u,
      ((((2 + (t : ℝ) * (r - 2) : ℝ)) : ℂ) + (((t : ℝ) * n : ℝ) : ℂ) * Complex.I) * collarNormal u) := by
  change (x.val.1, (1 - (t : ℝ)) • ((2 : ℂ) * collarNormal x.val.1) + (t : ℝ) • x.val.2) = _
  rw [hx]
  apply Prod.ext
  · rfl
  simp only [Complex.real_smul]
  push_cast
  ring

theorem profile_angleLift {u : Real.Angle} (P : NormalProfile u) {r n : ℝ} {x : TubeDomain}
    (hr : r ≤ 3) (hx : x.val = (u, ((r : ℂ) + (n : ℂ) * Complex.I) * collarNormal u)) :
    tubeAngleLift x = P.S r := by
  have hc : Continuous (fun t : unitInterval => liftedTubeAngle (t, x)) :=
    liftedTubeAngle.continuous.comp (continuous_id.prodMk continuous_const)
  have hk : Continuous (fun t : unitInterval => P.S (2 + (t : ℝ) * (r - 2))) := by
    apply P.continuous_S.comp
    fun_prop
  have hcomp : (fun t : unitInterval => (liftedTubeAngle (t, x) : Real.Angle)) =
      (fun t : unitInterval => (P.S (2 + (t : ℝ) * (r - 2)) : Real.Angle)) := by
    funext t
    have ht0 := t.property.1
    have ht1 := t.property.2
    have hm : 2 + (t : ℝ) * (r - 2) ≤ 3 := by
      have hh := mul_nonneg ht0 (sub_nonneg.mpr hr)
      nlinarith
    have hh := congrFun (angleCov.liftHomotopy_lifts tubeAngleHomotopy edgeAngleLift tubeAngleHomotopy_zero) (t, x)
    change (liftedTubeAngle (t, x) : Real.Angle) = (tubeChart (tubeMix (t, x))).1 at hh
    rw [show tubeChart (tubeMix (t, x)) = tubeChart (u,
        ((((2 + (t : ℝ) * (r - 2) : ℝ)) : ℂ) + (((t : ℝ) * n : ℝ) : ℂ) * Complex.I) * collarNormal u) from
      congrArg tubeChart (tubeMix_normal hx t), P.formula _ hm] at hh
    exact hh
  have hzero : liftedTubeAngle (0, x) = P.S (2 + ((0 : unitInterval) : ℝ) * (r - 2)) := by
    have hz := angleCov.liftHomotopy_zero tubeAngleHomotopy edgeAngleLift tubeAngleHomotopy_zero x
    have hu : x.val.1 = u := congrArg Prod.fst hx
    change liftedTubeAngle (0, x) = edgeAngleLift x at hz
    rw [hz]
    change (innerCircleMap 2 x.val.1).1 = _
    rw [hu]
    simpa using (congrArg Prod.fst P.edge).symm
  have he := angleCov.eq_of_comp_eq hc hk hcomp 0 hzero
  have hh := congrFun he 1
  have h1 : 2 + ((1 : unitInterval) : ℝ) * (r - 2) = r := by simp
  rw [h1] at hh
  exact hh

theorem profile_complexQuotient {u : Real.Angle} (P : NormalProfile u) {r n : ℝ} {x : TubeDomain}
    (hr : r ≤ 3) (hx : x.val = (u, ((r : ℂ) + (n : ℂ) * Complex.I) * collarNormal u)) :
    (tubeChart x).2 / WI (tubeAngleLift x) =
      ((P.T r : ℂ) + ((-(wtr * n) / ‖WI (P.S r)‖ : ℝ) : ℂ) * Complex.I) := by
  rw [profile_angleLift P hr hx]
  have hf := P.formula r hr n
  rw [← hx] at hf
  rw [hf]
  exact mul_div_cancel_right₀ _ (WI_ne_zero _)

end Poincare4D.IdealDesign.HoleParam
