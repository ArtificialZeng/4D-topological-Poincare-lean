import HoleFibreFormula
import HoleRayParamPlaced

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.IdealDesign.HoleFibre

theorem edge_point_unique {u : Real.Angle} {p : ℝ × ℝ} (hp : p ∈ collarSet 2)
    (he : spanMap p = tubeChart (u, (2 : ℂ) * collarNormal u)) : p = innerCircleMap 2 u := by
  apply injOn_spanMap_collarSet (by norm_num : (2 : ℝ) ≤ 2) hp
    (collarMap_mem (by norm_num : (0 : ℝ) ≤ 2) le_rfl _)
  exact he.trans (spanMap_innerCircleMap (by norm_num : (0 : ℝ) < 2) le_rfl u).symm

/-- The whole normal plane of the edge is the common strip normal plane.
This is the compatibility needed when gluing the tube rays and the disk rays. -/
theorem boundary_fibre_formula (u : Real.Angle) (n : ℝ) :
    tubeChart (u, ((2 : ℂ) + (n : ℂ) * Complex.I) * collarNormal u) =
      strip3 (innerCircleMap 2 u).1 (innerCircleMap 2 u).2
        (-(wtr * n) / ‖WI (innerCircleMap 2 u).1‖) := by
  let z := sOf u
  have h0 : sW4 < z := (sOf_mem u).1
  have h4 : z ≤ sW4 + 2 * Real.pi := (sOf_mem u).2
  have hu : (z : Real.Angle) = u := coe_sOf u
  by_cases h1 : z < sW1
  · have hc := collar_arcI (by norm_num : (0 : ℝ) ≤ 2) le_rfl h0 h1 (by norm_num : (0 : ℝ) ≤ 1) le_rfl
    let p : ℝ × ℝ := (ΘI z, 1 - wtr * 2 / ‖WI (ΘI z)‖)
    have hp : p ∈ collarSet 2 := Or.inl (Or.inl (Or.inl (by simpa [p] using hc.1)))
    have hm : spanMap p = tubeChart (u, (2 : ℂ) * collarNormal u) := by
      have hf := FF_arcI_collar h0 h1 2 0
      simpa [strip3, p, spanMap_apply, hu] using hf.symm
    have he := edge_point_unique hp hm
    have hf := FF_arcI_collar h0 h1 2 n
    rw [← he]
    simpa [strip3, p, hu] using hf
  by_cases h2 : z ≤ sW2
  · have hs : sW1 ≤ z := le_of_not_gt h1
    have hc := collar_hookA (by norm_num : (0 : ℝ) ≤ 2) le_rfl hs h2 (by norm_num : (0 : ℝ) ≤ 1) le_rfl
    let p : ℝ × ℝ := (hookAS z 2, hookAT z 2)
    have hp : p ∈ collarSet 2 := Or.inl (Or.inr (by simpa [p, hookAS, hookAT] using hc.1))
    have hm : spanMap p = tubeChart (u, (2 : ℂ) * collarNormal u) := by
      have hf := FF_hookA_collar hs h2 (by norm_num : (2 : ℝ) ≤ 3) 0
      simpa [strip3, p, spanMap_apply, hu] using hf.symm
    have he := edge_point_unique hp hm
    have hW : ‖WI p.1‖ = 1 / 4 := by
      rw [show p.1 = hookAS z 2 from rfl, WI_of_ge (hookAS_plateau hs h2 (by norm_num : (2 : ℝ) ≤ 3))]
      norm_num [lq]
    rw [← he, hW]
    have hf := FF_hookA_collar hs h2 (by norm_num : (2 : ℝ) ≤ 3) n
    rw [show -(wtr * n) / (1 / 4 : ℝ) = -4 * wtr * n by ring]
    simpa [p, hu] using hf
  by_cases h3 : z < sW3
  · have hs : sW2 < z := lt_of_not_ge h2
    have hc := collar_arcIII (by norm_num : (0 : ℝ) ≤ 2) le_rfl hs h3 (by norm_num : (0 : ℝ) ≤ 1) le_rfl
    let p : ℝ × ℝ := (ΘIII z, -1 + wtr * 2 / ‖WI (ΘIII z)‖)
    have hp : p ∈ collarSet 2 := Or.inl (Or.inl (Or.inr (by simpa [p] using hc.1)))
    have hm : spanMap p = tubeChart (u, (2 : ℂ) * collarNormal u) := by
      have hf := FF_arcIII_collar hs h3 2 0
      simpa [strip3, p, spanMap_apply, hu] using hf.symm
    have he := edge_point_unique hp hm
    rw [← he]
    have hf := FF_arcIII_collar hs h3 2 n
    simpa [strip3, p, hu] using hf
  · have hs : sW3 ≤ z := le_of_not_gt h3
    have hc := collar_hookB (by norm_num : (0 : ℝ) ≤ 2) le_rfl hs h4 (by norm_num : (0 : ℝ) ≤ 1) le_rfl
    let p : ℝ × ℝ := (hookBS z 2, hookBT z 2)
    have hp : p ∈ collarSet 2 := Or.inr (by simpa [p, hookBS, hookBT] using hc.1)
    have hm : spanMap p = tubeChart (u, (2 : ℂ) * collarNormal u) := by
      have hf := FF_hookB_collar hs h4 (by norm_num : (2 : ℝ) ≤ 3) 0
      simpa [strip3, p, spanMap_apply, hu] using hf.symm
    have he := edge_point_unique hp hm
    have hW : ‖WI p.1‖ = 1 / 4 := by
      rw [show p.1 = hookBS z 2 from rfl, WI_of_le (hookBS_plateau hs h4 (by norm_num : (2 : ℝ) ≤ 3))]
      norm_num [liq]
    rw [← he, hW]
    have hf := FF_hookB_collar hs h4 (by norm_num : (2 : ℝ) ≤ 3) n
    rw [show -(wtr * n) / (1 / 4 : ℝ) = -4 * wtr * n by ring]
    simpa [p, hu] using hf


theorem tubeMix_boundary {u : Real.Angle} {n : ℝ} {x : TubeDomain}
    (hx : x.val = (u, ((2 : ℂ) + (n : ℂ) * Complex.I) * collarNormal u)) (t : unitInterval) :
    (tubeMix (t, x)).val = (u, ((2 : ℂ) + (((t : ℝ) * n : ℝ) : ℂ) * Complex.I) * collarNormal u) := by
  change (x.val.1, (1 - (t : ℝ)) • ((2 : ℂ) * collarNormal x.val.1) + (t : ℝ) • x.val.2) = _
  rw [hx]
  apply Prod.ext
  · rfl
  simp only [Complex.real_smul]
  push_cast
  ring

/-- The real-angle lift also agrees on the whole boundary normal plane. -/
theorem tubeAngleLift_boundary {u : Real.Angle} {n : ℝ} {x : TubeDomain}
    (hx : x.val = (u, ((2 : ℂ) + (n : ℂ) * Complex.I) * collarNormal u)) :
    tubeAngleLift x = (innerCircleMap 2 u).1 := by
  have hl : ∀ t : unitInterval, (liftedTubeAngle (t, x) : Real.Angle) = ((innerCircleMap 2 u).1 : Real.Angle) := by
    intro t
    have hh := congrFun (angleCov.liftHomotopy_lifts tubeAngleHomotopy edgeAngleLift tubeAngleHomotopy_zero) (t, x)
    change (liftedTubeAngle (t, x) : Real.Angle) = (tubeChart (tubeMix (t, x))).1 at hh
    rw [show tubeChart (tubeMix (t, x)) = tubeChart (u, ((2 : ℂ) + (((t : ℝ) * n : ℝ) : ℂ) * Complex.I) * collarNormal u) from
      congrArg tubeChart (tubeMix_boundary hx t), boundary_fibre_formula] at hh
    exact hh
  have hc : Continuous (fun t : unitInterval => liftedTubeAngle (t, x)) :=
    liftedTubeAngle.continuous.comp (continuous_id.prodMk continuous_const)
  have hconst := angleCov.const_of_comp hc (fun t t' => (hl t).trans (hl t').symm) 1 0
  have hzero := angleCov.liftHomotopy_zero tubeAngleHomotopy edgeAngleLift tubeAngleHomotopy_zero x
  have hu : x.val.1 = u := congrArg Prod.fst hx
  exact hconst.trans (hzero.trans (by change (innerCircleMap 2 x.val.1).1 = _; rw [hu]))

/-- In the ambient chart, the tube boundary fibres are precisely the straight
normal fibres over the boundary of the disk. All heights and normal offsets
that lie in the tube source are included. -/
theorem tubeStrip_boundary (H : ℝ × ℝ → ℝ) {u : Real.Angle} {n : ℝ} {x : TubeDomain}
    (hx : x.val = (u, ((2 : ℂ) + (n : ℂ) * Complex.I) * collarNormal u)) (h : ℝ) :
    tubeStrip H x h = ((innerCircleMap 2 u).1, h - H (innerCircleMap 2 u),
      (((innerCircleMap 2 u).2 : ℂ) + ((-(wtr * n) / ‖WI (innerCircleMap 2 u).1‖ : ℝ) : ℂ) * Complex.I)) := by
  have hS := tubeAngleLift_boundary hx
  have hsp := boundary_fibre_formula u n
  rw [← hx] at hsp
  have hz : (tubeChart x).2 / WI ((innerCircleMap 2 u).1) =
      (((innerCircleMap 2 u).2 : ℂ) + ((-(wtr * n) / ‖WI (innerCircleMap 2 u).1‖ : ℝ) : ℂ) * Complex.I) := by
    rw [hsp]
    exact mul_div_cancel_right₀ _ (WI_ne_zero _)
  simp only [tubeStrip, hS, hz, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

end Poincare4D.IdealDesign.HoleParam
