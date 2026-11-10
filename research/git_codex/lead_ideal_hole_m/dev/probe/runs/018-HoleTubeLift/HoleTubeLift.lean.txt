import WhiteheadSpanningDiskFlat
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology Filter
open Poincare4D.BingShrinking.Whitehead

abbrev TubeDomain := {x : Real.Angle × ℂ // ‖x.2‖ < 3}

def edgeSource (u : Real.Angle) : TubeDomain :=
  ⟨(u, (2 : ℂ) * collarNormal u), by change ‖(2 : ℂ) * collarNormal u‖ < 3; norm_num [norm_mul, norm_collarNormal]⟩

theorem continuous_tubeDomain : Continuous (fun x : TubeDomain => tubeChart x) :=
  tubeChart.continuousOn.comp_continuous continuous_subtype_val
    (fun x => mem_tubeChart_source (by simpa only [wtR] using x.property))

theorem mix_norm {u : Real.Angle} {w : ℂ} (hw : ‖w‖ < 3) (t : unitInterval) :
    ‖(1 - (t : ℝ)) • ((2 : ℂ) * collarNormal u) + (t : ℝ) • w‖ < 3 := by
  have ht0 := t.property.1
  have ht1 := t.property.2
  have hn := norm_add_le ((1 - (t : ℝ)) • ((2 : ℂ) * collarNormal u)) ((t : ℝ) • w)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0,
    norm_mul, norm_collarNormal] at hn
  rw [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, mul_one] at hn
  rcases lt_or_eq_of_le ht1 with h | h
  · have hh := mul_le_mul_of_nonneg_left hw.le ht0
    nlinarith
  · simpa only [h, sub_self, zero_smul, one_smul, zero_add] using hw

def tubeMix (p : unitInterval × TubeDomain) : TubeDomain :=
  ⟨(p.2.val.1, (1 - (p.1 : ℝ)) • ((2 : ℂ) * collarNormal p.2.val.1) +
      (p.1 : ℝ) • p.2.val.2), mix_norm p.2.property p.1⟩

theorem continuous_tubeMix : Continuous tubeMix := by
  have hν := continuous_collarNormal
  apply Continuous.subtype_mk
  fun_prop

def tubeAngleHomotopy : C(unitInterval × TubeDomain, Real.Angle) :=
  ⟨fun p => (tubeChart (tubeMix p)).1,
    continuous_fst.comp (continuous_tubeDomain.comp continuous_tubeMix)⟩

def edgeAngleLift : C(TubeDomain, ℝ) :=
  ⟨fun x => (innerCircleMap 2 x.val.1).1,
    continuous_fst.comp (((isEmbedding_innerCircleMap (by norm_num : (0 : ℝ) < 2) le_rfl).continuous).comp
      (continuous_fst.comp continuous_subtype_val))⟩

theorem tubeAngleHomotopy_zero (x : TubeDomain) :
    tubeAngleHomotopy (0, x) = (edgeAngleLift x : Real.Angle) := by
  have he := congrArg Prod.fst (spanMap_innerCircleMap (by norm_num : (0 : ℝ) < 2) le_rfl x.val.1)
  rw [spanMap_apply] at he
  simpa [tubeAngleHomotopy, tubeMix, edgeAngleLift] using he.symm

theorem tubeMix_one (x : TubeDomain) : tubeMix (1, x) = x := by
  apply Subtype.ext
  simp [tubeMix]

theorem tubeMix_edge (t : unitInterval) (u : Real.Angle) : tubeMix (t, edgeSource u) = edgeSource u := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  change (1 - (t : ℝ)) • ((2 : ℂ) * collarNormal u) + (t : ℝ) • ((2 : ℂ) * collarNormal u) = _
  simp only [← add_smul, sub_add_cancel, one_smul]
  rfl

theorem angleCov : IsCoveringMap (fun r : ℝ => (r : Real.Angle)) := AddCircle.isCoveringMap_coe (2 * Real.pi)

def liftedTubeAngle : C(unitInterval × TubeDomain, ℝ) :=
  angleCov.liftHomotopy tubeAngleHomotopy edgeAngleLift
    tubeAngleHomotopy_zero

def tubeAngleLift : C(TubeDomain, ℝ) :=
  liftedTubeAngle.comp ⟨fun x => (1, x), continuous_const.prodMk continuous_id⟩

theorem tubeAngleLift_coe (x : TubeDomain) :
    (tubeAngleLift x : Real.Angle) = (tubeChart x).1 := by
  have he := congrFun (angleCov.liftHomotopy_lifts
    tubeAngleHomotopy edgeAngleLift tubeAngleHomotopy_zero) (1, x)
  change (liftedTubeAngle (1, x) : Real.Angle) = (tubeChart (tubeMix (1, x))).1 at he
  rw [tubeMix_one] at he
  exact he

theorem tubeAngleLift_edge (u : Real.Angle) :
    tubeAngleLift (edgeSource u) = (innerCircleMap 2 u).1 := by
  have he : ∀ t t' : unitInterval,
      (liftedTubeAngle (t, edgeSource u) : Real.Angle) = (liftedTubeAngle (t', edgeSource u) : Real.Angle) := by
    intro t t'
    have hco := angleCov.liftHomotopy_lifts
      tubeAngleHomotopy edgeAngleLift tubeAngleHomotopy_zero
    have h1 := congrFun hco (t, edgeSource u)
    have h2 := congrFun hco (t', edgeSource u)
    change (liftedTubeAngle (t, edgeSource u) : Real.Angle) = _ at h1
    change (liftedTubeAngle (t', edgeSource u) : Real.Angle) = _ at h2
    rw [h1, h2]
    change (tubeChart (tubeMix (t, edgeSource u))).1 = (tubeChart (tubeMix (t', edgeSource u))).1
    rw [tubeMix_edge, tubeMix_edge]
  have hc : Continuous (fun t : unitInterval => liftedTubeAngle (t, edgeSource u)) :=
    liftedTubeAngle.continuous.comp (continuous_id.prodMk continuous_const)
  have hconst := angleCov.const_of_comp hc he 1 0
  have hzero := angleCov.liftHomotopy_zero
    tubeAngleHomotopy edgeAngleLift tubeAngleHomotopy_zero (edgeSource u)
  exact hconst.trans hzero

end Poincare4D.IdealDesign.HoleParam
