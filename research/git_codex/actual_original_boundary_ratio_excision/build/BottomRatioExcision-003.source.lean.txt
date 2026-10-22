import CompressionGeometry
import IntervalArgumentCore
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology unitInterval
open scoped Classical
namespace Poincare4D.ActualOriginalBoundaryRatioExcision
open ActualIntegerFramingObstruction RectangleRadialExcision RectangleExcisionTakeover
open ActualTwistWholeBoundaryIndex ActualWhitneyCircle ActualIntervalArgumentLift

theorem bottomRatioExcisionTarget_holds : bottomRatioExcisionTarget := by
  intro τ ε h0 h1 he hlo hhi b hb ell rho c hell0 hell1 hbot hs hupper hlower
  let alpha := intervalArgument ell
  have halpha := intervalArgument_phase ell
  have hak0 := compressedTime_half τ ε he hlo
  have hak1 := compressedTime_zero τ ε he hhi
  have hax0 := rectangleX_half τ h0 h1 b hb
  have hax1 := rectangleX_one τ h0 h1 b hb
  let f : C(I,ℝ) := {
    toFun := fun t => if (t:ℝ)≤1/2 then alpha (compressedTime τ ε t) else alpha 0
    continuous_toFun := Continuous.if_le
      (alpha.continuous.comp (compressedTime_continuous τ ε)) continuous_const
      continuous_subtype_val continuous_const (by
        intro t ht
        have ht' : t=halfI := Subtype.ext ht
        rw [ht',hak0]) }
  let g : C(I,ℝ) := {
    toFun := fun t => if (t:ℝ)≤1/2 then alpha 0 else alpha (rectangleX b t)
    continuous_toFun := Continuous.if_le continuous_const
      (alpha.continuous.comp (rectangleX_continuous b))
      continuous_subtype_val continuous_const (by
        intro t ht
        have ht' : t=halfI := Subtype.ext ht
        rw [ht',hax0]) }
  have hf (t : I) : Complex.exp ((f t:ℂ)*Complex.I)=
      normalizedValue (c (sourceCircle t)) := by
    by_cases ht : (t:ℝ)≤1/2
    · change Complex.exp ((↑(if (t:ℝ)≤1/2 then alpha (compressedTime τ ε t)
        else alpha 0) : ℂ)*Complex.I)=_
      rw [ite_eq_left ht,halpha,hupper _ (sourceCircle_upper t ht)]
      rfl
    · change Complex.exp ((↑(if (t:ℝ)≤1/2 then alpha (compressedTime τ ε t)
        else alpha 0) : ℂ)*Complex.I)=_
      rw [ite_eq_right ht,halpha,hell0,hlower _ (sourceCircle_lower t (le_of_lt (lt_of_not_ge ht)))]
  have hg (t : I) : Complex.exp ((g t:ℂ)*Complex.I)=
      normalizedValue ((rho.comp ⟨b,b.continuous⟩) (sourceCircle t)) := by
    by_cases ht : (t:ℝ)≤1/2
    · change Complex.exp ((↑(if (t:ℝ)≤1/2 then alpha 0 else alpha (rectangleX b t)) : ℂ)*Complex.I)=_
      rw [ite_eq_left ht,halpha,hell0]
      change normalizedValue oneP=normalizedValue (rho (b (sourceCircle t)))
      rw [rho_upper τ h0 h1 b hb rho hs _ (sourceCircle_upper t ht)]
    · change Complex.exp ((↑(if (t:ℝ)≤1/2 then alpha 0 else alpha (rectangleX b t)) : ℂ)*Complex.I)=_
      rw [ite_eq_right ht,halpha]
      change normalizedValue (ell (rectangleX b t))=normalizedValue (rho (b (sourceCircle t)))
      rw [rho_lower τ h0 h1 b hb ell rho hell0 hell1 hbot hs t (le_of_lt (lt_of_not_ge ht))]
  apply circle_winding_eq_neg_of_displacements c (rho.comp ⟨b,b.continuous⟩) f g hf hg
  have hf0 : f 0=alpha 1 := by
    change (if ((0:I):ℝ)≤1/2 then alpha (compressedTime τ ε 0) else alpha 0)=_
    rw [ite_eq_left (by norm_num),hak1]
  have hf1 : f 1=alpha 0 := by
    change (if ((1:I):ℝ)≤1/2 then alpha (compressedTime τ ε 1) else alpha 0)=_
    rw [ite_eq_right (by norm_num)]
  have hg0 : g 0=alpha 0 := by
    change (if ((0:I):ℝ)≤1/2 then alpha 0 else alpha (rectangleX b 0))=_
    rw [ite_eq_left (by norm_num)]
  have hg1 : g 1=alpha 1 := by
    change (if ((1:I):ℝ)≤1/2 then alpha 0 else alpha (rectangleX b 1))=_
    rw [ite_eq_right (by norm_num),hax1]
  rw [hf1,hf0,hg1,hg0]
  ring

#print axioms bottomRatioExcisionTarget_holds
end Poincare4D.ActualOriginalBoundaryRatioExcision
