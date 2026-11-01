import UnitRatioRotation
import UnitRectangleArgument
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCircleRatioExcision
open Set Function Filter Metric Topology unitInterval
open scoped Classical
open ActualIntegerFramingObstruction RectangleRadialExcision
open ActualOriginalBoundaryRatioExcision ActualIntervalArgumentLift

/-- The actual positively compressed argument path, including both endpoints. -/
def positiveUnitArgument (ell : C(I,Punctured)) (k : ℝ) : C(I,ℝ) :=
  (intervalArgument ell).comp ⟨fun t=>projIcc 0 1 zero_le_one (k*(t : ℝ)),
    continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)⟩

lemma positiveUnitArgument_zero (ell : C(I,Punctured)) (k : ℝ) :
    positiveUnitArgument ell k 0=intervalArgument ell 0 := by
  change intervalArgument ell (projIcc 0 1 zero_le_one (k*((0 : I) : ℝ)))=_
  have ht : projIcc 0 1 zero_le_one (k*((0 : I) : ℝ))=(0 : I) := by
    apply projIcc_of_le_left
    simp
  rw [ht]

lemma positiveUnitArgument_one (ell : C(I,Punctured)) (k : ℝ) (hk : 1≤k) :
    positiveUnitArgument ell k 1=intervalArgument ell 1 := by
  change intervalArgument ell (projIcc 0 1 zero_le_one (k*((1 : I) : ℝ)))=_
  have ht : projIcc 0 1 zero_le_one (k*((1 : I) : ℝ))=(1 : I) := by
    apply projIcc_of_right_le
    change 1≤k*1
    simpa only [mul_one] using hk
  rw [ht]

theorem unitCircleScalarRatioExcisionTarget_holds : unitCircleScalarRatioExcisionTarget := by
  intro tau h0 h1 b hb ell rho c start k hk he0 he1 hbot hs hclock
  let cs := rotatedRatio c start
  let f := positiveUnitArgument ell k
  let g := positiveRectangleArgument tau h0 h1 b hb ell
  have hf (t : I) : Complex.exp ((f t : ℂ)*Complex.I)=
      normalizedValue (cs (circleParameter ((t : ℝ) : Turns))) := by
    change Complex.exp ((intervalArgument ell (projIcc 0 1 zero_le_one (k*(t : ℝ))) : ℂ)*Complex.I)=
      normalizedValue (c (start*circleParameter ((t : ℝ) : Turns)))
    rw [hclock t]
    exact intervalArgument_phase ell _
  have hg (t : I) : Complex.exp ((g t : ℂ)*Complex.I)=
      normalizedValue ((rho.comp ⟨b,b.continuous⟩) (circleParameter ((t : ℝ) : Turns))) :=
    positiveRectangleArgument_lifts tau h0 h1 b hb ell rho he0 he1 hbot hs t
  have hfWind := circle_winding_from_argument cs f hf
  have hgWind := circle_winding_from_argument (rho.comp ⟨b,b.continuous⟩) g hg
  have hdisp : f 1-f 0=g 1-g 0 := by
    change positiveUnitArgument ell k 1-positiveUnitArgument ell k 0=
      positiveRectangleArgument tau h0 h1 b hb ell 1-positiveRectangleArgument tau h0 h1 b hb ell 0
    rw [positiveUnitArgument_one ell k hk,positiveUnitArgument_zero,
      positiveRectangleArgument_one,positiveRectangleArgument_zero]
  have hi : integerWinding cs=integerWinding (rho.comp ⟨b,b.continuous⟩) := by
    apply Int.cast_injective (α:=ℝ)
    apply mul_left_cancel₀ (show 2*Real.pi≠0 by positivity)
    exact hfWind.symm.trans (hdisp.trans hgWind)
  exact (integerWinding_rotatedRatio c start).trans hi
end Poincare4D.ActualUnitCircleRatioExcision
#print axioms Poincare4D.ActualUnitCircleRatioExcision.unitCircleScalarRatioExcisionTarget_holds
