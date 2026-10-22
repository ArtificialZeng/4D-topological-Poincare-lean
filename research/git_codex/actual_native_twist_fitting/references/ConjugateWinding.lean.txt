import FramingNaturalityTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology TopologicalSpace unitInterval
open scoped Classical
namespace Poincare4D.ActualFramingCoordinateNaturality
open ActualIntegerFramingObstruction ActualWindingTwistAdditivity

def conjugateLoop (c : C(Circle,Punctured)) : C(Circle,Punctured) :=
  ⟨fun u=>⟨(starRingEnd ℂ) (c u).val,by simpa using (c u).property⟩,
    (Complex.continuous_conj.comp (continuous_subtype_val.comp c.continuous)).subtype_mk _⟩

theorem normalized_conjugateLoop (c : C(Circle,Punctured)) (u : Circle) :
    normalizedValue (conjugateLoop c u)=(starRingEnd ℂ) (normalizedValue (c u)) := by
  change (starRingEnd ℂ) (c u).val/(‖(starRingEnd ℂ) (c u).val‖ : ℂ)=
    (starRingEnd ℂ) ((c u).val/(‖(c u).val‖ : ℂ))
  simp

theorem integerWinding_conjugateLoop (c : C(Circle,Punctured)) :
    integerWinding (conjugateLoop c)= -integerWinding c := by
  let f : C(I,ℝ) := ⟨fun t=> -realArgument c t,(realArgument c).continuous.neg⟩
  have hf (t : I) : Complex.exp ((f t : ℂ)*Complex.I)=
      normalizedValue (conjugateLoop c (circleParameter ((t : ℝ) : Turns))) := by
    have he : (starRingEnd ℂ) ((realArgument c t : ℂ)*Complex.I)=
        ((-realArgument c t : ℝ) : ℂ)*Complex.I := by simp
    change Complex.exp (((-realArgument c t : ℝ) : ℂ)*Complex.I)=_
    rw [←he,Complex.exp_conj,realArgument_phase]
    exact (normalized_conjugateLoop c _).symm
  have hdisp := realArgument_independent (conjugateLoop c) f hf
  apply Int.cast_injective (α:=ℝ)
  apply mul_left_cancel₀ (show 2*Real.pi≠0 by positivity)
  rw [Int.cast_neg]
  calc
    2*Real.pi*(integerWinding (conjugateLoop c) : ℝ)=
      realArgument (conjugateLoop c) 1-realArgument (conjugateLoop c) 0 :=
        (realArgument_endpoint _).symm
    _=f 1-f 0 := hdisp.symm
    _=2*Real.pi*(-(integerWinding c : ℝ)) := by
      dsimp [f]
      linarith [realArgument_endpoint c]

theorem integerWinding_const (a : Punctured) :
    integerWinding (ContinuousMap.const Circle a)=0 := by
  apply (integerWinding_null_iff _).mp
  exact ⟨a,ContinuousMap.Homotopic.refl _⟩

theorem integerWinding_constant_product (a : Punctured) (c : C(Circle,Punctured)) :
    integerWinding (loopProduct (ContinuousMap.const Circle a) c)=integerWinding c := by
  rw [integerWinding_loopProduct,integerWinding_const,zero_add]

end Poincare4D.ActualFramingCoordinateNaturality
#print axioms Poincare4D.ActualFramingCoordinateNaturality.integerWinding_conjugateLoop
