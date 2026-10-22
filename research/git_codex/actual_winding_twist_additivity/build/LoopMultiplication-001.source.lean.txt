import WindingTwistTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology TopologicalSpace unitInterval
open scoped Classical
namespace Poincare4D.ActualWindingTwistAdditivity
open ActualIntegerFramingObstruction

@[simp] theorem loopProduct_value (c₁ c₂ : C(Circle,Punctured)) (u : Circle) :
    (loopProduct c₁ c₂ u).val=(c₁ u).val*(c₂ u).val := rfl

theorem normalized_loopProduct (c₁ c₂ : C(Circle,Punctured)) (u : Circle) :
    normalizedValue (loopProduct c₁ c₂ u)=
      normalizedValue (c₁ u)*normalizedValue (c₂ u) := by
  change ((c₁ u).val*(c₂ u).val)/(‖(c₁ u).val*(c₂ u).val‖ : ℂ)=
    ((c₁ u).val/(‖(c₁ u).val‖ : ℂ))*((c₂ u).val/(‖(c₂ u).val‖ : ℂ))
  rw [norm_mul,Complex.ofReal_mul]
  exact mul_div_mul_comm _ _ _ _

/-- The sum of the actual selected real argument lifts lifts the ORIGINAL
pointwise product phase. Independence of arbitrary initial lift constants
therefore identifies its endpoint displacement with the existing winding. -/
theorem integerWinding_loopProduct (c₁ c₂ : C(Circle,Punctured)) :
    integerWinding (loopProduct c₁ c₂)=integerWinding c₁+integerWinding c₂ := by
  let f : C(I,ℝ) := ⟨fun t=>realArgument c₁ t+realArgument c₂ t,
    (realArgument c₁).continuous.add (realArgument c₂).continuous⟩
  have hf (t : I) : Complex.exp ((f t : ℂ)*Complex.I)=
      normalizedValue (loopProduct c₁ c₂ (circleParameter ((t : ℝ) : Turns))) := by
    change Complex.exp (((realArgument c₁ t+realArgument c₂ t : ℝ) : ℂ)*Complex.I)=_
    rw [Complex.ofReal_add,add_mul,Complex.exp_add,realArgument_phase,realArgument_phase]
    exact (normalized_loopProduct c₁ c₂ _).symm
  have hdisplacement := realArgument_independent (loopProduct c₁ c₂) f hf
  apply Int.cast_injective (α:=ℝ)
  apply mul_left_cancel₀ (show 2*Real.pi≠0 by positivity)
  rw [Int.cast_add]
  calc
    2*Real.pi*(integerWinding (loopProduct c₁ c₂) : ℝ)=
      realArgument (loopProduct c₁ c₂) 1-realArgument (loopProduct c₁ c₂) 0 :=
        (realArgument_endpoint _).symm
    _=f 1-f 0 := hdisplacement.symm
    _=2*Real.pi*((integerWinding c₁ : ℝ)+(integerWinding c₂ : ℝ)) := by
      dsimp [f]
      linarith [realArgument_endpoint c₁,realArgument_endpoint c₂]

/-- All integer twists, including negative twists, on ANY original loop. -/
theorem integerWinding_coordinate_twist (c : C(Circle,Punctured)) (n : ℤ) :
    integerWinding (loopProduct c (standardTwist n))=integerWinding c+n := by
  rw [integerWinding_loopProduct,integerWinding_standardTwist]

theorem windingProductTarget_holds : windingProductTarget :=
  ⟨integerWinding_loopProduct,integerWinding_coordinate_twist⟩

end Poincare4D.ActualWindingTwistAdditivity
#print axioms Poincare4D.ActualWindingTwistAdditivity.integerWinding_loopProduct
#print axioms Poincare4D.ActualWindingTwistAdditivity.windingProductTarget_holds
