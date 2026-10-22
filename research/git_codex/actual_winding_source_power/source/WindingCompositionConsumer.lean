import WindingComposition
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualWindingSourcePower
open ActualIntegerFramingObstruction
/-- Literal original winding on actual circle composition. -/
theorem raw_composition_winding (c : C(Circle,Punctured)) (h : C(Circle,Circle)) :
    integerWinding (c.comp h)=integerWinding c*integerWinding (phaseInclusion.comp h) :=
  integerWinding_comp c h
#print axioms raw_composition_winding
end Poincare4D.ActualWindingSourcePower
