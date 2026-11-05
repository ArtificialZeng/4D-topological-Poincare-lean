import WhiskeredLabelTarget

noncomputable section
set_option autoImplicit false
open Set Metric
namespace Poincare4D.ActualOriginalResidualGroupLabels
open WhiskeredWhitney
universe u v w

/-- Actual constant whiskers at the reserved physical intersection. -/
def retainedUnitWhiskers {A : Type u} {B : Type v} {X : Type w}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
    (S : C(A,X)) (f : C(B,X)) (qUnit : A) (y0 : B)
    (hu : S qUnit=f y0) : SheetWhiskers S f where
  base := f y0
  leftAnchor := qUnit
  rightAnchor := y0
  left := (Path.refl (f y0)).cast rfl hu
  right := Path.refl (f y0)

end Poincare4D.ActualOriginalResidualGroupLabels
#print axioms Poincare4D.ActualOriginalResidualGroupLabels.retainedUnitWhiskers
