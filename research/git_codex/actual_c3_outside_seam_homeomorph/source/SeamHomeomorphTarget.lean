import SeamSourcePolar
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualC3OutsideSeamHomeomorph
open ActualC3OutsideSeamSource

/-- Frozen alias of the exact root source-chart contract, without added hypotheses. -/
def seamHomeomorphTarget : Prop := seamSourceChartTarget
lemma seamHomeomorphTarget_eq : seamHomeomorphTarget = seamSourceChartTarget := rfl

end Poincare4D.ActualC3OutsideSeamHomeomorph
#print Poincare4D.ActualC3OutsideSeamHomeomorph.seamHomeomorphTarget
#print Poincare4D.ActualC3OutsideSeamSource.seamSourceChartTarget
