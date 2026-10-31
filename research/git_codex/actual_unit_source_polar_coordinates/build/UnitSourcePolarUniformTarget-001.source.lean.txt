import UnitSourcePolarTarget
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitSourcePolarCoordinates
open Set Metric
/-- A common fitting bound: the independent physical integer patch may choose ANY smaller epsilon. -/
def unitSourceUniformFitTarget : Prop :=
  ∀ (theta0 : Circle) (a : ℝ) (D : SourcePolarData theta0 a),
    ∃ bound : ℝ,0<bound ∧ bound≤1/4 ∧
    ∀ eps : ℝ,0<eps → eps<bound →
      ∀ q∈(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 2),sourceScale eps q∈D.chart.source
end Poincare4D.ActualUnitSourcePolarCoordinates
#print axioms Poincare4D.ActualUnitSourcePolarCoordinates.unitSourceUniformFitTarget
