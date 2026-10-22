import WholeBoundaryIndexFinal
noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology unitInterval
open scoped Classical ContDiff
namespace Poincare4D.ActualTwistWholeBoundaryIndex
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch
open ActualIntegerFramingObstruction ActualNegativeLocalWinding ActualWholePatchQuotient
open ActualPositiveBoundaryTwist RectangleExcisionTakeover

theorem twistWholeBoundaryIndexTarget_expanded :
∃ (τ : ℝ) (Rminus Rplus : Plane→Four→L[ℝ]ℂ),
    1/4 < τ ∧ τ < 3/4 ∧ flatTime τ=1/4 ∧ 0 < deriv flatTime τ ∧
    WholeCoordinates τ Rminus ∧ PositiveWholeCoordinates τ Rplus ∧
    (∀ q w, Rplus q w= -(starRingEnd ℂ) (Rminus q (T w))) ∧
    Matrix.det (orientedMatrix (τ,1/4))=1 ∧
    Matrix.det (orientedMatrixPlus (τ,1/4))=1 ∧
    ∃ b : Circle ≃ₜ frontier RectangleRadialExcision.rectangle,
      (∀ z, (b z).val=RectangleRadialExcision.boundaryPoint τ z) ∧
      ∃ cminus cplus : C(Circle,Punctured),
        (∀ z, (cminus z).val=Rminus (planeOf (b z).val) ClosedBoundaryTwistPatch.e1) ∧
        (∀ z, (cplus z).val=Rplus (planeOf (b z).val) ClosedBoundaryTwistPatch.e1) ∧
        (∀ z, (cplus z).val=(starRingEnd ℂ) (cminus z).val) ∧
        integerWinding cminus= -1 ∧ integerWinding cplus=1 :=
  twistWholeBoundaryIndexTarget_holds

theorem rectangleRadialExcisionTarget_produced : RectangleRadialExcision.rectangleRadialExcisionTarget :=
  scalarToFullTarget_holds scalarInput_produced

#print axioms rectangleRadialExcisionTarget_produced
#print axioms twistWholeBoundaryIndexTarget_expanded
end Poincare4D.ActualTwistWholeBoundaryIndex
