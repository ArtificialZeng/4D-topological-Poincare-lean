import WholePatchMain
import PositiveFinal
import ExcisionTakeoverConsumer
noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology unitInterval
open scoped Classical ContDiff
namespace Poincare4D.ActualTwistWholeBoundaryIndex
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch
open ActualIntegerFramingObstruction ActualNegativeLocalWinding ActualWholePatchQuotient
open ActualPositiveBoundaryTwist RectangleExcisionTakeover

def planeOf (z : ℂ) : Plane := (z.re,z.im)

def PositiveWholeCoordinates (τ : ℝ) (R : Plane→Four→L[ℝ]ℂ) : Prop :=
  ContinuousOn R ClosedBoundaryTwistPatch.rectangle ∧
  (∀ q∈ClosedBoundaryTwistPatch.rectangle,
    (R q).ker=(fderiv ℝ Fplus q).range ∧ Surjective (R q) ∧
    ∃ E : Qplus q ≃L[ℝ]ℂ, ∀ w, E (Submodule.Quotient.mk w)=R q w) ∧
  (∀ w, R (τ,1/4) w=complexify (readingPlus (τ,1/4) w))

def twistWholeBoundaryIndexTarget : Prop :=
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
        integerWinding cminus= -1 ∧ integerWinding cplus=1

def conditionalWholeBoundaryIndexTarget : Prop :=
  (∀ τ : ℝ, 0 < τ → τ < 1 → ScalarInput τ) → twistWholeBoundaryIndexTarget

#print axioms twistWholeBoundaryIndexTarget
#print axioms conditionalWholeBoundaryIndexTarget
end Poincare4D.ActualTwistWholeBoundaryIndex
