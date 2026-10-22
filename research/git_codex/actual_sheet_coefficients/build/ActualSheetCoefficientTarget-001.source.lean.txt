import ActualIntersectionSignConsumers
import TransverseSignedBoundaries
import PairedDerivativeEquiv
import CoordinateSphereDerivatives

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped Manifold ContDiff unitInterval BigOperators
namespace Poincare4D.ActualSheetCoefficients
open CleanSphereArcs SignedWhitneyFillings SmoothSignedWhitneyBoundaries
open ActualIntersectionSign TransverseSphereIntersections
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩
variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [T2Space X] [IsManifold (𝓡∂ 4) ∞ X]

/-- Actual chosen source-chart derivative, inverse source chart coordinates,
then actual derivative of f, then the chosen ambient chart at f(a). -/
def firstSheetDerivative (f : C(SphereTwo,X)) (a : SphereTwo) : E2 →L[ℝ] E4 :=
  representDerivative (chartTangentEquiv (𝓡 2) a).symm
    (chartTangentEquiv (𝓡∂ 4) (f a)) (mfderiv (𝓡 2) (𝓡∂ 4) f a)

/-- g's ACTUAL derivative equality-transported to f(a)'s SAME tangent fiber,
using the SAME ambient chart, with its own actual inverse source chart. -/
def secondSheetDerivative (f g : C(SphereTwo,X)) (a b : SphereTwo) (h : f a=g b) :
    E2 →L[ℝ] E4 :=
  representDerivative (chartTangentEquiv (𝓡 2) b).symm
    (chartTangentEquiv (𝓡∂ 4) (f a))
    ((equalTangentFiber (𝓡∂ 4) h.symm).toContinuousLinearMap.comp
      (mfderiv (𝓡 2) (𝓡∂ 4) g b))

def meetingCoefficient (f g : C(SphereTwo,X)) (a b : SphereTwo) (h : f a=g b) : ℤ :=
  localSign (sheetDerivativeMatrix (coordinateDerivative (firstSheetDerivative f a)))
    (sheetDerivativeMatrix (coordinateDerivative (secondSheetDerivative f g a b h)))

def actualMeetingEquality (f g : C(SphereTwo,X)) (x : ActualIntersection f g) :
    f (leftPreimage f g x).val=g (rightPreimage f g x).val :=
  (leftPreimage f g x).property.trans (rightPreimage f g x).property.symm

/-- Computed LOCAL CHART coefficient, not an assigned geometric/global sign.
Ordered Pi coordinates are root's actual E2/E4 continuous-linear equivalences. -/
def actualSheetCoefficient (f g : C(SphereTwo,X)) (x : ActualIntersection f g) : ℤ :=
  meetingCoefficient f g (leftPreimage f g x).val (rightPreimage f g x).val
    (actualMeetingEquality f g x)

/-- The actual original sheet germ in its genuine chosen extended charts. -/
def originalSheetGerm (f : C(SphereTwo,X)) (a : SphereTwo) : E2 → E4 :=
  writtenInExtChartAt (𝓡 2) (𝓡∂ 4) a f

def sourceCoordinate (a : SphereTwo) : E2 := extChartAt (𝓡 2) a a

/-- Frozen CP1: no sign, desired invertibility, chart matrix success or
matching is a raw input. All coefficients are computed from original mfderiv. -/
def actualOriginalSheetCoefficientTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [T2Space X] [IsManifold (𝓡∂ 4) ∞ X] (f g : C(SphereTwo,X)),
    Injective f → Injective g →
    ContMDiff (𝓡 2) (𝓡∂ 4) ∞ f → ContMDiff (𝓡 2) (𝓡∂ 4) ∞ g →
    (∀ a, Injective (mfderiv (𝓡 2) (𝓡∂ 4) f a)) →
    (∀ b, Injective (mfderiv (𝓡 2) (𝓡∂ 4) g b)) →
    (∀ a b (h : f a=g b), SphereMeetTransverseAt (𝓡∂ 4) f g a b h) →
    (range f ∩ range g).Finite →
    (∀ x : ActualIntersection f g, actualSheetCoefficient f g x=1 ∨
      actualSheetCoefficient f g x= -1) ∧
    (∀ a b (h : f a=g b),
      ((firstSheetDerivative f a).coprod (-secondSheetDerivative f g a b h)).IsInvertible) ∧
    (∀ (x : ActualIntersection f g) a b (ha : f a=x.val) (hb : g b=x.val),
      actualSheetCoefficient f g x=meetingCoefficient f g a b (ha.trans hb.symm)) ∧
    (∀ a b (h : f a=g b),
      let A := firstSheetDerivative f a
      let B := secondSheetDerivative f g a b h
      let F := originalSheetGerm f a
      let G := originalSheetGerm g b
      let z := Fin.append (euclideanCoordinates2 (sourceCoordinate a))
        (euclideanCoordinates2 (sourceCoordinate b))
      HasFDerivAt F A (sourceCoordinate a) ∧ HasFDerivAt G B (sourceCoordinate b) ∧
      sheetDifference (coordinateSheet F) (coordinateSheet G) z=0 ∧
      derivativeMatrix (fderiv ℝ (sheetDifference (coordinateSheet F) (coordinateSheet G)) z)=
        jointMatrix (sheetDerivativeMatrix (coordinateDerivative A))
          (-sheetDerivativeMatrix (coordinateDerivative B)) ∧
      ((SignType.sign (derivativeMatrix (fderiv ℝ
        (sheetDifference (coordinateSheet F) (coordinateSheet G)) z)).det : SignType) : ℤ)=
          meetingCoefficient f g a b h)

end Poincare4D.ActualSheetCoefficients
