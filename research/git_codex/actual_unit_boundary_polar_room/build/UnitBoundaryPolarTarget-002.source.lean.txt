import NativeTwistRoomTarget
import SameGPushNativeMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitBoundaryPolarRoom
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm
abbrev Four := ActualBoundaryTwistStrip.Four
abbrev sourceModel := ActualNativeTwistRoom.sourceModel
abbrev nativeCenter : Four := ActualNativeTwistRoom.center

/-- Literal OLD clock and Four order (u,x,v,y). -/
def polarParam (theta0 : Circle) (beta : ℂ) (q : Four) : ℂ × ℂ :=
  ((theta0 : ℂ) * Complex.exp (Complex.I * ((q 0 : ℂ) - 1/2)) * (1-(q 2 : ℂ)),
   beta + ((q 1 : ℂ) + Complex.I * (q 3 : ℂ)))

def polarLinear (theta0 : Circle) (q : Four) : ℂ × ℂ :=
  ((theta0 : ℂ) * (Complex.I * (q 0 : ℂ) - (q 2 : ℂ)),
   (q 1 : ℂ) + Complex.I * (q 3 : ℂ))

def polarLinearInverse (theta0 : Circle) (p : ℂ × ℂ) : Four :=
  ![(p.1/(theta0 : ℂ)).im,p.2.re,-(p.1/(theta0 : ℂ)).re,p.2.im]

structure PolarJet (theta0 : Circle) (beta : ℂ) where
  L : Four ≃L[ℝ] (ℂ × ℂ)
  linear : ∀ q,L q=polarLinear theta0 q
  inverse : ∀ p,L.symm p=polarLinearInverse theta0 p
  smooth : ContDiff ℝ ∞ (polarParam theta0 beta)
  actual_derivative : HasFDerivAt (polarParam theta0 beta) (L : Four →L[ℝ] (ℂ × ℂ)) nativeCenter

structure PolarRoom {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (cap : ℂ → X) (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X) where
  polar : PartialDiffeomorph sourceModel ICoord Four (ℂ × ℂ) ∞
  polar_formula : ∀ q,polar q=polarParam theta0 beta q
  chart : PartialDiffeomorph sourceModel JFour Four X ∞
  chart_eq : chart=polar.trans c
  center_source : nativeCenter∈chart.source
  center_coordinates : polar nativeCenter=((theta0 : ℂ),beta)
  center_value : chart nativeCenter=cap theta0
  source_coordinates : ∀ q∈chart.source,polarParam theta0 beta q∈c.source
  formula : ∀ q,chart q=c (polarParam theta0 beta q)
  source_clock : ∀ q∈chart.source,|q 2|<min (a/2) (1/2)
  target_in : chart.target⊆U
  source_values : ∀ q∈chart.source,chart q∈U
  baseline : ∀ u v, ![u,0,v,0]∈chart.source →
    chart ![u,0,v,0]=cap ((theta0 : ℂ)*Complex.exp (Complex.I*((u : ℂ)-1/2))*(1-(v : ℂ)))
  prescribed_ray : ∀ u r, ![u,r,0,0]∈chart.source →
    chart ![u,r,0,0]=c ((theta0 : ℂ)*Complex.exp (Complex.I*((u : ℂ)-1/2)),beta+(r : ℂ))

/-- No invertibility input; the actual explicit CLE is an output. -/
def unitBoundaryPolarJetTarget : Prop :=
  ∀ (theta0 : Circle) (beta : ℂ),Nonempty (PolarJet theta0 beta)

/-- Only the original literal collar law and actual caller/source data are inputs. -/
def unitBoundaryPolarRoomTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X),
    0<a → ((theta0 : ℂ),beta)∈c.source → IsOpen U → c ((theta0 : ℂ),beta)∈U →
    (∀ z : ℂ,|‖z‖-1|<a → cap z=c (z,beta)) →
    Nonempty (PolarRoom cap c theta0 beta a U)
end Poincare4D.ActualUnitBoundaryPolarRoom
#print axioms Poincare4D.ActualUnitBoundaryPolarRoom.unitBoundaryPolarJetTarget
#print axioms Poincare4D.ActualUnitBoundaryPolarRoom.unitBoundaryPolarRoomTarget
