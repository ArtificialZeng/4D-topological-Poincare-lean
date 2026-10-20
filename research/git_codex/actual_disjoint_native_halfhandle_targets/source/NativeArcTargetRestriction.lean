import NativeArcNormalLift
import NativeProductEndCharts

noncomputable section
set_option autoImplicit false
open Set
open scoped Manifold ContDiff
namespace Poincare4D.ActualDisjointNativeHalfhandleTargets
open NativeArcNormalLift NativeSmoothEndCollar

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) X]

/-- The true inverse/source restriction construction, correctly typed for the
arc-times-half-interval source model and the original native target model.
This is the polymorphic analogue of NativeSmoothEndCollar.restrictNativeTarget. -/
def restrictArcNativeTarget
    (A : PartialDiffeomorph arcEndModel endModel ArcEndParameters X ∞)
    (V : Set X) (hV : IsOpen V) :
    PartialDiffeomorph arcEndModel endModel ArcEndParameters X ∞ :=
  (DifferentialGeometry.Topology.PartialDiffeomorph.restrict A.symm V hV).symm

@[simp] theorem restrictArcNativeTarget_apply
    (A : PartialDiffeomorph arcEndModel endModel ArcEndParameters X ∞)
    (V : Set X) (hV : IsOpen V) (q : ArcEndParameters) :
    restrictArcNativeTarget A V hV q = A q := rfl

@[simp] theorem restrictArcNativeTarget_source
    (A : PartialDiffeomorph arcEndModel endModel ArcEndParameters X ∞)
    (V : Set X) (hV : IsOpen V) (q : ArcEndParameters) :
    q ∈ (restrictArcNativeTarget A V hV).source ↔ q ∈ A.source ∧ A q ∈ V := Iff.rfl

@[simp] theorem restrictArcNativeTarget_target
    (A : PartialDiffeomorph arcEndModel endModel ArcEndParameters X ∞)
    (V : Set X) (hV : IsOpen V) :
    (restrictArcNativeTarget A V hV).target = A.target ∩ V := rfl

end Poincare4D.ActualDisjointNativeHalfhandleTargets
