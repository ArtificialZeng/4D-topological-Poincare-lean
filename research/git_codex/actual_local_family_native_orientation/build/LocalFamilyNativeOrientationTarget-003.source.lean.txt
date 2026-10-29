import LocalAtlas
import DifferentialGeometry.Topology.Manifold.Orientation

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualLocalFamilyNativeOrientation
open Set Function Metric Topology Bundle
open scoped Manifold ContDiff
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (Ambient)
open InteriorHalfSpace (E4)
open GlobalPlumbingInteriorAtlas (ambientEquiv)

def halfModelCoordinatePositiveTarget : Prop :=
  ∀ (τ : Ambient → Ambient) (y : E4), 0 < y 0 →
    DifferentiableAt ℝ τ (ambientEquiv.symm (logMap y)) →
    0 < LinearMap.det (fderiv ℝ τ (ambientEquiv.symm (logMap y))).toLinearMap →
    0 < LinearMap.det (fderiv ℝ (fun z : E4 =>
      expMap (ambientEquiv (τ (ambientEquiv.symm (logMap z))))) y).toLinearMap

def PositivePhysicalChanges {M : Type} [TopologicalSpace M] {ι : Type}
    {src : ι → Set Ambient} (map : ∀ i, src i → M) : Prop :=
  ∀ i j, ∃ τ : Ambient → Ambient,
    ContDiffOn ℝ ∞ τ (overlapDom map i j) ∧
    (∀ (p : src i) (q : src j),map i p=map j q → (q:Ambient)=τ p) ∧
    ∀ z∈overlapDom map i j,0 < LinearMap.det (fderiv ℝ τ z).toLinearMap

def localFamilyNativePositiveTarget : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] (ι : Type)
    (src : ι → Set Ambient) (map : ∀ i, src i → M) (h : LocalFamily src map),
    PositivePhysicalChanges map →
    letI := lChartedSpace h
    letI := lIsManifold h
    ∀ p x : M,
      ∀ hx : x∈(trivializationAt E4 (TangentSpace (𝓡∂ 4)) p).baseSet,
      0 < LinearMap.det (DifferentialGeometry.tangentChartEquiv (𝓡∂ 4) M p x hx).toLinearMap

def localFamilyOrientationTarget : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] (ι : Type)
    (src : ι → Set Ambient) (map : ∀ i, src i → M) (h : LocalFamily src map),
    PositivePhysicalChanges map →
    letI := lChartedSpace h
    letI := lIsManifold h
    Nonempty (DifferentialGeometry.ManifoldOrientation (𝓡∂ 4) M 4)

end Poincare4D.ActualLocalFamilyNativeOrientation
#print axioms Poincare4D.ActualLocalFamilyNativeOrientation.halfModelCoordinatePositiveTarget
#print axioms Poincare4D.ActualLocalFamilyNativeOrientation.localFamilyNativePositiveTarget
#print axioms Poincare4D.ActualLocalFamilyNativeOrientation.localFamilyOrientationTarget
