import NativeCancelPhysicalEnds
import NativeNormalChartInterior
import NativeCompactGradientSlab

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCancelInteriorBadSet
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Actual bad set for the original field, with no flow or clearance input.
The set contains ALL old closed-small chart balls, a stronger requirement
than only containing the open-small balls used by the old unitRegion. -/
def nativeCancelInteriorBadSetTarget [T2Space P] : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (k : NativeCancelFieldAssembly.Parameters D F hp hq),
    ∃ A : Set (CappedCylinder (U:Set P)),
      IsCompact A ∧ IsClosed A ∧
      (∀ x∈A, nativeModel.IsInteriorPoint x) ∧ k.carrier⊆A ∧
      (∀ r hr, D.closedSmallBall r hr⊆A) ∧
      Disjoint A (range (bottom (U:Set P))∪range (top (U:Set P))) ∧
      ∀ x, g x∈Icc a b → x∉A → dfV fiveModel g k.field x = -1

#print nativeCancelInteriorBadSetTarget
end Poincare4D.NativeRelativeCriticalSwap.NativeCancelInteriorBadSet
