import NativeFiniteDisjointCancelTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeOpenEndPair
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance


open NativeFiniteDisjointCancelTargets

/-- Actual source-data pair producer with a genuine OPEN physical-end
neighborhood. Cone, cancellation constants and new flow are internal outputs. -/
def nativeOpenEndPairTarget [_instT2 : T2Space P] : Prop :=
  ∀ (a b : ℝ) (_data : RawCancelPair (U:=U) g a b),
    ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g →
    ∃ h : CappedCylinder (U:Set P)→ℝ,
      ModifiedWithin g a b h ∧ MorseStrip fiveModel h a b ∧
      (∀ x, h x∈Ioo a b → ¬IsCriticalPointAt fiveModel h x) ∧
      ∃ O : Set (CappedCylinder (U:Set P)), IsOpen O ∧
        range (bottom (U:Set P)) ∪ range (top (U:Set P)) ⊆ O ∧ EqOn h g O

end Poincare4D.NativeRelativeCriticalSwap.NativeOpenEndPair
