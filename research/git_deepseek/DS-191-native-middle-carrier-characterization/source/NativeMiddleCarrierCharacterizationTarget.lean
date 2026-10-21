import NativeMiddleField

/-! Actual two-sided closed-carrier membership, retaining the original raw
middle parameters. This is an OPEN proof target, not a new certificate. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeMiddleCarrierCharacterizationTargets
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

/-- On the ACTUAL oriented tube, the EXISTING closed flow carrier is exactly
its closed height slab and the closed ζ-normal ball. Both directions use ≤.
No compactness, successful membership or ζ bound is added as a premise. -/
def nativeMiddleCarrierCharacterizationTarget [_instT2 : T2Space P] : Prop :=
  ∀ {crit : Finset (CappedCylinder (U:Set P))}
    (D : GradientLikeStrip fiveModel g a b crit) (F : RelativeGradientFlow D)
    {q : CappedCylinder (U:Set P)} (hq : q∈crit)
    (c : NativeMiddleField.Parameters D F hq)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (x : CappedCylinder (U:Set P)), x∈c.orientedTube →
    (x∈c.carrier ↔
      g x∈Icc (c.c₁-c.η/2) (c.c₂+c.η/2) ∧ ‖c.ζ x‖≤c.δ')

#check @nativeMiddleCarrierCharacterizationTarget
#print nativeMiddleCarrierCharacterizationTarget
end Poincare4D.NativeRelativeCriticalSwap.NativeMiddleCarrierCharacterizationTargets
