import CompactBandField

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.CompactBandMain
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap RegularLevelSmoothTransport VariableRateSpeedTargets PrescribedBandTargets
open CompactBandTargets CompactBandField
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

/-- The proved completion consumes THIS compact-modified SlabField, and
the old transport constructor retains its identical native field and flow. -/
theorem compactPrescribedRegularBandTarget_holds :
    compactPrescribedRegularBandTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) := by
  intro D₀ lo hi hlo R K0 K1 X0 X1 O0 O1 h
  obtain ⟨A⟩ := compactPrescribedBandFieldTarget_holds D₀ lo hi hlo R K0 K1 X0 X1 O0 O1 h
  obtain ⟨F,hF⟩ := PrescribedBandMain.complete_of_slab D₀ A.new
  exact ⟨A,transportFamilyOfFlow F,hF⟩

#print axioms compactPrescribedRegularBandTarget_holds
end Poincare4D.CompactBandMain
