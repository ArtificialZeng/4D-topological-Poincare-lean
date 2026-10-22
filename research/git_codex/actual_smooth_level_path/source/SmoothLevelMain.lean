import SmoothLevelActual

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.SmoothLevelMain
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap MonotoneConnectorTargets ProtectedConnectorTargets
open RegularLevelSmoothTransport LevelPathTargets SmoothLevelTargets SmoothLevelActual LevelPathMain
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

/-- No smooth-path input: the continuous level path is first genuinely
smoothed in the actual level atlas, then consumed by both prior producers. -/
theorem actualContinuousLevelProtectedTarget_holds :
    actualContinuousLevelProtectedTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) := by
  intro D₀ l h a b c R B hla hab hbh hc x0 x1 p hpLevel hpInterior X0 X1 H0 H1 hPlacement
  obtain ⟨alpha,ha⟩ := actualSmoothLevelPathTarget_holds D₀ l h c R hc x0 x1 p hpLevel hpInterior
  obtain ⟨delta,eta,U0,U1,hd,hU0,hU1,hG,A,F,H⟩ := actualLevelPathProtectedTarget_holds
    D₀ l h a b c R B hla hab hbh hc alpha x0 x1 ha.path X0 X1 H0 H1 hPlacement
  exact ⟨alpha,delta,eta,U0,U1,ha,hd,hU0,hU1,hG,A,F,H⟩

#print axioms actualContinuousLevelProtectedTarget_holds
end Poincare4D.SmoothLevelMain
