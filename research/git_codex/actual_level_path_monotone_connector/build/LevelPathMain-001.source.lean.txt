import LevelPathPlacement

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.LevelPathMain
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap MonotoneConnectorTargets ProtectedConnectorTargets
open RegularLevelSmoothTransport LevelPathTargets LevelPathArc LevelPathConnector LevelPathPlacement ProtectedConnectorMain
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

/-- Both actual construction checkpoints composed. The ordinary level
path and the original field placement remain explicit residual leaves. -/
theorem actualLevelPathProtectedTarget_holds :
    actualLevelPathProtectedTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) := by
  intro D₀ l h a b c R B hla hab hbh hc alpha x0 x1 hPath X0 X1 H0 H1 hPlacement
  obtain ⟨delta,hd⟩ := actualLevelPathConnectorTarget_holds D₀ l h a b c R B hla hab hbh hc alpha x0 x1 hPath
  obtain ⟨eta,U0,U1,hU0,hU1,hG⟩ := derive_endpoint_germs D₀ B.dynamics hd hPlacement
  obtain ⟨A,F,H⟩ := actualProtectedConnectorTarget_holds D₀ (bandRoom g l h) (room_open D₀)
    (fun x hx=>hx.2) (room_regular R) a b delta (connectorCurve B.dynamics a b c alpha)
    hd.arc X0 X1 U0 U1 eta hG
  exact ⟨delta,eta,U0,U1,hd,hU0,hU1,hG,A,F,H⟩

#print axioms actualLevelPathProtectedTarget_holds
end Poincare4D.LevelPathMain
