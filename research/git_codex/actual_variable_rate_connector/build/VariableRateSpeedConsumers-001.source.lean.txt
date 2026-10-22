import VariableRateRetiming

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff Classical
namespace Poincare4D.VariableRateSpeedConsumers
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap MonotoneConnectorTargets ProtectedConnectorTargets
open RegularLevelSmoothTransport LevelPathTargets VariableRateTargets VariableRateSpeedTargets VariableRateProfile VariableRateClock VariableRateMain VariableRateArc VariableRateRetiming InteriorCorridorField
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

theorem exact_raw_rate_matched_target :
    actualRateMatchedProtectedTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) :=
  actualRateMatchedProtectedTarget_holds

/-- Raw ORIGINAL Xi are supplied only through their actual positive
speeds and normalized-band agreement. No OriginalEndpointGerms is supplied. -/
theorem expanded_normalized_original_speed_consumer
    (D₀ : OriginalMorseData U g f₀ f₁) (l h a b c delta0 : ℝ)
    (R : RegularBand U g l h) (B : SmoothTransportFamily U g D₀.smooth l h R)
    (alpha : ℝ→CappedCylinder (U:Set P)) (x0 x1 : CappedCylinder (U:Set P))
    (D : DerivedConnector B.dynamics a b c delta0 alpha x0 x1)
    (X0 X1 : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x)
    (hs0 : ContMDiff nativeModel nativeModel.tangent ∞ (fun x=>(⟨x,X0 x⟩ : TangentBundle nativeModel _)))
    (hs1 : ContMDiff nativeModel nativeModel.tangent ∞ (fun x=>(⟨x,X1 x⟩ : TangentBundle nativeModel _)))
    (H0 H1 : Set (CappedCylinder (U:Set P))) (ho0 : IsOpen H0) (ho1 : IsOpen H1)
    (hdis : Disjoint H0 H1)
    (hpoint0 : B.dynamics.flow x0 (c-a)∈H0) (hpoint1 : B.dynamics.flow x1 (c-b)∈H1)
    (hpos0 : ∀x∈H0,0<modelSpeed g X0 x) (hpos1 : ∀x∈H1,0<modelSpeed g X1 x)
    (hagree0 : ∀x∈H0,X0 x=modelSpeed g X0 x • B.dynamics.field x)
    (hagree1 : ∀x∈H1,X1 x=modelSpeed g X1 x • B.dynamics.field x) :
    ∃(S : SpeedProfile g a b (connectorCurve B.dynamics a b c alpha) X0 X1 H0 H1)
      (tau lam : ℝ→ℝ) (T delta eta : ℝ) (U0 U1 : Set (CappedCylinder (U:Set P))),
      IntegralClock S.speed a tau lam ∧ T=tau b ∧ 0<T ∧ lam T=b ∧
      PositiveArc g (bandRoom g l h) 0 T delta ((connectorCurve B.dynamics a b c alpha) ∘ lam) ∧
      U0⊆H0 ∧ U1⊆H1 ∧
      OriginalEndpointGerms g (bandRoom g l h) 0 T eta
        ((connectorCurve B.dynamics a b c alpha) ∘ lam) X0 X1 U0 U1 ∧
      ∃(A : ProtectedField g (bandRoom g l h) 0 T eta
          ((connectorCurve B.dynamics a b c alpha) ∘ lam) X0 X1 U0 U1)
        (F : CompleteProtectedFlow A),VariablePassage A F := by
  have hp : RatePlacement B.dynamics a b c x0 x1 X0 X1 H0 H1 := {
    smooth0 := hs0
    smooth1 := hs1
    open0 := ho0
    open1 := ho1
    disjoint := hdis
    contains0 := hpoint0
    contains1 := hpoint1
    positive0 := hpos0
    positive1 := hpos1
    agrees0 := hagree0
    agrees1 := hagree1 }
  exact exact_raw_rate_matched_target D₀ l h a b c delta0 R B alpha x0 x1 D X0 X1 H0 H1 hp

#print axioms exact_raw_rate_matched_target
#print axioms expanded_normalized_original_speed_consumer
end Poincare4D.VariableRateSpeedConsumers
