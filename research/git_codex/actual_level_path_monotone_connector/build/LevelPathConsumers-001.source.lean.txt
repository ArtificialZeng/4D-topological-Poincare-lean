import LevelPathMain

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.LevelPathConsumers
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap MonotoneConnectorTargets ProtectedConnectorTargets
open RegularLevelSmoothTransport LevelPathTargets LevelPathArc LevelPathConnector LevelPathPlacement ProtectedConnectorMain LevelPathMain
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

theorem exact_raw_connector_target :
    actualLevelPathConnectorTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) :=
  actualLevelPathConnectorTarget_holds

theorem exact_raw_protected_target :
    actualLevelPathProtectedTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) :=
  actualLevelPathProtectedTarget_holds

/-- Expanded original-data consumer: NO MonotoneArc, OriginalEndpointGerms,
short-trajectory containment, desired curve or hitting certificate is input. -/
theorem expanded_level_path_original_field_consumer
    (D₀ : OriginalMorseData U g f₀ f₁) (l h a b c : ℝ)
    (R : RegularBand U g l h) (B : SmoothTransportFamily U g D₀.smooth l h R)
    (hla : l<a) (hab : a<b) (hbh : b<h) (hc : c∈Icc l h)
    (alpha : ℝ→CappedCylinder (U:Set P)) (x0 x1 : CappedCylinder (U:Set P))
    (hAlpha : ContMDiff 𝓘(ℝ,ℝ) nativeModel ∞ alpha)
    (hLevel : ∀u∈Icc (0:ℝ) 1,g (alpha u)=c)
    (hInterior : ∀u∈Icc (0:ℝ) 1,nativeModel.IsInteriorPoint (alpha u))
    (hStart : alpha 0=x0) (hFinish : alpha 1=x1)
    (X0 X1 : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x)
    (hs0 : ContMDiff nativeModel nativeModel.tangent ∞
      (fun x=>(⟨x,X0 x⟩ : TangentBundle nativeModel _)))
    (hs1 : ContMDiff nativeModel nativeModel.tangent ∞
      (fun x=>(⟨x,X1 x⟩ : TangentBundle nativeModel _)))
    (H0 H1 : Set (CappedCylinder (U:Set P))) (ho0 : IsOpen H0) (ho1 : IsOpen H1)
    (hDisjoint : Disjoint H0 H1)
    (hPoint0 : B.dynamics.flow x0 (c-a)∈H0) (hPoint1 : B.dynamics.flow x1 (c-b)∈H1)
    (hAgree0 : ∀x∈H0,X0 x=B.dynamics.field x)
    (hAgree1 : ∀x∈H1,X1 x=B.dynamics.field x) :
    let gamma := connectorCurve B.dynamics a b c alpha
    let O := bandRoom g l h
    ∃ (delta eta : ℝ) (U0 U1 : Set (CappedCylinder (U:Set P))),
      DerivedConnector B.dynamics a b c delta alpha x0 x1 ∧
      0<eta ∧ 2*eta<b-a ∧ U0⊆H0 ∧ U1⊆H1 ∧
    ∃ (Y : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x)
      (Psi : ℝ→CappedCylinder (U:Set P)→CappedCylinder (U:Set P))
      (N E0 E1 Ends : Set (CappedCylinder (U:Set P))),
      ContMDiff nativeModel nativeModel.tangent ∞
        (fun x=>(⟨x,Y x⟩ : TangentBundle nativeModel _)) ∧
      IsCompact (tsupport Y) ∧ tsupport Y⊆O ∧
      IsOpen N ∧ gamma '' Icc a b⊆N ∧ N⊆O ∧
      (∀ x∈N,LT.lt (α:=ℝ) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (Y x)) 0) ∧
      (∀ x∈N,dfV fiveModel g (toFiveField Y) x<0) ∧
      (∀ t∈Icc a b,Y (gamma t)= -mfderiv 𝓘(ℝ,ℝ) nativeModel gamma t (1:ℝ)) ∧
      IsOpen E0 ∧ gamma '' Icc a (a+eta)⊆E0 ∧ E0⊆U0 ∧ (∀ x∈E0,Y x=X0 x) ∧
      IsOpen E1 ∧ gamma '' Icc (b-eta) b⊆E1 ∧ E1⊆U1 ∧ (∀ x∈E1,Y x=X1 x) ∧
      IsOpen Ends ∧ range (bottom (U:Set P))∪range (top (U:Set P))⊆Ends ∧
      (∀ x∈Ends,Y x=0) ∧ (∀ x∈Ends,∀ t : ℝ,Psi t x=x) ∧
      (∀ x,Psi 0 x=x) ∧ (∀ x,IsMIntegralCurve (fun t=>Psi t x) Y) ∧
      (∀ x,IsMIntegralCurve (fun t=>Psi t x) (toFiveField Y)) ∧
      (∀ x s t,Psi t (Psi s x)=Psi (s+t) x) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod nativeModel) nativeModel ∞
        (fun z : ℝ×CappedCylinder (U:Set P)=>Psi z.1 z.2) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod fiveModel) fiveModel ∞
        (fun z : ℝ×CappedCylinder (U:Set P)=>Psi z.1 z.2) ∧
      (∀ x,x∉tsupport Y→∀ t,Psi t x=x) ∧
      (∀ s∈Icc a b,∀ t∈Icc a b,Psi (s-t) (gamma s)=gamma t) ∧
      (∀ s∈Icc a b,∀ t∈Icc a b,∀ r∈uIcc 0 (s-t),
        s-r∈Icc a b ∧ Psi r (gamma s)=gamma (s-r) ∧ g (Psi r (gamma s))=s-r) ∧
      (∀ s∈Ioc a b,0<s-a ∧ Psi (s-a) (gamma s)=gamma a ∧
        (∀ r∈Icc 0 (s-a),Psi r (gamma s)∈gamma '' Icc a b) ∧
        (∀ r∈Ico 0 (s-a),a<g (Psi r (gamma s)))) := by
  dsimp only
  have hPath : LevelPath g c alpha x0 x1 := {
    smooth := hAlpha
    level := hLevel
    interior := hInterior
    start := hStart
    finish := hFinish }
  have hp : EndpointPlacement B.dynamics a b c x0 x1 X0 X1 H0 H1 := {
    smooth0 := hs0
    smooth1 := hs1
    open0 := ho0
    open1 := ho1
    disjoint := hDisjoint
    contains0 := hPoint0
    contains1 := hPoint1
    agrees0 := hAgree0
    agrees1 := hAgree1 }
  obtain ⟨delta,eta,U0,U1,hd,hU0,hU1,hG,A,F,H⟩ := exact_raw_protected_target
    D₀ l h a b c R B hla hab hbh hc alpha x0 x1 hPath X0 X1 H0 H1 hp
  refine ⟨delta,eta,U0,U1,hd,hG.positive,hG.short,hU0,hU1,?_⟩
  exact ⟨A.V,F.flow,A.N,A.E0,A.E1,A.endOpen,A.smooth,A.compact,A.support,
    A.openN,A.contains,A.subset,A.negativeNative,A.negativeFive,A.along,
    A.open0,A.contains0,A.subset0,A.germ0,A.open1,A.contains1,A.subset1,A.germ1,
    A.openEnd,A.containsEnds,A.zeroEnds,F.fixedEndOpen,F.initial,F.integral,F.integralFive,
    F.add,F.smooth,F.smoothFive,F.stationary,H.orbit,H.whole,H.first⟩


#print axioms exact_raw_connector_target
#print axioms exact_raw_protected_target
#print axioms expanded_level_path_original_field_consumer
end Poincare4D.LevelPathConsumers
