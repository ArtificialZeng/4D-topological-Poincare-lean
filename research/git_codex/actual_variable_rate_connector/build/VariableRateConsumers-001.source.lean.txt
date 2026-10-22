import VariableRateMain

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.VariableRateConsumers
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap InteriorCorridorTargets MonotoneConnectorTargets ProtectedConnectorTargets ProtectedConnectorField ProtectedConnectorFlow NativeFlow ProtectedConnectorMain
open VariableRateTargets VariableRateArc VariableRateField VariableRateMain InteriorCorridorField
open NativeRelativeCriticalSwap.NativeLocalRateCutoff
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

theorem exact_raw_field_target :
    actualVariableRateFieldTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) :=
  actualVariableRateFieldTarget_holds

theorem exact_raw_protected_connector_target :
    actualVariableRateProtectedTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) :=
  actualVariableRateProtectedTarget_holds

/-- Literal ORIGINAL input consumer: supplied old fields are retained on
full open buffers, while complete smooth flow and first hitting are produced. -/
theorem expanded_variable_rate_original_field_consumer
    (D₀ : OriginalMorseData U g f₀ f₁)
    (O : Set (CappedCylinder (U:Set P))) (hO : IsOpen O)
    (hInt : ∀ x∈O,nativeModel.IsInteriorPoint x)
    (hReg : ∀ x∈O,¬IsCriticalPointAt nativeModel g x)
    (a b delta : ℝ) (hab : a<b) (hdelta : 0<delta)
    (gamma : ℝ→CappedCylinder (U:Set P))
    (hgamma : ContMDiffOn 𝓘(ℝ,ℝ) nativeModel ∞ gamma (Ioo (a-delta) (b+delta)))
    (hInside : ∀t∈Ioo (a-delta) (b+delta),gamma t∈O)
    (hPositive : ∀t∈Ioo (a-delta) (b+delta),LT.lt (α:=ℝ) 0
      (mfderiv nativeModel 𝓘(ℝ,ℝ) g (gamma t)
        (mfderiv 𝓘(ℝ,ℝ) nativeModel gamma t (1:ℝ))))
    (X0 X1 : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x)
    (hs0 : ContMDiff nativeModel nativeModel.tangent ∞
      (fun x=>(⟨x,X0 x⟩ : TangentBundle nativeModel _)))
    (hs1 : ContMDiff nativeModel nativeModel.tangent ∞
      (fun x=>(⟨x,X1 x⟩ : TangentBundle nativeModel _)))
    (U0 U1 : Set (CappedCylinder (U:Set P))) (ho0 : IsOpen U0) (ho1 : IsOpen U1)
    (hU0 : U0⊆O) (hU1 : U1⊆O) (hdisjoint : Disjoint U0 U1)
    (eta : ℝ) (heta : 0<eta) (hshort : 2*eta<b-a)
    (hK0 : gamma '' Icc a (a+eta)⊆U0) (hK1 : gamma '' Icc (b-eta) b⊆U1)
    (hn0 : ∀ x∈U0,LT.lt (α:=ℝ) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (X0 x)) 0)
    (hn1 : ∀ x∈U1,LT.lt (α:=ℝ) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (X1 x)) 0)
    (ha0 : ∀ t∈Icc a b,gamma t∈U0→X0 (gamma t)= -mfderiv 𝓘(ℝ,ℝ) nativeModel gamma t (1:ℝ))
    (ha1 : ∀ t∈Icc a b,gamma t∈U1→X1 (gamma t)= -mfderiv 𝓘(ℝ,ℝ) nativeModel gamma t (1:ℝ)) :
    StrictMonoOn (g ∘ gamma) (Icc a b) ∧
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
        s-r∈Icc a b ∧ Psi r (gamma s)=gamma (s-r) ∧ g (Psi r (gamma s))=g (gamma (s-r))) ∧
      (∀ s∈Ioc a b,0<s-a ∧ Psi (s-a) (gamma s)=gamma a ∧
        (∀ r∈Icc 0 (s-a),Psi r (gamma s)∈gamma '' Icc a b) ∧
        (∀ r∈Ico 0 (s-a),g (gamma a)<g (Psi r (gamma s)))) := by
  have hArc : PositiveArc g O a b delta gamma := {
    ordered := hab
    margin := hdelta
    smooth := hgamma
    inside := hInside
    positive := hPositive }
  have hG : OriginalEndpointGerms g O a b eta gamma X0 X1 U0 U1 := {
    smooth0 := hs0
    smooth1 := hs1
    open0 := ho0
    open1 := ho1
    subset0 := hU0
    subset1 := hU1
    disjoint := hdisjoint
    positive := heta
    short := hshort
    contains0 := hK0
    contains1 := hK1
    negative0 := hn0
    negative1 := hn1
    agrees0 := ha0
    agrees1 := ha1 }
  obtain ⟨A,F,H⟩ := exact_raw_protected_connector_target D₀ O hO hInt hReg a b delta gamma hArc X0 X1 U0 U1 eta hG
  exact ⟨H.monotone,A.V,F.flow,A.N,A.E0,A.E1,A.endOpen,A.smooth,A.compact,A.support,
    A.openN,A.contains,A.subset,A.negativeNative,A.negativeFive,A.along,
    A.open0,A.contains0,A.subset0,A.germ0,A.open1,A.contains1,A.subset1,A.germ1,
    A.openEnd,A.containsEnds,A.zeroEnds,F.fixedEndOpen,F.initial,F.integral,F.integralFive,
    F.add,F.smooth,F.smoothFive,F.stationary,H.orbit,H.whole,H.first⟩

#print axioms exact_raw_field_target
#print axioms exact_raw_protected_connector_target
#print axioms expanded_variable_rate_original_field_consumer
end Poincare4D.VariableRateConsumers
