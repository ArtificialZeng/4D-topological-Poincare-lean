import InteriorCorridorUniform

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.InteriorCorridorConsumers
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap InteriorCorridorTargets InteriorCorridorField
open InteriorCorridorFlow InteriorCorridorUniform
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

theorem exact_raw_field_target :
    interiorCorridorUnitFieldTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) :=
  interiorCorridorUnitFieldTarget_holds

theorem exact_raw_complete_uniform_flow_target :
    interiorCorridorUnitFlowTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) :=
  interiorCorridorUnitFlowTarget_holds

/-- Expanded ORIGINAL-input consumer: actual vector/point functions and all
complete native/five smooth-action laws, ONE uniform whole-trajectory tube,
the exact original height, and whole open-end stationarity are explicit. -/
theorem expanded_original_corridor_consumer
    (D₀ : OriginalMorseData U g f₀ f₁)
    (K : Set (CappedCylinder (U:Set P))) (hK : IsCompact K)
    (O : Set (CappedCylinder (U:Set P))) (hO : IsOpen O) (hKO : K⊆O)
    (hInt : ∀ x∈O,nativeModel.IsInteriorPoint x)
    (hReg : ∀ x∈O,¬IsCriticalPointAt nativeModel g x) :
    ∃ (V : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x)
      (Φ : ℝ→CappedCylinder (U:Set P)→CappedCylinder (U:Set P))
      (N E : Set (CappedCylinder (U:Set P))) (T : ℝ),
      ContMDiff nativeModel nativeModel.tangent ∞
        (fun x=>(⟨x,V x⟩ : TangentBundle nativeModel _)) ∧
      IsCompact (tsupport V) ∧ tsupport V⊆O ∧ IsOpen N ∧ K⊆N ∧ N⊆O ∧
      (∀ x∈N,(mfderiv nativeModel 𝓘(ℝ,ℝ) g x (V x) : ℝ)=1) ∧
      (∀ x∈N,dfV fiveModel g (toFiveField V) x=1) ∧
      IsOpen E ∧ range (bottom (U:Set P))∪range (top (U:Set P))⊆E ∧
      (∀ x∈E,V x=0) ∧ (∀ x∈E,∀ t : ℝ,Φ t x=x) ∧
      (∀ x,Φ 0 x=x) ∧
      (∀ x,IsMIntegralCurve (fun t=>Φ t x) V) ∧
      (∀ x,IsMIntegralCurve (fun t=>Φ t x) (toFiveField V)) ∧
      (∀ x s t,Φ t (Φ s x)=Φ (s+t) x) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod nativeModel) nativeModel ∞
        (fun z : ℝ×CappedCylinder (U:Set P)=>Φ z.1 z.2) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod fiveModel) fiveModel ∞
        (fun z : ℝ×CappedCylinder (U:Set P)=>Φ z.1 z.2) ∧
      Continuous (fun z : ℝ×CappedCylinder (U:Set P)=>Φ z.1 z.2) ∧
      (∀ x,x∉tsupport V→∀ t,Φ t x=x) ∧
      (∀ x∈range (bottom (U:Set P))∪range (top (U:Set P)),∀ t,Φ t x=x) ∧
      0<T ∧
      (∀ x∈K,∀ s : ℝ,|s|≤T→Φ s x∈N) ∧
      (∀ x∈K,∀ t : ℝ,|t|≤T→∀ s∈uIcc 0 t,Φ s x∈N) ∧
      (∀ x∈K,∀ t : ℝ,|t|≤T→g (Φ t x)=g x+t) := by
  obtain ⟨A,F,T,H⟩ := exact_raw_complete_uniform_flow_target D₀ K hK O hO hKO hInt hReg
  exact ⟨A.V,F.flow,A.N,A.endOpen,T,A.smooth,A.compact,A.support,A.openN,A.contains,A.subset,
    A.unitNative,A.unitFive,A.openEnd,A.containsEnds,A.zeroEnds,
    fun x hx t=>fixed_on_endOpen A F x hx t,
    F.initial,F.integral,F.integralFive,F.add,F.smooth,F.smoothFive,F.smooth.continuous,
    F.stationary,F.fixedEnds,H.positive,H.stay,H.whole,H.height⟩

#print axioms exact_raw_field_target
#print axioms exact_raw_complete_uniform_flow_target
#print axioms expanded_original_corridor_consumer
end Poincare4D.InteriorCorridorConsumers
