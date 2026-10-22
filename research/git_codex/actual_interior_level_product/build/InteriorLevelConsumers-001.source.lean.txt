import InteriorLevelMain

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.InteriorLevelConsumers
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap InteriorCorridorTargets InteriorCorridorUniform InteriorLevelTargets InteriorLevelRoom InteriorLevelMain InteriorCorridorFlow
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

theorem exact_raw_product_target :
    actualInteriorLevelProductTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) :=
  actualInteriorLevelProductTarget_holds

/-- Expanded ORIGINAL-input consumer with literal vector, flow, spaces,
height-clock inverse, full inverse laws and actual open-end stationarity. -/
theorem expanded_original_level_product_consumer
    (D₀ : OriginalMorseData U g f₀ f₁)
    (K : Set (CappedCylinder (U:Set P))) (hK : IsCompact K)
    (O : Set (CappedCylinder (U:Set P))) (hO : IsOpen O) (hKO : K⊆O)
    (hInt : ∀ x∈O,nativeModel.IsInteriorPoint x)
    (hReg : ∀ x∈O,¬IsCriticalPointAt nativeModel g x)
    (a : ℝ) (hLevel : ∀ x∈K,g x=a) :
    ∃ (X : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x)
      (Φ : ℝ→CappedCylinder (U:Set P)→CappedCylinder (U:Set P))
      (N E : Set (CappedCylinder (U:Set P))) (T tau : ℝ)
      (V Y : Set (CappedCylinder (U:Set P)))
      (H : (Ioo (-tau) tau × {x : CappedCylinder (U:Set P) // x∈V ∧ g x=a}) ≃ₜ Y),
      ContMDiff nativeModel nativeModel.tangent ∞
        (fun x=>(⟨x,X x⟩ : TangentBundle nativeModel _)) ∧
      IsCompact (tsupport X) ∧ tsupport X⊆O ∧ IsOpen N ∧ K⊆N ∧ N⊆O ∧
      (∀ x∈N,(mfderiv nativeModel 𝓘(ℝ,ℝ) g x (X x) : ℝ)=1) ∧
      (∀ x∈N,dfV fiveModel g (toFiveField X) x=1) ∧
      IsOpen E ∧ range (bottom (U:Set P))∪range (top (U:Set P))⊆E ∧
      (∀ x∈E,X x=0) ∧ (∀ x∈E,∀ t : ℝ,Φ t x=x) ∧
      (∀ x,Φ 0 x=x) ∧ (∀ x,IsMIntegralCurve (fun t=>Φ t x) X) ∧
      (∀ x,IsMIntegralCurve (fun t=>Φ t x) (toFiveField X)) ∧
      (∀ x s t,Φ t (Φ s x)=Φ (s+t) x) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod nativeModel) nativeModel ∞
        (fun z : ℝ×CappedCylinder (U:Set P)=>Φ z.1 z.2) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod fiveModel) fiveModel ∞
        (fun z : ℝ×CappedCylinder (U:Set P)=>Φ z.1 z.2) ∧
      (∀ x,x∉tsupport X→∀ t,Φ t x=x) ∧
      (∀ x∈range (bottom (U:Set P))∪range (top (U:Set P)),∀ t,Φ t x=x) ∧
      0<T ∧ tau=T/2 ∧ 0<tau ∧
      V={x | ∀ s∈Icc (-T) T,Φ s x∈N} ∧ IsOpen V ∧ K⊆V ∧ V⊆O ∧
      Y={y | |g y-a|<tau ∧ Φ (-(g y-a)) y∈V} ∧ IsOpen Y ∧ K⊆Y ∧ Y⊆O ∧
      (∀ p,(H p : CappedCylinder (U:Set P))=Φ p.1 p.2) ∧
      (∀ y,((H.symm y).1 : ℝ)=g y-a) ∧
      (∀ y,((H.symm y).2 : CappedCylinder (U:Set P))=Φ (-(g y-a)) y) ∧
      (∀ p,g (H p)=a+(p.1 : ℝ)) ∧
      (∀ (x : {x : CappedCylinder (U:Set P) // x∈V ∧ g x=a})
        (h0 : (0:ℝ)∈Ioo (-tau) tau),(H (⟨0,h0⟩,x) : CappedCylinder (U:Set P))=x) ∧
      (∀ p,H.symm (H p)=p) ∧ (∀ y,H (H.symm y)=y) ∧
      Continuous H ∧ Continuous H.symm := by
  obtain ⟨A,F,⟨B⟩⟩ := exact_raw_product_target D₀ K hK O hO hKO hInt hReg a hLevel
  exact ⟨A.V,F.flow,A.N,A.endOpen,B.T,B.tau,B.V,B.Y,B.H,
    A.smooth,A.compact,A.support,A.openN,A.contains,A.subset,A.unitNative,A.unitFive,
    A.openEnd,A.containsEnds,A.zeroEnds,(fun x hx t=>fixed_on_endOpen A F x hx t),
    F.initial,F.integral,F.integralFive,F.add,F.smooth,F.smoothFive,F.stationary,F.fixedEnds,
    B.uniform.positive,B.tau_eq,B.positive,B.room,B.openV,B.containsV,B.subsetV,
    B.image,B.openY,B.containsY,B.subsetY,B.forward,B.inverse_time,B.inverse_base,B.height,B.zero,
    B.H.symm_apply_apply,B.H.apply_symm_apply,B.H.continuous,B.H.symm.continuous⟩

#print axioms exact_raw_product_target
#print axioms expanded_original_level_product_consumer
end Poincare4D.InteriorLevelConsumers
