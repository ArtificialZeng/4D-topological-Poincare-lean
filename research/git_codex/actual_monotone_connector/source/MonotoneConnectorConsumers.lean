import MonotoneConnectorMain

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.MonotoneConnectorConsumers
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap InteriorCorridorTargets MonotoneConnectorTargets MonotoneConnectorArc MonotoneConnectorLocal InteriorCorridorField MonotoneConnectorField MonotoneConnectorNormalize InteriorCorridorFlow NativeFlow MonotoneConnectorMain
open ActualGlobalSpatialFamilyField NativeRelativeCriticalSwap.NativeLocalRateCutoff
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

theorem exact_raw_local_target :
    actualLocalVelocityExtensionTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) :=
  actualLocalVelocityExtensionTarget_holds

theorem exact_raw_connector_target :
    actualMonotoneConnectorTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) :=
  actualMonotoneConnectorTarget_holds

/-- Literal original-input consumer, including the open smooth-curve
neighbourhood and all extended-interval hypotheses, with actual outputs. -/
theorem expanded_original_monotone_connector_consumer
    (D₀ : OriginalMorseData U g f₀ f₁)
    (O : Set (CappedCylinder (U:Set P))) (hO : IsOpen O)
    (hInt : ∀ x∈O,nativeModel.IsInteriorPoint x)
    (hReg : ∀ x∈O,¬IsCriticalPointAt nativeModel g x)
    (a b delta : ℝ) (hab : a<b) (hdelta : 0<delta)
    (gamma : ℝ→CappedCylinder (U:Set P)) (J : Set ℝ)
    (hJ : IsOpen J) (hIJ : Icc (a-delta) (b+delta)⊆J)
    (hgamma : ContMDiffOn 𝓘(ℝ,ℝ) nativeModel ∞ gamma J)
    (hInside : ∀ t∈Icc (a-delta) (b+delta),gamma t∈O)
    (hHeight : ∀ t∈Icc (a-delta) (b+delta),g (gamma t)=t) :
    ∃ (X : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x)
      (Phi : ℝ→CappedCylinder (U:Set P)→CappedCylinder (U:Set P))
      (N E : Set (CappedCylinder (U:Set P))),
      ContMDiff nativeModel nativeModel.tangent ∞
        (fun x=>(⟨x,X x⟩ : TangentBundle nativeModel _)) ∧
      IsCompact (tsupport X) ∧ tsupport X⊆O ∧ IsOpen N ∧ gamma '' Icc a b⊆N ∧ N⊆O ∧
      (∀ x∈N,(mfderiv nativeModel 𝓘(ℝ,ℝ) g x (X x) : ℝ)=1) ∧
      (∀ x∈N,dfV fiveModel g (toFiveField X) x=1) ∧
      (∀ t∈Icc a b,X (gamma t)=mfderiv 𝓘(ℝ,ℝ) nativeModel gamma t (1:ℝ)) ∧
      IsOpen E ∧ range (bottom (U:Set P))∪range (top (U:Set P))⊆E ∧
      (∀ x∈E,X x=0) ∧ (∀ x∈E,∀ t : ℝ,Phi t x=x) ∧
      (∀ x,Phi 0 x=x) ∧ (∀ x,IsMIntegralCurve (fun t=>Phi t x) X) ∧
      (∀ x,IsMIntegralCurve (fun t=>Phi t x) (toFiveField X)) ∧
      (∀ x s t,Phi t (Phi s x)=Phi (s+t) x) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod nativeModel) nativeModel ∞
        (fun z : ℝ×CappedCylinder (U:Set P)=>Phi z.1 z.2) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod fiveModel) fiveModel ∞
        (fun z : ℝ×CappedCylinder (U:Set P)=>Phi z.1 z.2) ∧
      (∀ x,x∉tsupport X→∀ t,Phi t x=x) ∧
      (∀ x∈range (bottom (U:Set P))∪range (top (U:Set P)),∀ t,Phi t x=x) ∧
      (∀ s∈Icc a b,∀ t∈Icc a b,Phi (t-s) (gamma s)=gamma t) ∧
      (∀ s∈Icc a b,∀ t∈Icc a b,∀ r∈uIcc 0 (t-s),
        s+r∈Icc a b ∧ Phi r (gamma s)=gamma (s+r)) := by
  have hArc : MonotoneArc g O a b delta gamma := {
    ordered := hab
    margin := hdelta
    smoothNear := ⟨J,hJ,hIJ,hgamma⟩
    inside := hInside
    height := hHeight }
  obtain ⟨A,F,hm,horbit,hwhole,hends⟩ :=
    exact_raw_connector_target D₀ O hO hInt hReg a b delta gamma hArc
  exact ⟨A.V,F.flow,A.N,A.endOpen,A.smooth,A.compact,A.support,A.openN,A.contains,A.subset,
    A.unitNative,A.unitFive,hm,A.openEnd,A.containsEnds,A.zeroEnds,hends,F.initial,F.integral,
    F.integralFive,F.add,F.smooth,F.smoothFive,F.stationary,F.fixedEnds,horbit,hwhole⟩

/-- Genuine finite descent and first hitting of the OLD lower level along
the PROVIDED monotone arc. No arbitrary protected-collar gluing is claimed. -/
theorem provided_arc_descent_first_hit
    (D₀ : OriginalMorseData U g f₀ f₁)
    (O : Set (CappedCylinder (U:Set P))) (hO : IsOpen O)
    (hInt : ∀ x∈O,nativeModel.IsInteriorPoint x)
    (hReg : ∀ x∈O,¬IsCriticalPointAt nativeModel g x)
    (a b delta : ℝ) (gamma : ℝ→CappedCylinder (U:Set P))
    (hArc : MonotoneArc g O a b delta gamma) :
    ∃ (A : InteriorField g (gamma '' Icc a b) O) (F : CompleteCorridorFlow A),
      (∀ t∈Icc a b,A.V (gamma t)=mfderiv 𝓘(ℝ,ℝ) nativeModel gamma t (1:ℝ)) ∧
      0<b-a ∧ F.flow (-(b-a)) (gamma b)=gamma a ∧
      (∀ r∈Icc 0 (b-a),F.flow (-r) (gamma b)=gamma (b-r) ∧
        F.flow (-r) (gamma b)∈gamma '' Icc a b ∧ g (F.flow (-r) (gamma b))=b-r) ∧
      (∀ r∈Ico 0 (b-a),a<g (F.flow (-r) (gamma b))) := by
  obtain ⟨A,F,hm,horbit,hwhole,hends⟩ :=
    exact_raw_connector_target D₀ O hO hInt hReg a b delta gamma hArc
  have ha : a∈Icc a b := ⟨le_rfl,hArc.ordered.le⟩
  have hb : b∈Icc a b := ⟨hArc.ordered.le,le_rfl⟩
  have hfollow : ∀ r∈Icc 0 (b-a),F.flow (-r) (gamma b)=gamma (b-r) := by
    intro r hr
    have hbr : b-r∈Icc a b := ⟨by linarith [hr.2],by linarith [hr.1]⟩
    have hh := horbit b hb (b-r) hbr
    convert hh using 1 <;> congr 1 <;> ring
  have hheight : ∀ r∈Icc 0 (b-a),g (F.flow (-r) (gamma b))=b-r := by
    intro r hr
    rw [hfollow r hr]
    exact hArc.height _ (central_subset_enlarged hArc ⟨by linarith [hr.2],by linarith [hr.1]⟩)
  refine ⟨A,F,hm,sub_pos.mpr hArc.ordered,?_,?_,?_⟩
  · have hh := horbit b hb a ha
    convert hh using 1 <;> congr 1 <;> ring
  · intro r hr
    refine ⟨hfollow r hr,?_,hheight r hr⟩
    rw [hfollow r hr]
    exact ⟨b-r,⟨by linarith [hr.2],by linarith [hr.1]⟩,rfl⟩
  · intro r hr
    rw [hheight r ⟨hr.1,hr.2.le⟩]
    linarith [hr.2]

#print axioms exact_raw_local_target
#print axioms exact_raw_connector_target
#print axioms expanded_original_monotone_connector_consumer
#print axioms provided_arc_descent_first_hit
end Poincare4D.MonotoneConnectorConsumers
