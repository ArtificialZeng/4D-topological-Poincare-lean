import NativeLocalRateCancel

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeLocalRateConsumers
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeHighPairTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b a₁ a₂ : ℝ}
  {crit : Finset (CappedCylinder (U:Set P))} {p q : CappedCylinder (U:Set P)}
  {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

open NativeLocalRateTargets NativeLocalRateFlowTargets NativeLocalRateField NativeLocalRateFlow NativeLocalRateCancel
open NativePairRestrictionCore NativeFiniteDisjointCancelTargets

/-- Exact CP1 raw scalar/field target, with centre exclusion only. -/
theorem exact_raw_scalar_target :
    nativeLocalRateNormalizationTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)
      (a₁:=a₁) (a₂:=a₂) (crit:=crit) (p:=p) (q:=q) := nativeLocalRateNormalizationTarget_holds

/-- Exact CP2 raw flow/time-change target. -/
theorem exact_raw_flow_target :
    nativeLocalRateFlowTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)
      (a₁:=a₁) (a₂:=a₂) (crit:=crit) (p:=p) (q:=q) := nativeLocalRateFlowTarget_holds

/-- Exact CP3 raw actual cancellation and literal OriginalMorseData target. -/
theorem exact_raw_cancel_original_target :
    nativeLocalRateCancelOriginalTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)
      (a₁:=a₁) (a₂:=a₂) (crit:=crit) (p:=p) (q:=q) (f₀:=f₀) (f₁:=f₁) :=
  nativeLocalRateCancelOriginalTarget_holds

/-- Expanded true scalar/field producer: actual global rate, unit law,
selected model law, and all scalar/support/field clauses of the frozen result. -/
theorem expanded_scalar_field_consumer
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hM : MorseStrip fiveModel g a b)
    (D : GradientLikeStrip fiveModel g a b crit) (F : RelativeGradientFlow D)
    (hp : p∈crit) (hq : q∈crit) (ha : a≤a₁) (hcut : a₁<a₂) (hb : a₂≤b)
    (hpImage : (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' ⊆ g ⁻¹' Ioo a₁ a₂)
    (hqImage : (D.chart q hq).χ '' Metric.ball 0 (D.chart q hq).R' ⊆ g ⁻¹' Ioo a₁ a₂)
    (hcentre : ∀ r (hr : r∈crit), r ≠ p → r ≠ q → g r∉Icc a₁ a₂) :
    ∃ (lam : CappedCylinder (U:Set P)→ℝ) (B : ℝ)
      (Dp : GradientLikeStrip fiveModel g a₁ a₂ {p,q}),
      NormalizedPairResult D hp hq lam B Dp ∧
      (∀ x,-1≤dfV fiveModel g Dp.V x ∧ dfV fiveModel g Dp.V x≤0) ∧
      (∀ x∈g ⁻¹' Icc a₁ a₂,
        (∀ r hr,x∉(Dp.chart r hr).χ '' {y | morseNorm 5 y<(Dp.chart r hr).r₀}) →
        dfV fiveModel g Dp.V x= -1) ∧
      (∀ r hr,∀ y,morseNorm 5 y<Dp.rm r hr →
        mfderiv fiveModel 𝓘(ℝ,Fin 5→ℝ) (Dp.chart r hr).χ.symm ((Dp.chart r hr).χ y)
          (Dp.V ((Dp.chart r hr).χ y))=
          ModelField.modelField (Dp.chart r hr).k (Dp.chart r hr).r₀ y) := by
  obtain ⟨lam,B,Dp,N⟩ := exact_raw_scalar_target hg hM D F hp hq ha hcut hb hpImage hqImage hcentre
  exact ⟨lam,B,Dp,N,Dp.rate,Dp.unit,Dp.model⟩

/-- Expanded original-input flow: ALL actual flow laws in both models,
unbounded oriented time change, literal old end trajectories, and exact old
basin/capture/goodpair data. No new-flow hypothesis is accepted. -/
theorem expanded_timechanged_flow_consumer
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hM : MorseStrip fiveModel g a b)
    (D : GradientLikeStrip fiveModel g a b crit) (F : RelativeGradientFlow D)
    (hp : p∈crit) (hq : q∈crit) (ha : a≤a₁) (hcut : a₁<a₂) (hb : a₂≤b)
    (hpImage : (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' ⊆ g ⁻¹' Ioo a₁ a₂)
    (hqImage : (D.chart q hq).χ '' Metric.ball 0 (D.chart q hq).R' ⊆ g ⁻¹' Ioo a₁ a₂)
    (hcentre : ∀ r (hr : r∈crit), r ≠ p → r ≠ q → g r∉Icc a₁ a₂) :
    ∃ (lam : CappedCylinder (U:Set P)→ℝ) (B : ℝ)
      (Dp : GradientLikeStrip fiveModel g a₁ a₂ {p,q}) (Fp : RelativeGradientFlow Dp),
      NormalizedFlowResult D F hp hq lam B Dp Fp ∧
      (∀ x,Fp.flow 0 x=x) ∧
      (∀ x,IsMIntegralCurve (fun t=>Fp.flow t x) Dp.V) ∧
      (∀ x,IsMIntegralCurve (fun t=>Fp.flow t x) (toNativeField Dp.V)) ∧
      (∀ x s t,Fp.flow t (Fp.flow s x)=Fp.flow (s+t) x) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod fiveModel) fiveModel ∞
        (fun z:ℝ×CappedCylinder (U:Set P)=>Fp.flow z.1 z.2) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod nativeModel) nativeModel ∞
        (fun z:ℝ×CappedCylinder (U:Set P)=>Fp.flow z.1 z.2) ∧
      (∀ x t,(Fp.flow t x∈range (bottom (U:Set P)) ↔ x∈range (bottom (U:Set P))) ∧
        (Fp.flow t x∈range (top (U:Set P)) ↔ x∈range (top (U:Set P)))) ∧
      (∀ x t,Fp.flow t x∈tsupport (toNativeField Dp.V) ↔ x∈tsupport (toNativeField Dp.V)) ∧
      (∀ x,x∉tsupport (toNativeField Dp.V)→∀ t,Fp.flow t x=x) := by
  obtain ⟨lam,B,Dp,Fp,H⟩ := exact_raw_flow_target hg hM D F hp hq ha hcut hb hpImage hqImage hcentre
  exact ⟨lam,B,Dp,Fp,H,Fp.initial,Fp.integral,
    Fp.native_integral,Fp.add,Fp.smooth,Fp.native_smooth,Fp.ends,Fp.support,Fp.stationary⟩

/-- Original MANY-critical inputs yield actual cancellation and the same
literal original record. The selected old points are actually removed,
survivor indices/germs retained, and old end neighbourhoods openly shrunk. -/
theorem expanded_original_cancellation_consumer
    (D₀ : OriginalMorseData U g f₀ f₁)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hM : MorseStrip fiveModel g a b)
    (D : GradientLikeStrip fiveModel g a b crit) (F : RelativeGradientFlow D)
    (hp : p∈crit) (hq : q∈crit) (ha : a≤a₁) (hcut : a₁<a₂) (hb : a₂≤b)
    (hpImage : (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' ⊆ g ⁻¹' Ioo a₁ a₂)
    (hqImage : (D.chart q hq).χ '' Metric.ball 0 (D.chart q hq).R' ⊆ g ⁻¹' Ioo a₁ a₂)
    (hcentre : ∀ r (hr : r∈crit), r ≠ p → r ≠ q → g r∉Icc a₁ a₂)
    {ε : ℝ} (hε : 0<ε) (good : F.nativeGoodPairAt ε p q hp hq)
    (hchart : ∀ r hr,r=p ∨ r=q→(D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (gap : g p+2*ε<g q) :
    ∃ (h : CappedCylinder (U:Set P)→ℝ) (Dnew : OriginalMorseData U h f₀ f₁),
      ModifiedWithin g a₁ a₂ h ∧ MorseStrip fiveModel h a₁ a₂ ∧
      (∀ x,h x∈Ioo a₁ a₂→¬IsCriticalPointAt fiveModel h x) ∧
      (¬IsCriticalPointAt nativeModel h p) ∧ (¬IsCriticalPointAt nativeModel h q) ∧
      (∀ x,IsCriticalPointAt nativeModel h x ↔ IsCriticalPointAt nativeModel g x ∧ g x∉Ioo a₁ a₂) ∧
      (∀ x,IsCriticalPointAt nativeModel h x→h=ᶠ[𝓝 x] g) ∧
      (∀ x,IsCriticalPointAt nativeModel h x→morseIndex nativeModel h x=morseIndex nativeModel g x) ∧
      (∀ c : ℝ,{x | h x≤c}⊆{x | g x≤max c a₂}) ∧
      (∀ c : ℝ,IsCompact {x | h x≤c}) ∧ IsProperMap h ∧
      ∃ O : Set (CappedCylinder (U:Set P)),IsOpen O ∧
        range (bottom (U:Set P)) ∪ range (top (U:Set P)) ⊆ O ∧ EqOn h g O ∧
        Dnew.neighborhood=D₀.neighborhood∩O ∧
        Dnew.bottom_neighborhood=D₀.bottom_neighborhood∩O ∧
        Dnew.top_neighborhood=D₀.top_neighborhood∩O := by
  obtain ⟨h,H,S,_⟩ := exact_raw_cancel_original_target D₀ hg hM D F hp hq ha hcut hb hpImage hqImage hcentre hε good hchart gap
  obtain ⟨O,hO,hends,heq⟩ := H.openEnds
  let Dnew := NativeHighPairPreservation.originalData_of_window D₀ H S O hO hends heq
  have hnp := NativeHighPairPreservation.no_critical_closed H p
    (Ioo_subset_Icc_self (hpImage (D.chart p hp).p_mem_image_ball))
  have hnq := NativeHighPairPreservation.no_critical_closed H q
    (Ioo_subset_Icc_self (hqImage (D.chart q hq).p_mem_image_ball))
  exact ⟨h,Dnew,H.modified,H.strip,H.noCritical,hnp,hnq,S.critical,S.germ,S.index,
    S.sublevelContainment,Dnew.sublevels,Dnew.proper,O,hO,hends,heq,rfl,rfl,rfl⟩

#print axioms exact_raw_scalar_target
#print axioms exact_raw_flow_target
#print axioms exact_raw_cancel_original_target
#print axioms expanded_scalar_field_consumer
#print axioms expanded_timechanged_flow_consumer
#print axioms expanded_original_cancellation_consumer
end Poincare4D.NativeRelativeCriticalSwap.NativeLocalRateConsumers
