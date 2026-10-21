import NativeHighPairPreservation
import NativeHighPairWindowConsumers

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeHighPairConsumers
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeFlow NativeBoundaryFlow RegularLevelSmoothTransport
open NativeNegativeDualStrip NativeNegativeDualFlow
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

open NativeHighPairTargets NativeHighPairCancel NativeHighPairPreservation

/-- Exact frozen survivor consumer, with the original geometric inputs. -/
theorem exact_raw_survivor_target :
    nativeHighPairSurvivorTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
  nativeHighPairSurvivorTarget_holds

/-- Exact frozen OriginalMorseData consumer, with the SAME f₀/f₁. -/
theorem exact_raw_original_morse_target :
    nativeHighPairOriginalMorseTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) (f₀:=f₀) (f₁:=f₁) :=
  nativeHighPairOriginalMorseTarget_holds

/-- Expanded original-input consumer. The selected points really cease to
be native critical points; survivors retain their germs/indices. The actual
old record's three open neighbourhoods are visibly shrunk by the same O. -/
theorem expanded_original_morse_consumer
    (D₀ : OriginalMorseData U g f₀ f₁)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hab : a<b)
    (hM : MorseStrip fiveModel g a b) {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hp5 : (D.chart p hp).k=5) (hq4 : (D.chart q hq).k=4)
    {ε : ℝ} (hε : 0<ε)
    (good : (reversedFlow hM D F).nativeGoodPairAt ε p q hp hq)
    (hchart : ∀ r hr,(D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (gap : -g p+2*ε< -g q) :
    ∃ (h : CappedCylinder (U:Set P)→ℝ) (Dnew : OriginalMorseData U h f₀ f₁),
      ModifiedWithin g a b h ∧ MorseStrip fiveModel h a b ∧
      (∀ x,h x∈Ioo a b→¬IsCriticalPointAt fiveModel h x) ∧
      (¬IsCriticalPointAt nativeModel h p) ∧ (¬IsCriticalPointAt nativeModel h q) ∧
      (∀ x,IsCriticalPointAt nativeModel h x ↔ IsCriticalPointAt nativeModel g x ∧ g x∉Ioo a b) ∧
      (∀ x,IsCriticalPointAt nativeModel h x→h=ᶠ[𝓝 x] g) ∧
      (∀ x,g x∉Icc a b→h=ᶠ[𝓝 x] g) ∧
      (∀ x,IsCriticalPointAt nativeModel h x→morseIndex nativeModel h x=morseIndex nativeModel g x) ∧
      (∀ c : ℝ,{x | h x≤c}⊆{x | g x≤max c b}) ∧
      (∀ c : ℝ,IsCompact {x | h x≤c}) ∧ IsProperMap h ∧
      ∃ O : Set (CappedCylinder (U:Set P)),IsOpen O ∧
        range (bottom (U:Set P)) ∪ range (top (U:Set P)) ⊆ O ∧ EqOn h g O ∧
        Dnew.neighborhood=D₀.neighborhood∩O ∧
        Dnew.bottom_neighborhood=D₀.bottom_neighborhood∩O ∧
        Dnew.top_neighborhood=D₀.top_neighborhood∩O := by
  obtain ⟨h,H,S⟩ := exact_raw_survivor_target hg hab hM D F hp hq hp5 hq4 hε good hchart gap
  obtain ⟨O,hO,hends,heq⟩ := H.openEnds
  let Dnew := originalData_of_window D₀ H S O hO hends heq
  have hnp : ¬IsCriticalPointAt nativeModel h p :=
    no_critical_closed H p (Ioo_subset_Icc_self (D.inStrip p hp (D.chart p hp).p_mem_image_ball))
  have hnq : ¬IsCriticalPointAt nativeModel h q :=
    no_critical_closed H q (Ioo_subset_Icc_self (D.inStrip q hq (D.chart q hq).p_mem_image_ball))
  exact ⟨h,Dnew,H.modified,H.strip,H.noCritical,hnp,hnq,S.critical,S.germ,S.offClosedGerm,
    S.index,S.sublevelContainment,Dnew.sublevels,Dnew.proper,O,hO,hends,heq,rfl,rfl,rfl⟩

#print axioms exact_raw_survivor_target
#print axioms exact_raw_original_morse_target
#print axioms expanded_original_morse_consumer
end Poincare4D.NativeRelativeCriticalSwap.NativeHighPairConsumers
