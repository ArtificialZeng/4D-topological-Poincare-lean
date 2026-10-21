import NativePBallMiddleTarget
import NativePAnnulusMiddleEntryFinal

/-! LEAD-001: native port of reference CancelFlow.lean:2127–2160.
The first-entry producer chooses one radius from the actual inner-angular
WithControls producer. Its same witness is used for the union decomposition,
first entry, and annulus-to-middle stage. The supplied Flow's addition law
joins the two complete closed-ball stay segments on the original capped W. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.PBallMiddle
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
open NativePBallMiddleTargets NativePFirstAxialEntryTargets NativePInnerAngularExitTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Every point of the original literal closed p-ball reaches the actual
middle at lo₂, staying in that ball for the entire closed time interval.
No radius, exit, entry, or stay certificate is an additional hypothesis. -/
theorem nativePClosedBallReachMiddleTarget_holds :
    nativePClosedBallReachMiddleTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hΦ
  obtain ⟨ρs,hAs,hsB,hcut,_hweight,hentry⟩ :=
    PFirstAxialEntry.nativePFirstAxialEntryTarget_holds
      D F hg hp hq hε hchart hlt C K G Φ hΦ
  have hmiddle := PAnnulusMiddleEntry.nativePAxialAnnulusReachMiddleTarget_holds
    D F hg hp hq hε hchart hlt C K G ρs hAs hsB hcut Φ hΦ
  intro x hx
  have hxUnion : x∈pInnerAngularRegion C K ρs∪pAxialAnnulus C K ρs :=
    (PFirstAxialEntry.closedBall_eq_union C K hsB.le) ▸ hx
  rcases hxUnion with hxInner | hxAnnulus
  · obtain ⟨t₁,ht₁,hAnnulus,hball⟩ := hentry x hxInner
    obtain ⟨t₂,ht₂,hT,hheight,hstay⟩ := hmiddle (Φ t₁ x) hAnnulus
    have hsum : Φ (t₁+t₂) x=Φ t₂ (Φ t₁ x) := by
      rw [add_comm t₁ t₂,Φ.map_add]
    refine ⟨t₁+t₂,add_nonneg ht₁ ht₂,?_,?_,fun s hs=>?_⟩
    · rw [hsum]
      exact hT
    · rw [hsum]
      exact hheight
    · rcases le_or_gt s t₁ with hbefore | hafter
      · exact hball s ⟨hs.1,hbefore⟩
      · have hsegment := hstay (s-t₁) ⟨by linarith,by linarith [hs.2]⟩
        have hshift : Φ (s-t₁) (Φ t₁ x)=Φ s x := by
          rw [← Φ.map_add,sub_add_cancel]
        rw [hshift] at hsegment
        exact PFirstAxialEntry.annulus_subset_closedBall C K ρs hsegment
  · obtain ⟨t,ht,hT,hheight,hstay⟩ := hmiddle x hxAnnulus
    exact ⟨t,ht,hT,hheight,fun s hs=>
      PFirstAxialEntry.annulus_subset_closedBall C K ρs (hstay s hs)⟩

#print axioms nativePClosedBallReachMiddleTarget_holds
end Poincare4D.NativeRelativeCriticalSwap.PBallMiddle
