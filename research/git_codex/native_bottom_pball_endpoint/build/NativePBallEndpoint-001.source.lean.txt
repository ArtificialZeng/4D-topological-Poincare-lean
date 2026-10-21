import NativePBallEndpointTarget
import NativePBallMiddle

/-! Retain the same-radius axial endpoint erased by LEAD-001's public result.
This is its original two-stage assembly, using existing geometric producers;
no trajectory geometry is reproved or assumed as a new raw hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.PBallEndpoint
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
open NativePFirstAxialEntryTargets NativePInnerAngularExitTargets NativeReachBottomLeaves
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

theorem nativePClosedBallAxialMiddle_with_stay :
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ}
    (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε)
    (_G : NativeGood C K hg hε hchart hlt)
    (Φ : Flow ℝ (CappedCylinder (U:Set P))),
    let k := GoodCancelConsts.parameters C K hg hε hchart hlt
    (∀ z, IsMIntegralCurve (fun t=>Φ t z) k.field) →
    ∃ ρs : ℝ, radiusControls C K hg hε hchart hlt ρs ∧
      ∀ x∈NativePFirstAxialEntryTargets.pClosedBall C, ∃ t : ℝ, 0≤ t ∧ Φ t x∈NativePFirstAxialEntryTargets.pAxialAnnulus C K ρs ∧
        Φ t x∈middle C K hg hε hchart hlt ∧ g (Φ t x)=k.middle.lo₂ ∧
        ∀ s∈Icc 0 t, Φ s x∈NativePFirstAxialEntryTargets.pClosedBall C := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hΦ
  obtain ⟨ρs,hAs,hsB,hcut,hweight,hentry⟩ :=
    PFirstAxialEntry.nativePFirstAxialEntryTarget_holds
      D F hg hp hq hε hchart hlt C K G Φ hΦ
  have hmiddle := PAnnulusMiddleEntry.nativePAxialAnnulusReachMiddleTarget_holds
    D F hg hp hq hε hchart hlt C K G ρs hAs hsB hcut Φ hΦ
  refine ⟨ρs, ⟨hAs, hsB, hcut, hweight⟩, ?_⟩
  intro x hx
  have hxUnion : x∈pInnerAngularRegion C K ρs∪pAxialAnnulus C K ρs :=
    (PFirstAxialEntry.closedBall_eq_union C K hsB.le) ▸ hx
  rcases hxUnion with hxInner | hxAnnulus
  · obtain ⟨t₁,ht₁,hAnnulus,hball⟩ := hentry x hxInner
    obtain ⟨t₂,ht₂,hT,hheight,hstay⟩ := hmiddle (Φ t₁ x) hAnnulus
    have hsum : Φ (t₁+t₂) x=Φ t₂ (Φ t₁ x) := by
      rw [add_comm t₁ t₂,Φ.map_add]
    refine ⟨t₁+t₂,add_nonneg ht₁ ht₂,?_,?_,?_,fun s hs=>?_⟩
    · rw [hsum]
      exact hstay t₂ ⟨ht₂,le_rfl⟩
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
    exact ⟨t,ht,hstay t ⟨ht,le_rfl⟩,hT,hheight,fun s hs=>
      PFirstAxialEntry.annulus_subset_closedBall C K ρs (hstay s hs)⟩

/-- The exact frozen existing raw leaf, with no additional trajectory input. -/
theorem nativePClosedBallAxialMiddle_holds :
    NativeReachBottomLeaves.nativePClosedBallAxialMiddle
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hΦ
  obtain ⟨ρs,hcontrols,h⟩ := nativePClosedBallAxialMiddle_with_stay
    D F hg hp hq hε hchart hlt C K G Φ hΦ
  refine ⟨ρs,hcontrols,?_⟩
  intro x hx
  obtain ⟨t,ht,hPA,hM,hheight,_hstay⟩ := h x hx
  exact ⟨t,ht,hPA,hM,hheight⟩

/-- The first frozen target is discharged by definitional equality. -/
theorem nativePBallAxialMiddleEndpointTarget_holds :
    nativePBallAxialMiddleEndpointTarget
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
  nativePClosedBallAxialMiddle_holds

#print axioms nativePClosedBallAxialMiddle_with_stay
#print axioms nativePClosedBallAxialMiddle_holds
end Poincare4D.NativeRelativeCriticalSwap.PBallEndpoint
