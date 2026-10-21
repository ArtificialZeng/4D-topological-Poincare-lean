import NativeBottomSupportGeometry
import NativeCancelDynamicsTools
import NativeCancelTopTools
import NativeCancelSupport
import NativeGradientFlowLaws
import FlowCompactLyapunov

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeBottomSupportHit
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance



/-- Exact frozen native first-hit leaf. The compact-exit argument is applied
only to the OLD gradient flow. Uniqueness transports the entire first-hit
segment to the SAME SUPPLIED new-field flow; no interior-boundary equality
of the perturbation is required. -/
theorem nativeHitCarrierOrBottom_holds [T2Space P] :
    NativeReachBottomLeaves.nativeHitCarrierOrBottom (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq ε hε hchart hlt C K _G Φ k hcurve x hx
  have hpK := p_mem_interior_carrier D F hg hp hq hε hchart hlt C K
  have hqK := q_mem_interior_carrier D F hg hp hq hε hchart hlt C K
  by_cases hxK : x∈interior k.carrier
  · exact ⟨0,le_rfl,Or.inl (by simpa only [Φ.map_zero_apply] using interior_subset hxK),
      fun s hs => absurd hs.2 (not_lt.mpr hs.1)⟩
  let C₀ : Set (CappedCylinder (U:Set P)) := g ⁻¹' Icc a b ∩ (interior k.carrier)ᶜ
  have hC₀ : IsCompact C₀ :=
    (NativeCompactGradientSlab.isCompact_heightSlab D hg le_rfl le_rfl).inter_right isOpen_interior.isClosed_compl
  have hneg : ∀ y∈C₀, dfV fiveModel g D.V y<0 := by
    intro y hy
    apply D.neg y hy.1
    intro hycrit
    rcases Finset.mem_insert.mp hycrit with he|he
    · subst y; exact hy.2 hpK
    · have heq := Finset.mem_singleton.mp he
      subst y; exact hy.2 hqK
  let Ψ := oldFlow D F
  obtain ⟨t,ht,hexit⟩ := FlowCompactLyapunov.exists_exit_of_lyapunov_pair Ψ hC₀ (L₂:=fun _=>0)
    hg.continuous.continuousOn continuous_const.continuousOn (Z:=∅)
    (fun y hy=>⟨dfV fiveModel g D.V y,(hneg y hy).le,F.hasDerivAt_f_flow hg y 0 |>.congr_deriv
      (by rw [F.initial]),fun he=>False.elim ((ne_of_lt (hneg y hy)) he)⟩)
    (by simp) x ⟨hx,hxK⟩
  let H : Set (CappedCylinder (U:Set P)) := k.carrier ∪ g ⁻¹' Iic a
  have hH : IsClosed H := k.isClosed_carrier.union (isClosed_Iic.preimage hg.continuous)
  have hhit : ∃ s∈Icc 0 t, F.flow s x∈H := by
    by_cases hK : F.flow t x∈k.carrier
    · exact ⟨t,⟨ht,le_rfl⟩,Or.inl hK⟩
    · refine ⟨t,⟨ht,le_rfl⟩,Or.inr ?_⟩
      by_contra hn
      apply hexit
      refine ⟨⟨(not_le.mp hn).le,?_⟩,fun hi=>hK (interior_subset hi)⟩
      exact (show g (F.flow t x)≤g x from by simpa only [F.initial] using F.f_flow_antitone hg x ht).trans hx.2
  obtain ⟨t₀,ht₀,htH,hmin⟩ := NativeCancelTopTools.first_hit hH (F.integral x).continuous hhit
  have havoid : ∀ s∈Ico 0 t₀,F.flow s x∉k.carrier :=
    fun s hs hc=>hmin s hs (Or.inl hc)
  have heq : ∀ s∈Icc 0 t₀,Φ s x=F.flow s x :=
    NativeCancelDynamicsTools.integralCurve_eq_on_Icc_of_agree
      (D.smooth.of_le (by simp : (1:ℕ∞ω)≤∞)) k.isClosed_carrier.isOpen_compl
      (fun y hy=> (k.field_eq_old_of_notMem hy).symm) (F.integral x) (hcurve x)
      (by simp only [Φ.map_zero_apply,F.initial]) havoid
  refine ⟨t₀,ht₀.1,?_,?_⟩
  · rw [heq t₀ (right_mem_Icc.mpr ht₀.1)]
    exact htH
  · intro s hs
    rw [heq s (Ico_subset_Icc_self hs)]
    exact ⟨havoid s hs,not_le.mp (fun h=>hmin s hs (Or.inr h))⟩

end Poincare4D.NativeRelativeCriticalSwap.NativeBottomSupportHit
