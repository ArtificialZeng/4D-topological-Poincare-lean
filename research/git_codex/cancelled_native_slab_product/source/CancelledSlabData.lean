import CancelledEndRegularity
import NativeOpenEndPair

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.CancelledSlabData
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeFiniteDisjointCancelTargets CancelledNativeSlabTargets CancelledEndRegularity
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

theorem compact_sublevels_modified (D₀ : OriginalMorseData U g f₀ f₁)
    {a b : ℝ} {h : CappedCylinder (U:Set P)→ℝ} (hm : ModifiedWithin g a b h)
    (hh : Continuous h) (c : ℝ) : IsCompact {x : CappedCylinder (U:Set P) | h x≤c} := by
  apply (D₀.sublevels (max c b)).of_isClosed_subset (isClosed_Iic.preimage hh)
  intro x hx
  change h x≤c at hx
  change g x≤max c b
  by_cases hi : g x∈Ioo a b
  · exact hi.2.le.trans (le_max_right c b)
  · rw [hm.eqOn hi] at hx
    exact hx.trans (le_max_left c b)

theorem smooth_native_of_five {h : CappedCylinder (U:Set P)→ℝ}
    (hh : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ h) : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ h := by
  have heq : h ∘ modelChange U=h := rfl
  simpa only [heq] using hh.comp (modelChange U).contMDiff

theorem closed_native_noncritical {a b : ℝ} {h : CappedCylinder (U:Set P)→ℝ}
    (hs : MorseStrip fiveModel h a b)
    (hno : ∀ x, h x∈Ioo a b → ¬IsCriticalPointAt fiveModel h x) :
    ∀ x, h x∈Icc a b → ¬IsCriticalPointAt nativeModel h x := by
  intro x hx hc
  have hc5 := (isCriticalPointAt_transContinuousLinearEquiv_iff
    nativeModel fiveCoordinates h x).mpr hc
  rcases hx.1.eq_or_lt with hl | hl
  · exact hs.regular x (Or.inl hl.symm) hc5
  rcases hx.2.eq_or_lt with hr | hr
  · exact hs.regular x (Or.inr hr) hc5
  exact hno x ⟨hl,hr⟩ hc5

/-- Actual relative cancellation supplies the height. The existing whole-slab
product supplier is applied after all its real hypotheses are derived. -/
theorem nativeCancelledSlabDataTarget_holds :
    nativeCancelledSlabDataTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) := by
  intro D₀ a b data
  obtain ⟨h,hm,hs,hno,O,_,hends,heq⟩ := NativeOpenEndPair.nativeOpenEndPairTarget_holds
    a b data (original_smooth_five D₀)
  have hsm := smooth_native_of_five hs.smooth
  have hsub := compact_sublevels_modified D₀ hm hsm.continuous
  have hbottom : ∀ x : P, h (bottom (U:Set P) x)=f₀ x := by
    intro x
    exact (heq (hends (Or.inl ⟨x,rfl⟩))).trans (original_bottom D₀ x)
  have htop : ∀ x : U, h (top (U:Set P) x)=f₁ x := by
    intro x
    exact (heq (hends (Or.inr ⟨x,rfl⟩))).trans (original_top D₀ x)
  have hreg := closed_native_noncritical hs hno
  obtain ⟨hB,hT⟩ := nativeOriginalEndBandRegularTarget_holds D₀ a b data
  have HP := ActualNativeRegularSlabProducts.has_actual_native_regular_slab_product
    U h f₀ f₁ hsm hsub hbottom htop a b hs.lt hreg hB hT
  exact ⟨h,hm,hsm,hsub,hbottom,htop,hreg,HP⟩

end Poincare4D.NativeRelativeCriticalSwap.CancelledSlabData
