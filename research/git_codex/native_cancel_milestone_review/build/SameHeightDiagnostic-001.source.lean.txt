import PrescribedSlabFinal
import NativeHighPairPreservation

noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeCancelMilestoneReview
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeRelativeCriticalSwap NativeFiniteDisjointCancelTargets PrescribedEndSlabTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

/-- Diagnostic for the review's common-witness question. The height from the
actual prescribed-product Final receives the literal old Morse record, rather
than choosing a second independently cancelled height. -/
theorem same_height_original_data_and_prescribed_product
    (D₀ : OriginalMorseData U g f₀ f₁) (a b : ℝ) (data : RawCancelPair (U:=U) g a b) :
    ∃ h, RelativeCancelledHeight (g:=g) (f₀:=f₀) (f₁:=f₁) a b h ∧
      Nonempty (OriginalMorseData U h f₀ f₁) ∧ PrescribedOriginalSlabProduct data h := by
  obtain ⟨h,hd,HP⟩ := PrescribedSlabFinal.nativePrescribedEndSlabProductTarget_holds D₀ a b data
  obtain ⟨O,hO,hends,heq⟩ := hd.2.2.2.2.2.2.2.2
  have HW : NativeHighPairTargets.WindowResult g h a b := ⟨hd.1,hd.2.1,hd.2.2.1,O,hO,hends,heq⟩
  have germ : ∀ x, IsCriticalPointAt nativeModel h x → h=ᶠ[𝓝 x] g := by
    intro x hc
    apply NativeHighPairPreservation.off_closed_germ D₀.smooth.continuous HW x
    exact fun hx => NativeHighPairPreservation.no_critical_closed HW x hx hc
  have oldCrit : ∀ x, IsCriticalPointAt nativeModel h x → IsCriticalPointAt nativeModel g x :=
    fun x hc => (MonotoneShift.isCriticalPointAt_congr_nhds (I:=nativeModel) (germ x hc)).mp hc
  let Dnew : OriginalMorseData U h f₀ f₁ := {
    smooth := hd.2.2.2.1
    proper := NativeHighPairPreservation.proper_of_compact_sublevels hd.2.2.2.1.continuous hd.2.2.2.2.1
    sublevels := hd.2.2.2.2.1
    morse := fun x hc => (MonotoneShift.isNondegenerateCriticalPointAt_congr_nhds
      (I:=nativeModel) (germ x hc)).mpr (D₀.morse x (oldCrit x hc))
    finite := fun K hK => (D₀.finite K hK).subset fun x hx => ⟨hx.1,oldCrit x hx.2⟩
    bottom_smooth := D₀.bottom_smooth
    bottom_proper := D₀.bottom_proper
    bottom_morse := D₀.bottom_morse
    top_smooth := D₀.top_smooth
    top_proper := D₀.top_proper
    top_morse := D₀.top_morse
    neighborhood := D₀.neighborhood∩O
    neighborhood_open := D₀.neighborhood_open.inter hO
    boundary_in := fun x hx => ⟨D₀.boundary_in hx,hends
      ((CappedBoundary.boundary_eq_ends (E:=Euclidean4) U) ▸ hx)⟩
    noncritical := by
      intro x hx hc
      have hev : h=ᶠ[𝓝 x] g := eventuallyEq_of_mem (hO.mem_nhds hx.2) fun _ hy => heq hy
      exact D₀.noncritical x hx.1 ((MonotoneShift.isCriticalPointAt_congr_nhds
        (I:=nativeModel) hev).mp hc)
    bottom_neighborhood := D₀.bottom_neighborhood∩O
    top_neighborhood := D₀.top_neighborhood∩O
    bottom_open := D₀.bottom_open.inter hO
    top_open := D₀.top_open.inter hO
    bottom_in := fun _ hx => ⟨D₀.bottom_in hx,hends (Or.inl hx)⟩
    top_in := fun _ hx => ⟨D₀.top_in hx,hends (Or.inr hx)⟩
    bottom_form := fun _ hx => (heq hx.2).trans (D₀.bottom_form hx.1)
    top_form := fun _ hx => (heq hx.2).trans (D₀.top_form hx.1) }
  exact ⟨h,hd,⟨Dnew⟩,HP⟩

end Poincare4D.NativeCancelMilestoneReview
