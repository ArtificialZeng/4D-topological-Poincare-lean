import MixedCancelTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.MixedCancelLocal
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeFiniteDisjointCancelTargets NativeHighPairTargets MixedCancelTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- The real low raw gradient gives endpoint regularity through CLI4's
proved generic argument; original ambient Morse data supply nondegeneracy. -/
theorem original_low_strip (D₀ : OriginalMorseData U g f₀ f₁)
    {a b : ℝ} (hab : a<b) (data : RawCancelPair (U:=U) g a b) :
    MorseStrip fiveModel g a b := by
  refine ⟨CancelOriginalMorse.smooth_five D₀.smooth,hab,
    (D₀.sublevels b).of_isClosed_subset (isClosed_Icc.preimage D₀.smooth.continuous)
      (fun _ hx=>hx.2),?_,?_⟩
  · exact CancelOriginalMorse.original_endpoint_regular (fun _ : ℕ=>data) 0 hab
  · intro x _ hc
    have hcn := (CancelOriginalMorse.critical_five_iff_native g x).mp hc
    exact (DifferentialGeometry.Morse.isNondegenerateCriticalPointAt_transContinuousLinearEquiv_iff
      nativeModel fiveCoordinates D₀.smooth
      (ActualRelativeIndexOrdering.original_critical_interior D₀ x hcn).2).mpr (D₀.morse x hcn)

/-- Both actual tagged suppliers are consumed. Compact sublevels of -g are
never requested; the high supplier returns to the ORIGINAL g-window. -/
theorem mixedLocalTarget_holds :
    mixedLocalTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) := by
  intro D₀ a b hab data
  cases data with
  | inl low =>
    refine ⟨original_low_strip D₀ hab low,?_⟩
    obtain ⟨h,hm,hs,hn,hO⟩ := NativeOpenEndPair.nativeOpenEndPairTarget_holds
      a b low (CancelOriginalMorse.smooth_five D₀.smooth)
    exact ⟨h,hm,hs,hn,hO⟩
  | inr high =>
    refine ⟨high.strip,?_⟩
    exact NativeHighPairCancel.nativeHighPairCancelTarget_holds
      (CancelOriginalMorse.smooth_five D₀.smooth) hab high.strip high.D high.F high.hp high.hq
      high.hp5 high.hq4 high.hε high.good high.chart high.gap

end Poincare4D.NativeRelativeCriticalSwap.MixedCancelLocal
