import MixedCancelAssembly

/-! CONDITIONAL normalization: raw selected pairs, disjoint locally finite
scheduling and ORIGINAL critical coverage remain explicit hypotheses. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.MixedMorse23Final
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open MixedCancelTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] [Nonempty P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

theorem mixedMorse23Target_holds :
    mixedMorse23Target (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) := by
  intro I _ D₀ a b hab data hd hlf coverage
  obtain ⟨h,H⟩ := MixedCancelAssembly.mixedPreservationTarget_holds I D₀ a b hab data hd hlf
  refine ⟨h,H,?_⟩
  intro x hc
  obtain ⟨hcg,hoff⟩ := (H.critical x).mp hc
  rcases coverage x hcg with hindex | ⟨i,hi⟩
  · rw [H.index x hc]
    exact hindex
  · exact (hoff i hi).elim

/-- A concrete EMPTY-family application of the full producer. Coverage then
means original g already has only indices 2/3; the actual output is h=g. -/
theorem actual_empty_family (D₀ : OriginalMorseData U g f₀ f₁)
    (coverage : ∀ x, IsCriticalPointAt nativeModel g x →
      morseIndex nativeModel g x=2 ∨ morseIndex nativeModel g x=3) :
    ∃ h : CappedCylinder (U:Set P)→ℝ, h=g ∧
      MixedPreservation (g:=g) (f₀:=f₀) (f₁:=f₁) (fun _ : Empty=>0) (fun _ : Empty=>0) h ∧
      ∀ x, IsCriticalPointAt nativeModel h x →
        morseIndex nativeModel h x=2 ∨ morseIndex nativeModel h x=3 := by
  obtain ⟨h,H,hi⟩ := mixedMorse23Target_holds Empty D₀ (fun _=>0) (fun _=>0)
    (fun i=>nomatch i) (fun i=>nomatch i) (fun i=>nomatch i)
    (locallyFinite_of_finite _) (fun x hc=>Or.inl (coverage x hc))
  exact ⟨h,H.empty_eq inferInstance,H,hi⟩

end Poincare4D.NativeRelativeCriticalSwap.MixedMorse23Final
