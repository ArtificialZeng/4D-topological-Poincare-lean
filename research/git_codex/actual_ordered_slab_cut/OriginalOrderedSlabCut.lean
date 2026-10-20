import FiniteIndexCut

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOrderedSlabCut
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open NativeRelativeIndexOrdering
variable {P:Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U:Opens P} {g:CappedCylinder (U:Set P)→ℝ} {f₀:P→ℝ} {f₁:U→ℝ} {a b:ℝ}

/-- Actual original slab is internally sorted and then cut between native
indices2/3, at a genuine THREE-STRATUM regular value of the NEW function.
The complete original end functions remain f0/f1, not new assumptions. -/
theorem exists_original_ordered_slab_cut
    (D₀:OriginalMorseData U g f₀ f₁)
    (hinj:InjOn g {x|g x∈Ioo a b∧IsCriticalPointAt nativeModel g x})
    (hB:∀x:P,f₀ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hT:∀x:U,f₁ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x)
    (hab:a<b) :
    ∃ (g':CappedCylinder (U:Set P)→ℝ) (D':OriginalMorseData U g' f₀ f₁)
      (K:Set (CappedCylinder (U:Set P))) (t:ℝ),
      IsCompact K ∧ K⊆g ⁻¹' Ioo a b ∧ (∀x∈K,nativeModel.IsInteriorPoint x) ∧
      EqOn g' g Kᶜ ∧ ModifiedWithin g a b g' ∧
      (∀x,IsCriticalPointAt nativeModel g' x↔IsCriticalPointAt nativeModel g x) ∧
      (∀x,IsCriticalPointAt nativeModel g x→morseIndex nativeModel g' x=morseIndex nativeModel g x) ∧
      isSelfIndexing nativeModel g' a b ∧
      InjOn g' {x|g' x∈Ioo a b∧IsCriticalPointAt nativeModel g' x} ∧
      D'.neighborhood=D₀.neighborhood ∧
      D'.bottom_neighborhood=D₀.bottom_neighborhood\K ∧
      D'.top_neighborhood=D₀.top_neighborhood\K ∧ t∈Ioo a b ∧
      (∀x,g' x∈Ioo a b→IsCriticalPointAt nativeModel g' x→morseIndex nativeModel g' x≤2→g' x<t) ∧
      (∀x,g' x∈Ioo a b→IsCriticalPointAt nativeModel g' x→3≤morseIndex nativeModel g' x→t<g' x) ∧
      RegularAt (g:=g') (f₀:=f₀) (f₁:=f₁) t := by
  obtain ⟨g',D',K,hK,hband,hInt,heq,hmod,hcrit,hidx,hsorted,hinj',hN,hBN,hTN⟩ :=
    exists_original_native_relative_index_ordering D₀ hinj hB hT
  obtain ⟨t,ht,hlow,hhigh,hregular⟩ := exists_native_index_two_three_cut D' hab hsorted
  refine ⟨g',D',K,t,hK,hband,hInt,heq,hmod,hcrit,hidx,hsorted,hinj',hN,hBN,hTN,
    ht,hlow,hhigh,hregular,?_,?_⟩
  · intro x hx
    exact hB x (by rw [hx];exact Ioo_subset_Icc_self ht)
  · intro x hx
    exact hT x (by rw [hx];exact Ioo_subset_Icc_self ht)

end Poincare4D.ActualOrderedSlabCut
