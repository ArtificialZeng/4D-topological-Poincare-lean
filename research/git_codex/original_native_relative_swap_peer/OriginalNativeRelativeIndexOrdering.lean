import NativeSlabInversions

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeIndexOrdering
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeRelativeCriticalSwap
variable {P:Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U:Opens P} {f₀:P→ℝ} {f₁:U→ℝ} {a b:ℝ}

/-- Strong finite inversion-count induction on actual original native
Morse functions, retaining complete data and the finite UNION of actual
compact interior supports. Every swap preserves SAME physical functions. -/
theorem exists_original_native_ordering_of_inversion_count
    (hB:∀x:P,f₀ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hT:∀x:U,f₁ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) (N:ℕ) :
    ∀ (g:CappedCylinder (U:Set P)→ℝ) (D₀:OriginalMorseData U g f₀ f₁),
    InjOn g {x|g x∈Ioo a b∧IsCriticalPointAt nativeModel g x}→
    (slabInversions g a b).ncard=N→
    ∃ (g':CappedCylinder (U:Set P)→ℝ) (D':OriginalMorseData U g' f₀ f₁)
      (K:Set (CappedCylinder (U:Set P))),
      IsCompact K ∧ K⊆g ⁻¹' Ioo a b ∧ (∀x∈K,nativeModel.IsInteriorPoint x) ∧
      EqOn g' g Kᶜ ∧ ModifiedWithin g a b g' ∧
      (∀x,IsCriticalPointAt nativeModel g' x↔IsCriticalPointAt nativeModel g x) ∧
      (∀x,IsCriticalPointAt nativeModel g x→morseIndex nativeModel g' x=morseIndex nativeModel g x) ∧
      isSelfIndexing nativeModel g' a b ∧
      InjOn g' {x|g' x∈Ioo a b∧IsCriticalPointAt nativeModel g' x} ∧
      D'.neighborhood=D₀.neighborhood ∧
      D'.bottom_neighborhood=D₀.bottom_neighborhood\K ∧
      D'.top_neighborhood=D₀.top_neighborhood\K := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro g D₀ hinj hN
    by_cases hz:slabInversions g a b=∅
    · refine ⟨g,D₀,∅,isCompact_empty,empty_subset _,fun x hx=>hx.elim,fun _ _=>rfl,
        ModifiedWithin.refl g a b,fun _=>Iff.rfl,fun _ _=>rfl,
        native_selfIndexing_of_slabInversions_empty D₀ hinj hz,hinj,rfl,?_,?_⟩ <;> simp
    · obtain ⟨p,q,hp,hq,hcp,hcq,hlt,hidx,hadj⟩ :=
        exists_adjacent_native_inversion D₀ (nonempty_iff_ne_empty.mpr hz)
      obtain ⟨g₁,D₁,K₁,hK₁,hband₁,hInt₁,heq₁,hm₁,hc₁,hi₁,hgp,hgq,_,hother,hinj₁,hsep,hN₁,hBN₁,hTN₁⟩ :=
        exists_original_native_relative_swap D₀ hinj hB hT hp hq hcp hcq hlt hadj hidx
      have hss:=slabInversions_ssubset_of_native_swap D₀ D₁ hinj hp hq hcp hcq hlt hadj hidx
        hm₁ hc₁ hi₁ hgp hgq hother hsep
      have hless:(slabInversions g₁ a b).ncard<N := by
        rw [←hN]
        exact Set.ncard_lt_ncard hss (slabInversions_finite D₀)
      obtain ⟨g₂,D₂,K₂,hK₂,hband₂,hInt₂,heq₂,hm₂,hc₂,hi₂,hself₂,hinj₂,hN₂,hBN₂,hTN₂⟩ :=
        ih _ hless g₁ D₁ hinj₁ rfl
      refine ⟨g₂,D₂,K₁∪K₂,hK₁.union hK₂,?_,?_,?_,hm₁.trans hm₂,
        fun x=>(hc₂ x).trans (hc₁ x),
        fun x hx=>(hi₂ x ((hc₁ x).mpr hx)).trans (hi₁ x hx),
        hself₂,hinj₂,hN₂.trans hN₁,?_,?_⟩
      · intro x hx
        rcases hx with hx|hx
        · exact hband₁ hx
        · have hm:=hband₂ hx
          rwa [hm₁.preimage_Ioo] at hm
      · intro x hx
        rcases hx with hx|hx
        · exact hInt₁ x hx
        · exact hInt₂ x hx
      · intro x hx
        exact (heq₂ (fun h=>hx (Or.inr h))).trans (heq₁ (fun h=>hx (Or.inl h)))
      · rw [hBN₂,hBN₁]
        ext x
        simp only [Set.mem_sdiff,mem_union]
        tauto
      · rw [hTN₂,hTN₁]
        ext x
        simp only [Set.mem_sdiff,mem_union]
        tauto

/-- Original-data INDEX SORTING on ONE original compact height slab whose
ENTIRE physical-boundary restrictions are regular. Actual finite inversion
induction constructs the sorted function and complete original native data,
with genuine compact-interior support and SAME complete physical ends. -/
theorem exists_original_native_relative_index_ordering
    {g:CappedCylinder (U:Set P)→ℝ} (D₀:OriginalMorseData U g f₀ f₁)
    (hinj:InjOn g {x|g x∈Ioo a b∧IsCriticalPointAt nativeModel g x})
    (hB:∀x:P,f₀ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hT:∀x:U,f₁ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    ∃ (g':CappedCylinder (U:Set P)→ℝ) (D':OriginalMorseData U g' f₀ f₁)
      (K:Set (CappedCylinder (U:Set P))),
      IsCompact K ∧ K⊆g ⁻¹' Ioo a b ∧ (∀x∈K,nativeModel.IsInteriorPoint x) ∧
      EqOn g' g Kᶜ ∧ ModifiedWithin g a b g' ∧
      (∀x,IsCriticalPointAt nativeModel g' x↔IsCriticalPointAt nativeModel g x) ∧
      (∀x,IsCriticalPointAt nativeModel g x→morseIndex nativeModel g' x=morseIndex nativeModel g x) ∧
      isSelfIndexing nativeModel g' a b ∧
      InjOn g' {x|g' x∈Ioo a b∧IsCriticalPointAt nativeModel g' x} ∧
      D'.neighborhood=D₀.neighborhood ∧
      D'.bottom_neighborhood=D₀.bottom_neighborhood\K ∧
      D'.top_neighborhood=D₀.top_neighborhood\K :=
  exists_original_native_ordering_of_inversion_count hB hT (slabInversions g a b).ncard g D₀ hinj rfl

end Poincare4D.NativeRelativeIndexOrdering
