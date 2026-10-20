import ActualSingleCriticalValueSeparation

noncomputable section
set_option autoImplicit false
open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualFiniteCriticalValueSeparation
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {f₀ : P → ℝ} {f₁ : U → ℝ} {a b : ℝ}

/-- Genuine finite-shift induction with its actual compact interior support.
The current band is transferred back to the ORIGINAL g-band at each step;
the source of later locally-finite perturbation gluing is therefore retained. -/
theorem exists_actual_finset_critical_value_separation_with_support
    (s : Finset (CappedCylinder (U:Set P))) :
    ∀ {g : CappedCylinder (U:Set P) → ℝ} (D₀ : OriginalMorseData U g f₀ f₁),
      (∀ x ∈ s, g x ∈ Ioo a b ∧ IsCriticalPointAt nativeModel g x) →
      ∃ (g' : CappedCylinder (U:Set P) → ℝ) (D' : OriginalMorseData U g' f₀ f₁)
        (K : Set (CappedCylinder (U:Set P))),
        IsCompact K ∧ K ⊆ g ⁻¹' Ioo a b ∧
        (∀ x ∈ K, nativeModel.IsInteriorPoint x) ∧ EqOn g' g Kᶜ ∧
        ModifiedWithin g a b g' ∧
        (∀ x, IsCriticalPointAt nativeModel g' x ↔ IsCriticalPointAt nativeModel g x) ∧
        (∀ x, IsCriticalPointAt nativeModel g x →
          morseIndex nativeModel g' x = morseIndex nativeModel g x) ∧
        Set.InjOn g' (s : Set (CappedCylinder (U:Set P))) ∧
        D'.neighborhood = D₀.neighborhood ∧
        D'.bottom_neighborhood = D₀.bottom_neighborhood \ K ∧
        D'.top_neighborhood = D₀.top_neighborhood \ K := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro g D₀ _hs
      refine ⟨g, D₀, ∅, isCompact_empty, empty_subset _, ?_, fun _ _ => rfl,
        ModifiedWithin.refl g a b, fun _ => Iff.rfl, fun _ _ => rfl, ?_,
        rfl, ?_, ?_⟩
      · intro x hx
        exact False.elim hx
      · simp only [Finset.coe_empty, Set.injOn_empty]
      · simp only [Set.sdiff_empty]
      · simp only [Set.sdiff_empty]
  | @insert p s hps ih =>
      intro g D₀ hs
      obtain ⟨g₁, D₁, K₁, hK₁, hband₁, hInt₁, heq₁, hm₁,
        hc₁, hi₁, hinj₁, hN₁, hBN₁, hTN₁⟩ :=
        ih D₀ (fun x hx => hs x (Finset.mem_insert_of_mem hx))
      have hpmem := hs p (Finset.mem_insert_self p s)
      have hcp : IsCriticalPointAt nativeModel g₁ p := (hc₁ p).mpr hpmem.2
      have hp : g₁ p ∈ Ioo a b := hm₁.mapsTo hpmem.1
      have hB : (g₁ '' (s : Set (CappedCylinder (U:Set P)))).Finite :=
        s.finite_toSet.image g₁
      obtain ⟨g₂, D₂, K₂, hK₂, hband₂, hInt₂, heq₂, hm₂,
        hc₂, hi₂, hothers, hpB, hN₂, hBN₂, hTN₂⟩ :=
        exists_actual_shift_avoiding_finite_with_support D₁ p hcp hp hB
      refine ⟨g₂, D₂, K₁ ∪ K₂, hK₁.union hK₂, ?_, ?_, ?_,
        hm₁.trans hm₂, fun x => (hc₂ x).trans (hc₁ x),
        fun x hx => (hi₂ x ((hc₁ x).mpr hx)).trans (hi₁ x hx), ?_,
        hN₂.trans hN₁, ?_, ?_⟩
      · intro x hx
        rcases hx with hx | hx
        · exact hband₁ hx
        · have hmem := hband₂ hx
          rwa [hm₁.preimage_Ioo] at hmem
      · intro x hx
        rcases hx with hx | hx
        · exact hInt₁ x hx
        · exact hInt₂ x hx
      · intro x hx
        exact (heq₂ (fun h => hx (Or.inr h))).trans
          (heq₁ (fun h => hx (Or.inl h)))
      · have hkeep : ∀ x ∈ s, g₂ x = g₁ x := by
          intro x hx
          apply hothers x ((hc₁ x).mpr (hs x (Finset.mem_insert_of_mem hx)).2)
          intro hxp
          exact hps (hxp ▸ hx)
        intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
        rcases hx with rfl | hx
        · rcases hy with rfl | hy
          · rfl
          · exact False.elim (hpB ⟨y, hy, (hkeep y hy).symm.trans hxy.symm⟩)
        · rcases hy with rfl | hy
          · exact False.elim (hpB ⟨x, hx, (hkeep x hx).symm.trans hxy⟩)
          · exact hinj₁ hx hy ((hkeep x hx).symm.trans (hxy.trans (hkeep y hy)))
      · rw [hBN₂, hBN₁]
        ext x
        simp only [Set.mem_sdiff, mem_union]
        tauto
      · rw [hTN₂, hTN₁]
        ext x
        simp only [Set.mem_sdiff, mem_union]
        tauto

/-- Actual compact regular-slab native critical values become pairwise
DISTINCT on the same original W, retaining genuine compact interior support.
This is distinct-value separation, NOT index ordering or cancellation. -/
theorem exists_actual_finite_critical_value_separation_with_support
    {g : CappedCylinder (U:Set P) → ℝ} (D₀ : OriginalMorseData U g f₀ f₁)
    (hab : a < b)
    (ha : RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) a)
    (hb : RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) b) :
    ∃ (g' : CappedCylinder (U:Set P) → ℝ) (D' : OriginalMorseData U g' f₀ f₁)
      (K : Set (CappedCylinder (U:Set P))),
      IsCompact K ∧ K ⊆ g ⁻¹' Ioo a b ∧
      (∀ x ∈ K, nativeModel.IsInteriorPoint x) ∧ EqOn g' g Kᶜ ∧
      ModifiedWithin g a b g' ∧
      (∀ x, IsCriticalPointAt nativeModel g' x ↔ IsCriticalPointAt nativeModel g x) ∧
      (∀ x, IsCriticalPointAt nativeModel g x →
        morseIndex nativeModel g' x = morseIndex nativeModel g x) ∧
      Set.InjOn g' {x | g x ∈ Ioo a b ∧ IsCriticalPointAt nativeModel g x} ∧
      Set.InjOn g' {x | g' x ∈ Ioo a b ∧ IsCriticalPointAt nativeModel g' x} ∧
      RegularAt (g:=g') (f₀:=f₀) (f₁:=f₁) a ∧
      RegularAt (g:=g') (f₀:=f₀) (f₁:=f₁) b ∧
      (∀ x:P, g' (bottom (U:Set P) x) = f₀ x) ∧
      (∀ x:U, g' (top (U:Set P) x) = f₁ x) ∧
      D'.neighborhood = D₀.neighborhood ∧
      D'.bottom_neighborhood = D₀.bottom_neighborhood \ K ∧
      D'.top_neighborhood = D₀.top_neighborhood \ K := by
  classical
  let S : Set (CappedCylinder (U:Set P)) :=
    {x | g x ∈ Ioo a b ∧ IsCriticalPointAt nativeModel g x}
  have hcompact : IsCompact (g ⁻¹' Icc a b) :=
    (ActualRelativeIndexOrdering.original_morse_strip D₀ hab ha hb).compact
  have hS : S.Finite := (D₀.finite (g ⁻¹' Icc a b) hcompact).subset
    (fun x hx => ⟨Ioo_subset_Icc_self hx.1, hx.2⟩)
  let s := hS.toFinset
  have hsset : (s : Set (CappedCylinder (U:Set P))) = S := hS.coe_toFinset
  have hs : ∀ x ∈ s, g x ∈ Ioo a b ∧ IsCriticalPointAt nativeModel g x := by
    intro x hx
    have hxs : x ∈ (s : Set (CappedCylinder (U:Set P))) := hx
    rw [hsset] at hxs
    exact hxs
  obtain ⟨g', D', K, hK, hband, hInt, heq, hm, hc, hi, hinj, hN, hBN, hTN⟩ :=
    exists_actual_finset_critical_value_separation_with_support s D₀ hs
  have hinjold : Set.InjOn g' S := by rwa [hsset] at hinj
  have hset : {x | g' x ∈ Ioo a b ∧ IsCriticalPointAt nativeModel g' x} = S := by
    ext x
    constructor
    · intro hx
      have hxold : g x ∈ Ioo a b := by
        have hmem : x ∈ g' ⁻¹' Ioo a b := hx.1
        rwa [hm.preimage_Ioo] at hmem
      exact ⟨hxold, (hc x).mp hx.2⟩
    · intro hx
      exact ⟨hm.mapsTo hx.1, (hc x).mpr hx.2⟩
  have ha' : RegularAt (g:=g') (f₀:=f₀) (f₁:=f₁) a := by
    refine ⟨?_, ha.2⟩
    intro x hx hcx
    have hxold : g x = a := by
      have hmem : x ∈ g' ⁻¹' {a} := hx
      rwa [hm.preimage_singleton_left] at hmem
    exact ha.1 x hxold ((hc x).mp hcx)
  have hb' : RegularAt (g:=g') (f₀:=f₀) (f₁:=f₁) b := by
    refine ⟨?_, hb.2⟩
    intro x hx hcx
    have hxold : g x = b := by
      have hmem : x ∈ g' ⁻¹' {b} := hx
      rwa [hm.preimage_singleton_right] at hmem
    exact hb.1 x hxold ((hc x).mp hcx)
  refine ⟨g', D', K, hK, hband, hInt, heq, hm, hc, hi, hinjold,
    ?_, ha', hb', ?_, ?_, hN, hBN, hTN⟩
  · rwa [hset]
  · exact congrFun (ActualIsolatedCriticalValueGap.original_bottom_restriction_eq D')
  · exact congrFun (ActualIsolatedCriticalValueGap.original_top_restriction_eq D')

/-- The smaller interface is a projection of the real support-retaining
producer; no second finite perturbation or desired separated map is used. -/
theorem exists_actual_finite_critical_value_separation
    {g : CappedCylinder (U:Set P) → ℝ} (D₀ : OriginalMorseData U g f₀ f₁)
    (hab : a < b)
    (ha : RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) a)
    (hb : RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) b) :
    ∃ (g' : CappedCylinder (U:Set P) → ℝ) (D' : OriginalMorseData U g' f₀ f₁),
      ModifiedWithin g a b g' ∧
      (∀ x, IsCriticalPointAt nativeModel g' x ↔ IsCriticalPointAt nativeModel g x) ∧
      (∀ x, IsCriticalPointAt nativeModel g x →
        morseIndex nativeModel g' x = morseIndex nativeModel g x) ∧
      Set.InjOn g' {x | g x ∈ Ioo a b ∧ IsCriticalPointAt nativeModel g x} ∧
      Set.InjOn g' {x | g' x ∈ Ioo a b ∧ IsCriticalPointAt nativeModel g' x} ∧
      RegularAt (g:=g') (f₀:=f₀) (f₁:=f₁) a ∧
      RegularAt (g:=g') (f₀:=f₀) (f₁:=f₁) b ∧
      (∀ x:P, g' (bottom (U:Set P) x) = f₀ x) ∧
      (∀ x:U, g' (top (U:Set P) x) = f₁ x) ∧
      D'.neighborhood = D₀.neighborhood := by
  obtain ⟨g', D', _K, _hK, _hband, _hInt, _heq, hm, hc, hi, hio,
    hin, ha', hb', hB, hT, hN, _hBN, _hTN⟩ :=
    exists_actual_finite_critical_value_separation_with_support D₀ hab ha hb
  exact ⟨g', D', hm, hc, hi, hio, hin, ha', hb', hB, hT, hN⟩

end Poincare4D.ActualFiniteCriticalValueSeparation
