import ActualFiniteCriticalValueSeparation

noncomputable section
set_option autoImplicit false
open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualFiniteForbiddenCriticalValues
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open ActualNativeCriticalValueShift

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {a b : ℝ}

/-- Actual finite native critical-value separation that additionally avoids an
arbitrary prescribed finite set `B` of real output values.

The induction inserts one critical point at a time.  At the insert step the
genuine compact-supported single-point shift is applied with the finite union
`B ∪ g₁ '' s` forbidden, so the new critical value simultaneously avoids `B`
and every previous critical value, while all other critical values are kept.
The support of the final perturbation is the finite union of the intermediate
actual compact interior supports, and the true current band of each later step
is pulled back to the original `g`-band through `ModifiedWithin.preimage_Ioo`.
No desired perturbed map, support or separation is assumed as a premise. -/
theorem exists_actual_finset_critical_value_separation_avoiding_with_support
    (s : Finset (CappedCylinder (U:Set P)))
    (a b : ℝ) (B : Set ℝ) (hB : B.Finite)
    {g : CappedCylinder (U:Set P) → ℝ} (D₀ : OriginalMorseData U g f₀ f₁)
    (hs : ∀ x ∈ s, g x ∈ Ioo a b ∧ IsCriticalPointAt nativeModel g x) :
    ∃ (g' : CappedCylinder (U:Set P) → ℝ) (D' : OriginalMorseData U g' f₀ f₁)
      (K : Set (CappedCylinder (U:Set P))),
      IsCompact K ∧ K ⊆ g ⁻¹' Ioo a b ∧
      (∀ x ∈ K, nativeModel.IsInteriorPoint x) ∧ EqOn g' g Kᶜ ∧
      ModifiedWithin g a b g' ∧
      (∀ x, IsCriticalPointAt nativeModel g' x ↔ IsCriticalPointAt nativeModel g x) ∧
      (∀ x, IsCriticalPointAt nativeModel g x →
        morseIndex nativeModel g' x = morseIndex nativeModel g x) ∧
      Set.InjOn g' (s : Set (CappedCylinder (U:Set P))) ∧
      (∀ x ∈ s, g' x ∉ B) ∧
      D'.neighborhood = D₀.neighborhood ∧
      D'.bottom_neighborhood = D₀.bottom_neighborhood \ K ∧
      D'.top_neighborhood = D₀.top_neighborhood \ K := by
  classical
  revert hs
  induction s using Finset.induction_on with
  | empty =>
      intro hs
      refine ⟨g, D₀, ∅, isCompact_empty, empty_subset _, ?_, fun _ _ => rfl,
        ModifiedWithin.refl g a b, fun _ => Iff.rfl, fun _ _ => rfl, ?_, ?_,
        rfl, ?_, ?_⟩
      · intro x hx
        exact False.elim hx
      · simp only [Finset.coe_empty, Set.injOn_empty]
      · intro x hx
        exact absurd hx (by simp)
      · simp only [Set.sdiff_empty]
      · simp only [Set.sdiff_empty]
  | @insert p s hps ih =>
      intro hs
      obtain ⟨g₁, D₁, K₁, hK₁, hband₁, hInt₁, heq₁, hm₁,
        hc₁, hi₁, hinj₁, havoid₁, hN₁, hBN₁, hTN₁⟩ :=
        ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))
      have hpmem := hs p (Finset.mem_insert_self p s)
      have hcp : IsCriticalPointAt nativeModel g₁ p := (hc₁ p).mpr hpmem.2
      have hp : g₁ p ∈ Ioo a b := hm₁.mapsTo hpmem.1
      have hBfin : (B ∪ g₁ '' (s : Set (CappedCylinder (U:Set P)))).Finite :=
        hB.union (s.finite_toSet.image g₁)
      obtain ⟨g₂, D₂, K₂, hK₂, hband₂, hInt₂, heq₂, hm₂,
        hc₂, hi₂, hothers, hpB₂, hN₂, hBN₂, hTN₂⟩ :=
        Poincare4D.ActualFiniteCriticalValueSeparation.exists_actual_shift_avoiding_finite_with_support
          D₁ p hcp hp hBfin
      refine ⟨g₂, D₂, K₁ ∪ K₂, hK₁.union hK₂, ?_, ?_, ?_,
        hm₁.trans hm₂, fun x => (hc₂ x).trans (hc₁ x),
        fun x hx => (hi₂ x ((hc₁ x).mpr hx)).trans (hi₁ x hx), ?_, ?_,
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
          · exact False.elim (hpB₂ (Or.inr ⟨y, hy, (hkeep y hy).symm.trans hxy.symm⟩))
        · rcases hy with rfl | hy
          · exact False.elim (hpB₂ (Or.inr ⟨x, hx, (hkeep x hx).symm.trans hxy⟩))
          · exact hinj₁ hx hy ((hkeep x hx).symm.trans (hxy.trans (hkeep y hy)))
      · intro x hx
        simp only [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · intro h
          exact hpB₂ (Or.inl h)
        · have hxne : x ≠ p := by
            intro hxp
            exact hps (hxp ▸ hx)
          have hsame := hothers x
            ((hc₁ x).mpr (hs x (Finset.mem_insert_of_mem hx)).2) hxne
          rw [hsame]
          exact havoid₁ x hx
      · rw [hBN₂, hBN₁]
        ext x
        simp only [Set.mem_sdiff, mem_union]
        tauto
      · rw [hTN₂, hTN₁]
        ext x
        simp only [Set.mem_sdiff, mem_union]
        tauto

/-- Smaller interface of the same actual construction: the retained compact
support is projected away, but none of the separation or avoidance outputs are
weakened and no second perturbation is introduced. -/
theorem exists_actual_finset_critical_value_separation_avoiding
    (s : Finset (CappedCylinder (U:Set P)))
    (a b : ℝ) (B : Set ℝ) (hB : B.Finite)
    {g : CappedCylinder (U:Set P) → ℝ} (D₀ : OriginalMorseData U g f₀ f₁)
    (hs : ∀ x ∈ s, g x ∈ Ioo a b ∧ IsCriticalPointAt nativeModel g x) :
    ∃ (g' : CappedCylinder (U:Set P) → ℝ) (D' : OriginalMorseData U g' f₀ f₁),
      ModifiedWithin g a b g' ∧
      (∀ x, IsCriticalPointAt nativeModel g' x ↔ IsCriticalPointAt nativeModel g x) ∧
      (∀ x, IsCriticalPointAt nativeModel g x →
        morseIndex nativeModel g' x = morseIndex nativeModel g x) ∧
      Set.InjOn g' (s : Set (CappedCylinder (U:Set P))) ∧
      (∀ x ∈ s, g' x ∉ B) ∧
      D'.neighborhood = D₀.neighborhood := by
  obtain ⟨g', D', _K, _hK, _hband, _hInt, _heq, hm, hc, hi,
    hinj, havoid, hN, _hBN, _hTN⟩ :=
    exists_actual_finset_critical_value_separation_avoiding_with_support
      s a b B hB D₀ hs
  exact ⟨g', D', hm, hc, hi, hinj, havoid, hN⟩

end Poincare4D.ActualFiniteForbiddenCriticalValues
