import AllStrataOrderedBandsContract

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.HCAllStrataOrderedBandsContract

open DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles HCAllStrataCriticalValueContract

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U : Set P))}

/-- Checkpoint 1: the finite critical values of the three original strata admit one
common strictly increasing enumeration; multiplicity stays collapsed to one value. -/
theorem ordered_values_checkpoint (F : JointFamily U g f₀ f₁ u v N) :
    OrderedValuesCheckpoint F := by
  classical
  refine ⟨(allCriticalValues F).card, (allCriticalValues F).orderEmbOfFin rfl, ?_, ?_⟩
  · exact (allCriticalValues F).strictMono_orderEmbOfFin rfl
  · rw [Finset.range_orderEmbOfFin]

/-- Checkpoint 2: one uniform positive radius isolates every ordered value band inside
the original slab and separated, and everything outside the open bands in `[u,v]` is
regular for all three original maps. -/
theorem ordered_bands_checkpoint (F : JointFamily U g f₀ f₁ u v N) :
    OrderedBandsCheckpoint F := by
  classical
  intro hreg
  set s : Finset ℝ := allCriticalValues F with hs
  let c : Fin s.card → ℝ := s.orderEmbOfFin rfl
  have hc_strict : StrictMono c := s.strictMono_orderEmbOfFin rfl
  have hc_range : Set.range c = (s : Set ℝ) := by
    have h : c = s.orderEmbOfFin rfl := rfl
    rw [h]
    exact Finset.range_orderEmbOfFin s rfl
  have hc_mem : ∀ i, c i ∈ s := by
    intro i
    have h : c i ∈ Set.range c := ⟨i, rfl⟩
    rwa [hc_range] at h
  -- DS064 radii around each value
  have hε : ∀ i, ∃ ε : ℝ, 0 < ε ∧ Icc (c i - ε) (c i + ε) ⊆ Ioo u v := by
    intro i
    obtain ⟨ε, hpos, hband, -, -, -⟩ := common_band_checkpoint F hreg (c i) (hc_mem i)
    exact ⟨ε, hpos, hband⟩
  choose ε hεpos hεband using hε
  -- each value is strictly inside the slab
  have hcIoo : ∀ i, c i ∈ Ioo u v := by
    intro i
    have hmem : c i ∈ Icc (c i - ε i) (c i + ε i) :=
      ⟨by linarith [hεpos i], by linarith [hεpos i]⟩
    exact hεband i hmem
  -- the finite set of candidate bounds
  let Gap := {p : Fin s.card × Fin s.card // p.1 < p.2}
  let β : Fin s.card ⊕ Fin s.card ⊕ Fin s.card ⊕ Gap → ℝ := fun k =>
    match k with
    | .inl i => ε i / 4
    | .inr (.inl i) => (c i - u) / 4
    | .inr (.inr (.inl i)) => (v - c i) / 4
    | .inr (.inr (.inr p)) => (c p.1.2 - c p.1.1) / 4
  have hβpos : ∀ k, 0 < β k := by
    rintro (i | i | i | p)
    · have := hεpos i; simp only [β]; linarith
    · have := (hcIoo i).1; simp only [β]; linarith
    · have := (hcIoo i).2; simp only [β]; linarith
    · have := hc_strict p.2; simp only [β]; linarith
  -- one positive δ below every candidate bound
  obtain ⟨δ, hδpos, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧
      ∀ k : Fin s.card ⊕ Fin s.card ⊕ Fin s.card ⊕ Gap, δ ≤ β k := by
    by_cases hne : (Finset.univ.image β).Nonempty
    · refine ⟨(Finset.univ.image β).min' hne, ?_, ?_⟩
      · have hmem := Finset.min'_mem (Finset.univ.image β) hne
        exact hβpos _ (by simpa using hmem)
      · intro k
        exact Finset.min'_le _ (β k) (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
    · refine ⟨1, one_pos, ?_⟩
      intro k
      exact absurd ⟨β k, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩ hne
  refine ⟨s.card, c, δ, hc_strict, hc_range, hδpos, ?_, ?_, ?_⟩
  · -- each closed band lies inside the original slab
    intro i x hx
    constructor
    · have h1 : δ ≤ (c i - u) / 4 := hδle (.inr (.inl i))
      have h2 : u < c i := (hcIoo i).1
      linarith [hx.1]
    · have h1 : δ ≤ (v - c i) / 4 := hδle (.inr (.inr (.inl i)))
      have h2 : c i < v := (hcIoo i).2
      linarith [hx.2]
  · -- bands are strictly separated
    intro i j hij
    have hgap : δ ≤ (c j - c i) / 4 := hδle (.inr (.inr (.inr ⟨(i, j), hij⟩)))
    have hlt : c i < c j := hc_strict hij
    linarith
  · -- every remaining level of the closed slab is regular for all three maps
    intro t ht hnot
    refine ⟨?_, ?_, ?_⟩
    · intro x hx hcrit
      have hmem : t ∈ s := by
        have hcritval : t ∈ allCriticalValues F := by
          have hm := (exact_membership_checkpoint F t).mpr
            (Or.inl ⟨x, ⟨ht.1, ht.2⟩, hcrit, hx⟩)
          simpa only [hs] using hm
        simpa only [hs] using hcritval
      have hrange : t ∈ Set.range c := by rw [hc_range]; exact hmem
      obtain ⟨i, hi⟩ := hrange
      apply hnot i
      rw [← hi]
      exact ⟨by linarith [hδpos], by linarith [hδpos]⟩
    · intro x hx hcrit
      have hmem : t ∈ s := by
        have hcritval : t ∈ allCriticalValues F := by
          have hm := (exact_membership_checkpoint F t).mpr
            (Or.inr (Or.inl ⟨x, ⟨ht.1, ht.2⟩, hcrit, hx⟩))
          simpa only [hs] using hm
        simpa only [hs] using hcritval
      have hrange : t ∈ Set.range c := by rw [hc_range]; exact hmem
      obtain ⟨i, hi⟩ := hrange
      apply hnot i
      rw [← hi]
      exact ⟨by linarith [hδpos], by linarith [hδpos]⟩
    · intro x hx hcrit
      have hmem : t ∈ s := by
        have hcritval : t ∈ allCriticalValues F := by
          have hm := (exact_membership_checkpoint F t).mpr
            (Or.inr (Or.inr ⟨x, ⟨ht.1, ht.2⟩, hcrit, hx⟩))
          simpa only [hs] using hm
        simpa only [hs] using hcritval
      have hrange : t ∈ Set.range c := by rw [hc_range]; exact hmem
      obtain ⟨i, hi⟩ := hrange
      apply hnot i
      rw [← hi]
      exact ⟨by linarith [hδpos], by linarith [hδpos]⟩

end Poincare4D.HCAllStrataOrderedBandsContract
