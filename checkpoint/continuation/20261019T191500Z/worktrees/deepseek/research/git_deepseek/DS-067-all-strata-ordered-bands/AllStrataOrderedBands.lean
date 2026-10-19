import AllStrataOrderedBandsContract
import AllStrataCriticalValues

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

theorem ordered_values_checkpoint (F : JointFamily U g f₀ f₁ u v N) :
    OrderedValuesCheckpoint F := by
  classical
  refine ⟨(allCriticalValues F).card, (allCriticalValues F).orderEmbOfFin rfl, ?_, ?_⟩
  · exact ((allCriticalValues F).orderEmbOfFin rfl).strictMono
  · rw [Finset.range_orderEmbOfFin]

theorem ordered_bands_checkpoint (F : JointFamily U g f₀ f₁ u v N) :
    OrderedBandsCheckpoint F := by
  classical
  intro hreg
  set s : Finset ℝ := allCriticalValues F with hs
  let c : Fin s.card → ℝ := s.orderEmbOfFin rfl
  have hc_strict : StrictMono c := (s.orderEmbOfFin rfl).strictMono
  have hc_range : Set.range c = (s : Set ℝ) := by
    have h : c = s.orderEmbOfFin rfl := rfl
    rw [h]
    exact Finset.range_orderEmbOfFin s rfl
  have hc_mem : ∀ i, c i ∈ s := by
    intro i
    have h : c i ∈ Set.range c := ⟨i, rfl⟩
    rwa [hc_range] at h
  have hε : ∀ i, ∃ ε : ℝ, 0 < ε ∧ Icc (c i - ε) (c i + ε) ⊆ Ioo u v := by
    intro i
    obtain ⟨ε, hpos, hband, -, -, -⟩ := common_band_checkpoint F hreg (c i) (hc_mem i)
    exact ⟨ε, hpos, hband⟩
  choose ε hεpos hεband using hε
  have hcIoo : ∀ i, c i ∈ Ioo u v := by
    intro i
    have hmem : c i ∈ Icc (c i - ε i) (c i + ε i) :=
      ⟨by linarith [hεpos i], by linarith [hεpos i]⟩
    exact hεband i hmem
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
  obtain ⟨δ, hδpos, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧
      ∀ k : Fin s.card ⊕ Fin s.card ⊕ Fin s.card ⊕ Gap, δ ≤ β k := by
    by_cases hne : (Finset.univ.image β).Nonempty
    · refine ⟨(Finset.univ.image β).min' hne, ?_, ?_⟩
      · obtain ⟨k, -, hk⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image β) hne)
        rw [← hk]
        exact hβpos k
      · intro k
        exact Finset.min'_le _ (β k) (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
    · refine ⟨1, one_pos, ?_⟩
      intro k
      exact absurd ⟨β k, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩ hne
  refine ⟨s.card, c, δ, hc_strict, hc_range, hδpos, ?_, ?_, ?_⟩
  · intro i x hx
    constructor
    · have h1 : δ ≤ (c i - u) / 4 := hδle (.inr (.inl i))
      have h2 : u < c i := (hcIoo i).1
      linarith [hx.1]
    · have h1 : δ ≤ (v - c i) / 4 := hδle (.inr (.inr (.inl i)))
      have h2 : c i < v := (hcIoo i).2
      linarith [hx.2]
  · intro i j hij
    have hgap : δ ≤ (c j - c i) / 4 := hδle (.inr (.inr (.inr ⟨(i, j), hij⟩)))
    have hlt : c i < c j := hc_strict hij
    linarith
  · intro t ht hnot
    refine ⟨?_, ?_, ?_⟩
    · intro x hx hcrit
      have hmem : t ∈ s := by
        have hm : t ∈ allCriticalValues F :=
          (exact_membership_checkpoint F t).mpr (Or.inl ⟨x, (by rw [hx]; exact ht), hcrit, hx⟩)
        simpa only [hs] using hm
      have hrange : t ∈ Set.range c := by rw [hc_range]; exact hmem
      obtain ⟨i, hi⟩ := hrange
      apply hnot i
      rw [← hi]
      exact ⟨by linarith [hδpos], by linarith [hδpos]⟩
    · intro x hx hcrit
      have hmem : t ∈ s := by
        have hm : t ∈ allCriticalValues F :=
          (exact_membership_checkpoint F t).mpr (Or.inr (Or.inl ⟨x, (by rw [hx]; exact ht), hcrit, hx⟩))
        simpa only [hs] using hm
      have hrange : t ∈ Set.range c := by rw [hc_range]; exact hmem
      obtain ⟨i, hi⟩ := hrange
      apply hnot i
      rw [← hi]
      exact ⟨by linarith [hδpos], by linarith [hδpos]⟩
    · intro x hx hcrit
      have hmem : t ∈ s := by
        have hm : t ∈ allCriticalValues F :=
          (exact_membership_checkpoint F t).mpr (Or.inr (Or.inr ⟨x, (by rw [hx]; exact ht), hcrit, hx⟩))
        simpa only [hs] using hm
      have hrange : t ∈ Set.range c := by rw [hc_range]; exact hmem
      obtain ⟨i, hi⟩ := hrange
      apply hnot i
      rw [← hi]
      exact ⟨by linarith [hδpos], by linarith [hδpos]⟩

end Poincare4D.HCAllStrataOrderedBandsContract

#print axioms Poincare4D.HCAllStrataOrderedBandsContract.ordered_values_checkpoint
#print axioms Poincare4D.HCAllStrataOrderedBandsContract.ordered_bands_checkpoint
