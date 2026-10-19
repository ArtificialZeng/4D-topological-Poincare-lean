import Poincare4D.RelationDefs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.Regular

/-!
The closed-neighborhood step of Freedman, The topology of four-dimensional
manifolds (1982), Lemma 9.3, printed p. 434. The closed neighborhood and its
uniform fiber bound are constructed using compactness, rather than assumed.
-/

namespace Poincare4D

open Set Metric Filter _root_.Topology

private theorem compact_diam_lt_of_pairwise_dist_lt
    {X : Type*} [MetricSpace X] {K : Set X} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε)
    (hpair : ∀ x ∈ K, ∀ y ∈ K, dist x y < ε) : diam K < ε := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simpa only [diam_empty] using hε
  · obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hmax⟩ :=
      (hK.prod hK).exists_isMaxOn (hne.prod hne) continuous_dist.continuousOn
    have hle : diam K ≤ dist a b :=
      diam_le_of_forall_dist_le dist_nonneg (fun x hx y hy => isMaxOn_iff.mp hmax (x, y) ⟨hx, hy⟩)
    exact hle.trans_lt (hpair a ha b hb)

/-- Compactness converts an open condition on pairs of points of a closed set
into a condition holding on the square of an actual closed neighborhood. -/
private theorem exists_closed_neighborhood_prod_subset
    {P : Type*} [MetricSpace P] [CompactSpace P]
    {R Ω : Set P} (hR : IsClosed R) (hΩ : IsOpen Ω) (hRΩ : R ⊆ Ω)
    {W : Set (P × P)} (hW : IsOpen W) (hRW : R ×ˢ R ⊆ W) :
    ∃ U N : Set P, IsOpen U ∧ IsClosed N ∧ R ⊆ U ∧ U ⊆ N ∧
      N ⊆ Ω ∧ N ×ˢ N ⊆ W := by
  have hcompact : IsCompact R := hR.isCompact
  have hnhds : W ∈ 𝓝ˢ R ×ˢ 𝓝ˢ R := by
    rw [← hcompact.nhdsSet_prod_eq hcompact]
    exact hW.mem_nhdsSet.mpr hRW
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp hnhds
  obtain ⟨VA, hVA, hRVA, hVAA⟩ := mem_nhdsSet_iff_exists.mp hA
  obtain ⟨VB, hVB, hRVB, hVBB⟩ := mem_nhdsSet_iff_exists.mp hB
  obtain ⟨U, hU, hRU, hclosure⟩ := normal_exists_closure_subset hR
    ((hVA.inter hVB).inter hΩ)
    (fun x hx => ⟨⟨hRVA hx, hRVB hx⟩, hRΩ hx⟩)
  refine ⟨U, closure U, hU, isClosed_closure, hRU, subset_closure,
    fun x hx => (hclosure hx).2, ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  exact hAB ⟨hVAA (hclosure hx).1.1, hVBB (hclosure hy).1.2⟩

/-- A closed relation between compact metric spaces whose right fibers all have
 diameter less than the same positive epsilon has a closed neighborhood with
 the same bound. The neighborhood can be kept inside any prescribed open set.
 This is Freedman's Lemma 9.3, with the neighborhood witnesses explicit. -/
theorem exists_closed_neighborhood_rightFiber_diam_lt_within
    {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y]
    {R : Relation X Y} (hR : IsClosed R) {ε : ℝ} (hε : 0 < ε)
    (hdiam : ∀ y, diam (rightFiber R y) < ε)
    {Ω : Set (X × Y)} (hΩ : IsOpen Ω) (hRΩ : R ⊆ Ω) :
    ∃ U N : Relation X Y, IsOpen U ∧ IsClosed N ∧ R ⊆ U ∧ U ⊆ N ∧
      N ⊆ Ω ∧ ∀ y, diam (rightFiber N y) < ε := by
  let W : Set ((X × Y) × (X × Y)) :=
    {z | z.1.2 ≠ z.2.2 ∨ dist z.1.1 z.2.1 < ε}
  have hW : IsOpen W :=
    (isOpen_ne_fun (continuous_snd.comp continuous_fst)
      (continuous_snd.comp continuous_snd)).union
        (isOpen_lt ((continuous_fst.comp continuous_fst).dist
          (continuous_fst.comp continuous_snd)) continuous_const)
  have hRW : R ×ˢ R ⊆ W := by
    rintro ⟨⟨x, y⟩, ⟨x', y'⟩⟩ ⟨hx, hx'⟩
    by_cases heq : y = y'
    · subst y'
      have hcompact : IsCompact (rightFiber R y) :=
        (hR.preimage (continuous_id.prodMk continuous_const)).isCompact
      exact Or.inr ((dist_le_diam_of_mem hcompact.isBounded hx hx').trans_lt (hdiam y))
    · exact Or.inl heq
  obtain ⟨U, N, hU, hN, hRU, hUN, hNΩ, hNN⟩ :=
    exists_closed_neighborhood_prod_subset hR hΩ hRΩ hW hRW
  refine ⟨U, N, hU, hN, hRU, hUN, hNΩ, ?_⟩
  intro y
  have hcompact : IsCompact (rightFiber N y) :=
    (hN.preimage (continuous_id.prodMk continuous_const)).isCompact
  apply compact_diam_lt_of_pairwise_dist_lt hcompact hε
  intro x hx x' hx'
  have hpair := hNN (show ((x, y), (x', y)) ∈ N ×ˢ N from ⟨hx, hx'⟩)
  change y ≠ y ∨ dist x x' < ε at hpair
  exact hpair.resolve_left (by simp)

/-- Freedman's closed-neighborhood lemma without an additional enclosing set. -/
theorem exists_closed_neighborhood_rightFiber_diam_lt
    {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y]
    {R : Relation X Y} (hR : IsClosed R) {ε : ℝ} (hε : 0 < ε)
    (hdiam : ∀ y, diam (rightFiber R y) < ε) :
    ∃ U N : Relation X Y, IsOpen U ∧ IsClosed N ∧ R ⊆ U ∧ U ⊆ N ∧
      ∀ y, diam (rightFiber N y) < ε := by
  obtain ⟨U, N, hU, hN, hRU, hUN, _, hdiamN⟩ :=
    exists_closed_neighborhood_rightFiber_diam_lt_within hR hε hdiam
      isOpen_univ (subset_univ _)
  exact ⟨U, N, hU, hN, hRU, hUN, hdiamN⟩

/-- The coordinate-reversed form of the same closed-neighborhood construction. -/
theorem exists_closed_neighborhood_leftFiber_diam_lt_within
    {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y]
    {R : Relation X Y} (hR : IsClosed R) {ε : ℝ} (hε : 0 < ε)
    (hdiam : ∀ x, diam (leftFiber R x) < ε)
    {Ω : Set (X × Y)} (hΩ : IsOpen Ω) (hRΩ : R ⊆ Ω) :
    ∃ U N : Relation X Y, IsOpen U ∧ IsClosed N ∧ R ⊆ U ∧ U ⊆ N ∧
      N ⊆ Ω ∧ ∀ x, diam (leftFiber N x) < ε := by
  let R' : Relation Y X := Prod.swap ⁻¹' R
  let Ω' : Set (Y × X) := Prod.swap ⁻¹' Ω
  have hR' : IsClosed R' := hR.preimage continuous_swap
  have hΩ' : IsOpen Ω' := hΩ.preimage continuous_swap
  have hsub : R' ⊆ Ω' := preimage_mono hRΩ
  have hdiam' : ∀ x, diam (rightFiber R' x) < ε := hdiam
  obtain ⟨U, N, hU, hN, hRU, hUN, hNΩ, hdiamN⟩ :=
    exists_closed_neighborhood_rightFiber_diam_lt_within hR' hε hdiam' hΩ' hsub
  refine ⟨Prod.swap ⁻¹' U, Prod.swap ⁻¹' N, hU.preimage continuous_swap,
    hN.preimage continuous_swap, ?_, preimage_mono hUN, ?_, ?_⟩
  · rintro ⟨x, y⟩ hxy
    exact hRU hxy
  · rintro ⟨x, y⟩ hxy
    exact hNΩ hxy
  · exact hdiamN

end Poincare4D
