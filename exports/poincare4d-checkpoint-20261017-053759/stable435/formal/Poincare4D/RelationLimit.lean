import Poincare4D.RelationDefs
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
The closed-relation limit step used in sphere shrinking: shrinking both kinds
of fibers in a nested sequence of closed relations produces a homeomorphism.
Continuity and the inverse map are conclusions, rather than hypotheses.
-/

namespace Poincare4D

open Set Metric Filter

theorem exists_unique_homeomorph_of_closed_biunique_relation
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (R : Relation X Y) (hclosed : IsClosed R)
    (hleft : ∀ x, ∃! y, (x, y) ∈ R)
    (hright : ∀ y, ∃! x, (x, y) ∈ R) :
    ∃! e : X ≃ₜ Y, ∀ x y, (x, y) ∈ R ↔ e x = y := by
  classical
  let f : X → Y := fun x => Classical.choose (hleft x)
  have hf (x : X) : (x, f x) ∈ R := (Classical.choose_spec (hleft x)).1
  have hfun (x : X) (y : Y) (hxy : (x, y) ∈ R) : f x = y :=
    ((Classical.choose_spec (hleft x)).2 y hxy).symm
  have hinj : Function.Injective f := by
    intro x x' heq
    have hxr : (x', f x) ∈ R := heq.symm ▸ hf x'
    obtain ⟨a, ha, huniq⟩ := hright (f x)
    exact (huniq x (hf x)).trans (huniq x' hxr).symm
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨x, hx, _⟩ := hright y
    exact ⟨x, hfun x y hx⟩
  have hgraph : f.graph = R := by
    ext ⟨x, y⟩
    change f x = y ↔ (x, y) ∈ R
    constructor
    · rintro rfl
      exact hf x
    · exact hfun x y
  have hcont : Continuous f := continuous_of_isClosed_graph (hgraph ▸ hclosed)
  let e : X ≃ₜ Y :=
    (Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed
      hcont hcont.isClosedMap
  have he : ∀ x y, (x, y) ∈ R ↔ e x = y := by
    intro x y
    change (x, y) ∈ R ↔ f x = y
    exact ⟨hfun x y, fun h => h ▸ hf x⟩
  refine ⟨e, he, ?_⟩
  intro e' he'
  apply Homeomorph.ext
  intro x
  exact ((he' x (e x)).mp ((he x (e x)).mpr rfl))

private theorem eq_of_dist_le_one_div_nat_add_one
    {X : Type*} [MetricSpace X] {x y : X}
    (h : ∀ n : ℕ, dist x y ≤ 1 / ((n : ℝ) + 1)) : x = y := by
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  exact ge_of_tendsto (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    (Filter.Eventually.of_forall h)

theorem exists_unique_homeomorph_of_shrinking_relations
    {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y]
    (R : ℕ → Relation X Y) (hclosed : ∀ n, IsClosed (R n))
    (hnested : ∀ n, R (n + 1) ⊆ R n)
    (hleft : ∀ n x, (leftFiber (R n) x).Nonempty)
    (hright : ∀ n y, (rightFiber (R n) y).Nonempty)
    (hdiamLeft : ∀ n x, diam (leftFiber (R n) x) ≤ 1 / ((n : ℝ) + 1))
    (hdiamRight : ∀ n y, diam (rightFiber (R n) y) ≤ 1 / ((n : ℝ) + 1)) :
    ∃! e : X ≃ₜ Y, ∀ x y, (x, y) ∈ (⋂ n, R n) ↔ e x = y := by
  have hleftClosed (n : ℕ) (x : X) : IsClosed (leftFiber (R n) x) :=
    (hclosed n).preimage (continuous_const.prodMk continuous_id)
  have hrightClosed (n : ℕ) (y : Y) : IsClosed (rightFiber (R n) y) :=
    (hclosed n).preimage (continuous_id.prodMk continuous_const)
  apply exists_unique_homeomorph_of_closed_biunique_relation
    (⋂ n, R n) (isClosed_iInter hclosed)
  · intro x
    obtain ⟨y, hy⟩ :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        (fun n => leftFiber (R n) x)
        (fun n z hz => hnested n hz) (fun n => hleft n x)
        (hleftClosed 0 x).isCompact (fun n => hleftClosed n x)
    refine ⟨y, ?_, ?_⟩
    · exact mem_iInter.mpr (fun n => mem_iInter.mp hy n)
    · intro y' hy'
      apply eq_of_dist_le_one_div_nat_add_one
      intro n
      exact (dist_le_diam_of_mem (hleftClosed n x).isCompact.isBounded
        (mem_iInter.mp hy' n) (mem_iInter.mp hy n)).trans (hdiamLeft n x)
  · intro y
    obtain ⟨x, hx⟩ :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        (fun n => rightFiber (R n) y)
        (fun n z hz => hnested n hz) (fun n => hright n y)
        (hrightClosed 0 y).isCompact (fun n => hrightClosed n y)
    refine ⟨x, ?_, ?_⟩
    · exact mem_iInter.mpr (fun n => mem_iInter.mp hx n)
    · intro x' hx'
      apply eq_of_dist_le_one_div_nat_add_one
      intro n
      exact (dist_le_diam_of_mem (hrightClosed n y).isCompact.isBounded
        (mem_iInter.mp hx' n) (mem_iInter.mp hx n)).trans (hdiamRight n y)

/-- The same limit theorem with pairwise distance bounds, convenient for
closed-relation neighborhood estimates. -/
theorem exists_unique_homeomorph_of_shrinking_relations_dist
    {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y]
    (R : ℕ → Relation X Y) (hclosed : ∀ n, IsClosed (R n))
    (hnested : ∀ n, R (n + 1) ⊆ R n)
    (hleft : ∀ n x, (leftFiber (R n) x).Nonempty)
    (hright : ∀ n y, (rightFiber (R n) y).Nonempty)
    (hsmallLeft : ∀ n x y y', (x, y) ∈ R n → (x, y') ∈ R n →
      dist y y' ≤ 1 / ((n : ℝ) + 1))
    (hsmallRight : ∀ n y x x', (x, y) ∈ R n → (x', y) ∈ R n →
      dist x x' ≤ 1 / ((n : ℝ) + 1)) :
    ∃! e : X ≃ₜ Y, ∀ x y, (x, y) ∈ (⋂ n, R n) ↔ e x = y := by
  have hnonneg (n : ℕ) : 0 ≤ 1 / ((n : ℝ) + 1) :=
    div_nonneg zero_le_one (add_nonneg (Nat.cast_nonneg n) zero_le_one)
  apply exists_unique_homeomorph_of_shrinking_relations R hclosed hnested hleft hright
  · intro n x
    exact diam_le_of_forall_dist_le (hnonneg n)
      (fun y hy y' hy' => hsmallLeft n x y y' hy hy')
  · intro n y
    exact diam_le_of_forall_dist_le (hnonneg n)
      (fun x hx x' hx' => hsmallRight n y x x' hx hx')

end Poincare4D
