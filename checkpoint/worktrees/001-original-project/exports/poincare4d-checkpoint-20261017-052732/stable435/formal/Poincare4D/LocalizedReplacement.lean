import Poincare4D.LocalReplacement

/-!
Local diameter control for finite cell patching. A single patch need not shrink
the large fibers in other disjoint cells. Its interior estimate is therefore
proved without an assumed global exterior diameter bound. Exact exterior
preservation is already available in `LocalReplacement`.
-/

namespace Poincare4D

open Set Metric Topology

/-- The actual replacement shrinks every right fiber over this cell, regardless
of the size of fibers in other cells that will be patched later. -/
theorem rightFiber_diam_localReplacementRelation_inside_lt
    {X Y Z : Type*} [MetricSpace X] [CompactSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z]
    (r : X → Z) (s : Y → Z) (B B' U : Set Z) (i : Z ≃ₜ Z)
    (j : {x : X // r x ∈ B'} ≃ₜ {y : Y // s y ∈ B})
    {ε : ℝ} (hε : 0 < ε)
    (hUB : U ⊆ interior B) (hiU : ∀ a ∈ U, i a = a) (hiB : i '' B = B')
    (hboundary : ∀ y : {y : Y // s y ∈ B}, s y.1 ∉ interior B →
      r (j.symm y).1 = i (s y.1))
    (hsingle : ∀ x x', r x ∈ U → r x ∉ interior U → r x = r x' → x = x')
    {R : Relation X Y} (hbase : ∀ p ∈ R, r p.1 = s p.2)
    (hannulus : ∀ a ∈ B, a ∉ U → diam (r ⁻¹' {a}) < ε)
    {y : Y} (hy : s y ∈ B) :
    diam (rightFiber (localReplacementRelation r s B B' U i j R) y) < ε := by
  by_cases hnew : localReplacementBase r s B B' i j y ∈ U
  · obtain ⟨x, hx⟩ := rightFiber_localReplacementRelation_singleton
      r s B B' U i j hUB hiU hboundary hsingle hbase hy hnew
    simpa only [hx, diam_singleton] using hε
  · have hsub : rightFiber (localReplacementRelation r s B B' U i j R) y ⊆
        r ⁻¹' {localReplacementBase r s B B' i j y} := by
      intro x hx
      exact localReplacementRelation_base r s B B' U i j hiU hboundary hbase (x, y) hx
    exact (diam_mono hsub isBounded_of_compactSpace).trans_lt
      (hannulus _ (localReplacementBase_mem r s B B' i j hiB hy) hnew)

end Poincare4D
