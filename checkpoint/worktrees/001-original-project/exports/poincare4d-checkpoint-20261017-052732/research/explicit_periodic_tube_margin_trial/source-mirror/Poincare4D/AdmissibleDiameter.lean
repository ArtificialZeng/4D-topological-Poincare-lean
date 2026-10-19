import Poincare4D.AdmissibleDiagram

/-!
The final diameter test for admissible diagrams. Large source fibers over
common singular values already give singleton relation fibers by the actual
common-part homeomorphism. Only the left-only singular part must be removed
from a positive-scale large-fiber set.
-/

namespace Poincare4D.AdmissibleDiagram

open Set Metric

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

/-- The exact common graph supplies an actual singleton right fiber. -/
theorem rightFiber_eq_singleton_of_common (d : AdmissibleDiagram X Y Z)
    {y : Y} (hy : d.s y ∈ SingularValues d.r ∩ SingularValues d.s) :
    ∃ x, rightFiber d.relation y = {x} := by
  let cy : d.s ⁻¹' (SingularValues d.r ∩ SingularValues d.s) := ⟨y, hy⟩
  let cx := d.commonHomeomorph.symm cy
  refine ⟨cx.1, Set.ext fun x => ?_⟩
  constructor
  · intro hxy
    have hxC : d.r x ∈ SingularValues d.r ∩ SingularValues d.s :=
      (d.relation_base (x, y) hxy).symm ▸ hy
    let xC : d.r ⁻¹' (SingularValues d.r ∩ SingularValues d.s) := ⟨x, hxC⟩
    have heq : d.commonHomeomorph xC = cy :=
      Subtype.ext ((d.common_graph xC cy).mp hxy)
    have hx : xC = cx := by
      apply d.commonHomeomorph.injective
      rw [heq, d.commonHomeomorph.apply_symm_apply]
    exact congrArg Subtype.val hx
  · intro hx
    have hx' : x = cx.1 := hx
    subst x
    exact (d.common_graph cx cy).mpr
      (congrArg Subtype.val (d.commonHomeomorph.apply_symm_apply cy))

/-- Removing large values from the left-only part controls every relation
fiber. It does not require large source fibers in the common part to shrink. -/
theorem rightFiber_diam_lt_of_large_leftPart_empty (d : AdmissibleDiagram X Y Z)
    {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε)
    (hlarge : Disjoint (LargeFiberValues d.r δ)
      (SingularValues d.r \ SingularValues d.s)) :
    ∀ y, diam (rightFiber d.relation y) < ε := by
  intro y
  by_cases hy : d.s y ∈ SingularValues d.r ∩ SingularValues d.s
  · obtain ⟨x, hx⟩ := d.rightFiber_eq_singleton_of_common hy
    simpa only [hx, diam_singleton] using hδ.trans hδε
  · apply (diam_le_of_forall_dist_le hδ.le ?_).trans_lt hδε
    intro x hx x' hx'
    apply le_of_lt
    by_contra hnot
    have hdist : δ ≤ dist x x' := not_lt.mp hnot
    have hL : d.s y ∈ LargeFiberValues d.r δ :=
      ⟨x, x', d.relation_base (x, y) hx, d.relation_base (x', y) hx', hdist⟩
    have hr : d.s y ∈ SingularValues d.r :=
      largeFiberValues_subset_singularValues hδ hL
    have hsnot : d.s y ∉ SingularValues d.s := fun hs => hy ⟨hr, hs⟩
    exact disjoint_left.mp hlarge hL ⟨hr, hsnot⟩

/-- A convenient half-scale version leaves a strict positive margin. -/
theorem rightFiber_diam_lt_of_half_large_leftPart_empty (d : AdmissibleDiagram X Y Z)
    {ε : ℝ} (hε : 0 < ε)
    (hlarge : Disjoint (LargeFiberValues d.r (ε / 2))
      (SingularValues d.r \ SingularValues d.s)) :
    ∀ y, diam (rightFiber d.relation y) < ε :=
  d.rightFiber_diam_lt_of_large_leftPart_empty (half_pos hε) (half_lt_self hε) hlarge

end Poincare4D.AdmissibleDiagram
