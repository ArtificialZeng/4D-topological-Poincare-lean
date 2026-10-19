import Poincare4D.AdmissibleDiagram

/-!
The compact large-value set and the actual open rectangle cover needed to
choose finitely many local shrinking cells. All properties are derived from
the primitive admissible diagram.
-/

namespace Poincare4D.AdmissibleDiagram

open Set Metric Topology LocalReplacementAdmissibility

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

theorem singular_r_eq_left_union_common (d : AdmissibleDiagram X Y Z) :
    SingularValues d.r = (SingularValues d.r \ SingularValues d.s) ∪
      (SingularValues d.r ∩ SingularValues d.s) := by
  ext a
  simp only [mem_sdiff, mem_inter_iff, mem_union]
  tauto

theorem singular_s_eq_right_union_common (d : AdmissibleDiagram X Y Z) :
    SingularValues d.s = (SingularValues d.s \ SingularValues d.r) ∪
      (SingularValues d.r ∩ SingularValues d.s) := by
  ext a
  simp only [mem_sdiff, mem_inter_iff, mem_union]
  tauto

/-- The source singular set has the three primitive regularity properties. -/
theorem singular_r_regular (d : AdmissibleDiagram X Y Z) :
    RegularPart (SingularValues d.r) := by
  rw [d.singular_r_eq_left_union_common]
  exact d.left_regular.union d.common_regular d.left_common_separated

/-- The full singular union inherits regularity using the actual mutual
separation of its three parts. -/
theorem singular_union_regular (d : AdmissibleDiagram X Y Z) :
    RegularPart (SingularValues d.r ∪ SingularValues d.s) := by
  have heq : SingularValues d.r ∪ SingularValues d.s =
      ((SingularValues d.r \ SingularValues d.s) ∪
        (SingularValues d.s \ SingularValues d.r)) ∪
          (SingularValues d.r ∩ SingularValues d.s) := by
    ext a
    simp only [mem_sdiff, mem_inter_iff, mem_union]
    tauto
  rw [heq]
  exact (d.left_regular.union d.right_regular d.left_right_separated).union
    d.common_regular (d.left_common_separated.union_left d.right_common_separated)

/-- A left-only singular value is outside the closure of every target singular
value, not merely outside the target singular set itself. -/
theorem leftPart_disjoint_closure_singular_s (d : AdmissibleDiagram X Y Z) :
    Disjoint (SingularValues d.r \ SingularValues d.s) (closure (SingularValues d.s)) := by
  have hclosure : closure (SingularValues d.s) =
      closure (SingularValues d.s \ SingularValues d.r) ∪
        closure (SingularValues d.r ∩ SingularValues d.s) := by
    exact (congrArg closure d.singular_s_eq_right_union_common).trans closure_union
  rw [hclosure]
  exact disjoint_union_right.mpr
    ⟨d.left_right_separated.2, d.left_common_separated.2⟩

/-- The large values in the left-only part form the actual compact set that
must be covered and removed at one positive scale. -/
theorem isCompact_large_leftPart (d : AdmissibleDiagram X Y Z)
    {δ : ℝ} (hδ : 0 < δ) :
    IsCompact (LargeFiberValues d.r δ ∩ (SingularValues d.r \ SingularValues d.s)) := by
  let : CompactSpace X := d.sourceSphere.symm.compactSpace
  apply isCompact_largeFiberValues_inter_of_separated d.r_continuous hδ
    (A := SingularValues d.r \ SingularValues d.s)
    (C := SingularValues d.r ∩ SingularValues d.s)
  · rw [← d.singular_r_eq_left_union_common]
  · exact d.left_common_separated.1

/-- An actual open cover for the cell-selection step: its rectangles lie in
the prescribed open relation neighborhood and the whole base region is regular
for `s`. A sufficiently fine flat-cell refinement will preserve both facts. -/
theorem exists_open_rectangle_at_leftPart (d : AdmissibleDiagram X Y Z)
    {N : Relation X Y} (hN : IsOpen N) (hRN : d.relation ⊆ N)
    {a : Z} (ha : a ∈ SingularValues d.r \ SingularValues d.s) :
    ∃ V : Set Z, IsOpen V ∧ a ∈ V ∧ V ⊆ (closure (SingularValues d.s))ᶜ ∧
      (d.r ⁻¹' V) ×ˢ (d.s ⁻¹' V) ⊆ N := by
  let : CompactSpace X := d.sourceSphere.symm.compactSpace
  let : CompactSpace Y := d.targetSphere.symm.compactSpace
  obtain ⟨W, hW, haW, hrect⟩ :=
    exists_open_fiber_rectangle_of_not_mem_singularValues
      d.r_continuous d.s_continuous d.relation_base d.relation_left_full hN hRN ha.2
  have hanot : a ∉ closure (SingularValues d.s) :=
    disjoint_left.mp d.leftPart_disjoint_closure_singular_s ha
  refine ⟨W ∩ (closure (SingularValues d.s))ᶜ,
    hW.inter isClosed_closure.isOpen_compl, ⟨haW, hanot⟩,
    inter_subset_right, ?_⟩
  exact fun p hp => hrect ⟨hp.1.1, hp.2.1⟩

end Poincare4D.AdmissibleDiagram
