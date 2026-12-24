import Submission.P4D.Port436
import Submission.P4D.SeparatedTraceSSet
import Submission.P4D.OneHandleTraces

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual original index-one attaching trace: the geometrically proved two
closed disks of DS042, assembled with the original uniform regular germs.
This retains `LashofHandleContract.attaching` literally in all input/output
types. This is a spatial assembly theorem, not full relative handle comparison. -/
noncomputable section
open CategoryTheory Set Poincare4D
open LashofHandleContract LashofRegularGermSSet
open DS042OneHandleTrace

namespace LashofOneHandleTraceAssembly

theorem negative_subset_attaching : negativeTrace ⊆ attaching := by
  intro x hx
  rw [← traces_union]
  exact Or.inl hx

theorem positive_subset_attaching : positiveTrace ⊆ attaching := by
  intro x hx
  rw [← traces_union]
  exact Or.inr hx

variable {Q : Type*} [TopologicalSpace Q] {K : SSet}

/-- Two arbitrary original simplicial regular families, one on each actual
attaching disk, determine a unique family on the whole original attaching set. -/
theorem exists_unique_original_attaching_map
    (f : K ⟶ regular Euclidean4 Q negativeTrace)
    (g : K ⟶ regular Euclidean4 Q positiveTrace) :
    ∃! G : K ⟶ regular Euclidean4 Q attaching,
      G ≫ restriction negative_subset_attaching = f ∧
      G ≫ restriction positive_subset_attaching = g :=
  LashofSeparatedTraceSSet.exists_unique_cover_map
    negative_closed positive_closed traces_disjoint
    negative_subset_attaching positive_subset_attaching traces_union f g

/-- Preserve the entire original attaching trace: assemble both prescribed
component homotopies, retaining their full maps and the original endpoints. -/
theorem exists_original_attaching_homotopy
    (F0 F1 : K ⟶ regular Euclidean4 Q attaching)
    (HN : SSet.Homotopy (F0 ≫ restriction negative_subset_attaching)
      (F1 ≫ restriction negative_subset_attaching))
    (HP : SSet.Homotopy (F0 ≫ restriction positive_subset_attaching)
      (F1 ≫ restriction positive_subset_attaching)) :
    ∃ H : SSet.Homotopy F0 F1,
      H.h ≫ restriction negative_subset_attaching = HN.h ∧
      H.h ≫ restriction positive_subset_attaching = HP.h :=
  LashofSeparatedTraceSSet.exists_cover_homotopy
    negative_closed positive_closed traces_disjoint
    negative_subset_attaching positive_subset_attaching traces_union F0 F1 HN HP

end LashofOneHandleTraceAssembly
#print axioms LashofOneHandleTraceAssembly.negative_subset_attaching
#print axioms LashofOneHandleTraceAssembly.positive_subset_attaching
#print axioms LashofOneHandleTraceAssembly.exists_unique_original_attaching_map
#print axioms LashofOneHandleTraceAssembly.exists_original_attaching_homotopy
