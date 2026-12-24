import Submission.P4D.Port436
import Submission.P4D.FormalGermKan
import Submission.P4D.FormalHornExt
import Submission.P4D.FormalHornRestriction
import Submission.P4D.CompatibleFaceFibration

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The formal-germ restriction is a genuine Quillen Kan fibration over a
closed spatial subset. Both the whole-horn data and its compatibility are
derived from the supplied ordinary faces; no desired lift is assumed. -/
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite HomotopicalAlgebra SSet
open scoped Simplicial ContinuousMap
open SSet.modelCategoryQuillen
open LashofFormalSpatialGerms LashofSimplexHornPair LashofHornFaceCoordinates
open LashofHornGermRepresentatives
open LashofLocalGermRestriction (hornInclusion)

namespace LashofFormalGermSSet

variable {E M Q : Type*} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace M] [TopologicalSpace Q]
  [ChartedSpace E M] [ChartedSpace E Q] [TopologicalSpace.MetrizableSpace M]
  {X K : Set M}

/-- The original formal restriction is a fibration; K may be arbitrary.
Only X closed and the original topology of M metrizable are required. -/
theorem formal_restriction_fibration (hXK : X ⊆ K) (hXclosed : IsClosed X) :
    Fibration (restriction (E := E) (Q := Q) hXK) := by
  apply SSet.fibration_of_compatible_face_lifting
  intro n i f hf b hbase
  let faces : {j : Fin (n+2) // j ≠ i} → FormalGerm (E := E) (Face n) M Q K :=
    fun j => yonedaEquiv (f j.val j.property)
  let b₀ : FormalGerm (E := E) (Simplex n) M Q X := yonedaEquiv b
  have hbase' : ∀ j : {j : Fin (n+2) // j ≠ i},
      LashofFormalSpatialGerms.restrict hXK (faces j) =
        reparam b₀ (cofaceMap j.val) := by
    intro j
    have h := congrArg yonedaEquiv (hbase j.val j.property)
    rw [stdSimplex.yonedaEquiv_δ_comp,yonedaEquiv_comp] at h
    exact h
  obtain ⟨G,hG⟩ := LashofFormalHornGermRepresentatives.exists_horn_germ_of_double_faces n i
    faces (compatible_formal_face_germs f hf)
  have hcompat : LashofFormalSpatialGerms.restrict hXK G =
      reparam b₀ (hornInclusion n i) := by
    apply formal_horn_ext n i
    intro j
    rw [← restrict_reparam,hG j,reparam_comp]
    exact hbase' j
  obtain ⟨F,hFG,hFb⟩ := LashofFormalHornRestriction.exists_horn_extension n i
    hXK hXclosed G b₀ hcompat
  change (formal (E := E) M Q K) _⦋n+1⦌ at F
  refine ⟨yonedaEquiv.symm F,?_,?_⟩
  · intro j hj
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp,SSet.yonedaEquiv.apply_symm_apply]
    change reparam F (cofaceMap j) = faces ⟨j,hj⟩
    calc
      reparam F (cofaceMap j) =
          reparam (reparam F (hornInclusion n i)) (faceInHorn j hj) :=
        (reparam_comp F (hornInclusion n i) (faceInHorn j hj)).symm
      _ = faces ⟨j,hj⟩ := by rw [hFG,hG ⟨j,hj⟩]
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp,SSet.yonedaEquiv.apply_symm_apply]
    exact hFb

end LashofFormalGermSSet

#print axioms LashofFormalGermSSet.formal_restriction_fibration
