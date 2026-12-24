import Submission.P4D.Port436
import Submission.P4D.FormalParameterDescent
import Submission.P4D.FormalWholeHorn

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open LashofFormalSpatialGerms LashofSimplexHornPair LashofHornFaceCoordinates

namespace LashofFormalGermSSet

variable {E M Q : Type*} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace M] [TopologicalSpace Q]
  [ChartedSpace E M] [ChartedSpace E Q] {X : Set M}

/-- The actual whole-horn germ is determined by its ordinary faces. -/
theorem formal_horn_ext (m : ℕ) (i : Fin (m+2))
    (F G : FormalGerm (E := E) (horn m i) M Q X)
    (h : ∀ j : {j : Fin (m+2) // j ≠ i},
      reparam F (faceInHorn j.val j.property) =
        reparam G (faceInHorn j.val j.property)) : F = G := by
  apply LashofFormalParameterDescent.eq_of_finite_closed_cover
    (fun j : {j : Fin (m+2) // j ≠ i} => faceCarrier m i j.val)
    (fun j => isClosed_faceCarrier m i j.val)
    (iUnion_eq_univ_iff.mpr (faceCarrier_cover m i)) F G
  intro j
  let e := faceHomeomorph m i j.val j.property
  let a : C(faceCarrier m i j.val, Face m) := ⟨e.symm,e.symm.continuous⟩
  have he : (faceInHorn j.val j.property).comp a =
      (⟨Subtype.val,continuous_subtype_val⟩ : C(faceCarrier m i j.val,horn m i)) := by
    apply ContinuousMap.ext
    intro x
    exact congrArg Subtype.val (e.apply_symm_apply x)
  rw [← he,← reparam_comp,← reparam_comp,h j]

end LashofFormalGermSSet

#print axioms LashofFormalGermSSet.formal_horn_ext
