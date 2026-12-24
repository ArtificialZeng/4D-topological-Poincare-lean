import Submission.P4D.Port436
import Submission.P4D.FormalWholeHorn
import Submission.P4D.FormalHornGermRepresentatives
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Kan filling for the actual formal spatial germ simplicial set. The
whole-horn representative is produced from ordinary double-face equality. -/
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite
open scoped Simplicial ContinuousMap
open LashofFormalSpatialGerms LashofSimplexHornPair LashofHornFaceCoordinates
open LashofHornGermRepresentatives
open LashofLocalGermRestriction (hornInclusion)

namespace LashofFormalGermSSet

variable {E M Q : Type*} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace M] [TopologicalSpace Q]
  [ChartedSpace E M] [ChartedSpace E Q] {X : Set M}

theorem exists_simplex_formal_germ_of_double_faces (m : ℕ) (i : Fin (m+2))
    (f : {j : Fin (m+2) // j ≠ i} → FormalGerm (E := E) (Face m) M Q X)
    (hcompat : ∀ (a : Fin (m+2)) (b : Fin (m+1))
      (ha : a ≠ i) (hb : a.succAbove b ≠ i),
      reparam (f ⟨a,ha⟩) (cofaceMap b) =
        reparam (f ⟨a.succAbove b,hb⟩) (cofaceMap (b.predAbove a))) :
    ∃ F : FormalGerm (E := E) (Simplex m) M Q X,
      ∀ j : {j : Fin (m+2) // j ≠ i}, reparam F (cofaceMap j.val) = f j := by
  obtain ⟨G,hG⟩ := LashofFormalHornGermRepresentatives.exists_horn_germ_of_double_faces m i f hcompat
  obtain ⟨F,hF⟩ := exists_extension_of_formal_horn_germ m i G
  refine ⟨F,?_⟩
  intro j
  calc
    reparam F (cofaceMap j.val) =
        reparam (reparam F (hornInclusion m i)) (faceInHorn j.val j.property) :=
      (reparam_comp F (hornInclusion m i) (faceInHorn j.val j.property)).symm
    _ = f j := by rw [hF,hG j]

/-- No horn filling, realization, C or extension hypothesis remains. -/
instance formal_kan (M Q : Type*) [TopologicalSpace M] [TopologicalSpace Q]
    [ChartedSpace E M] [ChartedSpace E Q] (X : Set M) :
    SSet.KanComplex (formal (E := E) M Q X) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  obtain ⟨F,hF⟩ := exists_simplex_formal_germ_of_double_faces n i
    (fun j => SSet.yonedaEquiv (f j.val j.property)) (compatible_formal_face_germs f hf)
  change (formal (E := E) M Q X) _⦋n+1⦌ at F
  refine ⟨SSet.yonedaEquiv.symm F,?_⟩
  intro j hj
  apply SSet.yonedaEquiv.injective
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp,SSet.yonedaEquiv.apply_symm_apply]
  exact hF ⟨j,hj⟩

end LashofFormalGermSSet

#print axioms LashofFormalGermSSet.exists_simplex_formal_germ_of_double_faces
#print axioms LashofFormalGermSSet.formal_kan
