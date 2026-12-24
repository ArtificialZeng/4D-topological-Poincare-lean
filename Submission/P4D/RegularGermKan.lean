import Submission.P4D.Port436
import Submission.P4D.RestrictionFibration
import Submission.P4D.CoordinateHornRetraction
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual horn filling for the simplicial set of regular-family spatial
germs. Compatible ordinary faces first give a germ on the whole geometric
horn; the geometric retraction extends it without changing any horn point. -/

noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite
open scoped Simplicial ContinuousMap
open LashofRegularGerms LashofSimplexHornPair LashofHornFaceCoordinates
open LashofHornGermRepresentatives LashofLocalGermRestriction

namespace LashofRegularGermSSet

variable {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q] {X : Set M}

/-- A regular germ on the whole original coordinate horn extends to the
simplex, retaining equality on that whole horn. -/
theorem exists_extension_of_horn_germ (m : ℕ) (i : Fin (m + 2))
    (G : Germ (horn m i) M Q X) :
    ∃ F : Germ (Simplex m) M Q X, reparam F (hornInclusion m i) = G := by
  obtain ⟨r, hr⟩ := exists_horn_retraction m i
  refine ⟨reparam G r, ?_⟩
  rw [reparam_comp]
  have hcomp : r.comp (hornInclusion m i) = ContinuousMap.id (horn m i) := by
    apply ContinuousMap.ext
    intro x
    exact hr x
  rw [hcomp, reparam_id]

/-- Double-face compatibility of actual spatial germs produces a simplex germ
with precisely the original supplied faces. No lifting premise is assumed. -/
theorem exists_simplex_germ_of_double_faces (m : ℕ) (i : Fin (m + 2))
    (f : {j : Fin (m + 2) // j ≠ i} → Germ (Face m) M Q X)
    (hcompat : ∀ (a : Fin (m + 2)) (b : Fin (m + 1))
      (ha : a ≠ i) (hb : a.succAbove b ≠ i),
      reparam (f ⟨a, ha⟩) (cofaceMap b) =
        reparam (f ⟨a.succAbove b, hb⟩) (cofaceMap (b.predAbove a))) :
    ∃ F : Germ (Simplex m) M Q X,
      ∀ j : {j : Fin (m + 2) // j ≠ i}, reparam F (cofaceMap j.val) = f j := by
  obtain ⟨G, hG⟩ := exists_horn_germ_of_double_faces m i f hcompat
  obtain ⟨F, hF⟩ := exists_extension_of_horn_germ m i G
  refine ⟨F, ?_⟩
  intro j
  calc
    reparam F (cofaceMap j.val) =
        reparam (reparam F (hornInclusion m i)) (faceInHorn j.val j.property) :=
      (reparam_comp F (hornInclusion m i) (faceInHorn j.val j.property)).symm
    _ = f j := by rw [hF, hG j]

/-- The actual simplicial set of regular-family germs is Kan for every pair
of topological spaces and every original spatial subset. -/
instance regular_kan (M Q : Type*) [TopologicalSpace M] [TopologicalSpace Q]
    (X : Set M) : SSet.KanComplex (regular M Q X) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  obtain ⟨F, hF⟩ := exists_simplex_germ_of_double_faces n i
    (fun j => SSet.yonedaEquiv (f j.val j.property)) (compatible_face_germs f hf)
  change (regular M Q X) _⦋n + 1⦌ at F
  refine ⟨SSet.yonedaEquiv.symm F, ?_⟩
  intro j hj
  apply SSet.yonedaEquiv.injective
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv.apply_symm_apply]
  exact hF ⟨j, hj⟩

end LashofRegularGermSSet

#print axioms LashofRegularGermSSet.exists_extension_of_horn_germ
#print axioms LashofRegularGermSSet.exists_simplex_germ_of_double_faces
#print axioms LashofRegularGermSSet.regular_kan
