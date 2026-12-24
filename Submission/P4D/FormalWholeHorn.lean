import Submission.P4D.Port436
import Submission.P4D.FormalGermSSet
import Submission.P4D.CoordinateHornRetraction
import Submission.P4D.EmptyParameterFormalGerm
import Submission.P4D.CompatibleFaceOverlap
import Submission.P4D.LocalGermRestrictionLifting

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Whole-horn extension and the actual categorical-to-geometric overlap
equations for formal germs. No face assembler or Kan conclusion is assumed. -/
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

theorem exists_extension_of_formal_horn_germ (m : ℕ) (i : Fin (m + 2))
    (G : FormalGerm (E := E) (horn m i) M Q X) :
    ∃ F : FormalGerm (E := E) (Simplex m) M Q X,
      reparam F (hornInclusion m i) = G := by
  obtain ⟨r,hr⟩ := exists_horn_retraction m i
  refine ⟨reparam G r,?_⟩
  rw [reparam_comp]
  have hcomp : r.comp (hornInclusion m i) = ContinuousMap.id (horn m i) := by
    apply ContinuousMap.ext
    intro x
    exact hr x
  rw [hcomp,reparam_id]

theorem compatible_formal_face_germs {n : ℕ} {i : Fin (n+2)}
    (f : ∀ (j : Fin (n+2)) (_ : j ≠ i), SSet.stdSimplex.obj ⦋n⦌ ⟶ formal (E := E) M Q X)
    (hf : SSet.horn.IsCompatible f) :
    ∀ (a : Fin (n+2)) (j : Fin (n+1))
      (ha : a ≠ i) (hj : a.succAbove j ≠ i),
      reparam (SSet.yonedaEquiv (f a ha)) (cofaceMap j) =
        reparam (SSet.yonedaEquiv (f (a.succAbove j) hj))
          (cofaceMap (j.predAbove a)) := by
  intro a j ha hj
  cases n with
  | zero =>
    let : IsEmpty (DoubleFace 0) := ⟨fun z => by
      have h := z.property.2
      simp at h⟩
    exact Subsingleton.elim _ _
  | succ n =>
    change (formal (E := E) M Q X).δ j (SSet.yonedaEquiv (f a ha)) =
      (formal (E := E) M Q X).δ (j.predAbove a) (SSet.yonedaEquiv (f (a.succAbove j) hj))
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp,← SSet.stdSimplex.yonedaEquiv_δ_comp]
    exact congrArg SSet.yonedaEquiv (hf.δ_comp_face_succAbove a j ha hj)

end LashofFormalGermSSet

#print axioms LashofFormalGermSSet.exists_extension_of_formal_horn_germ
#print axioms LashofFormalGermSSet.compatible_formal_face_germs
