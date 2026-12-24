import Submission.P4D.Port436
import Submission.P4D.RegularGermSSet
import Submission.P4D.EmptyParameterGerm
import Submission.P4D.CompatibleFaceFibration
import Submission.P4D.CompatibleFaceOverlap

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual Kan fibrations for the four original local handle pairs. We consume
the existing geometric standard-face lift on the literal germ quotient; no
fibration or desired extension is added to the local endpoint hypotheses. -/

noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite HomotopicalAlgebra SSet
open scoped Simplicial ContinuousMap
open SSet.modelCategoryQuillen
open LashofRegularGerms LashofHornFaceCoordinates LashofHornGermRepresentatives

namespace LashofRegularGermSSet

variable {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q]
  {X K : Set M}

/-- Actual categorical horn faces give the original coordinate-face germ
compatibility, including the empty double face in dimension one. -/
theorem compatible_face_germs {n : ℕ} {i : Fin (n+2)}
    (f : ∀ (j : Fin (n+2)) (_ : j ≠ i), Δ[n] ⟶ regular M Q K)
    (hf : horn.IsCompatible f) :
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
    change (regular M Q K).δ j (yonedaEquiv (f a ha)) =
      (regular M Q K).δ (j.predAbove a) (yonedaEquiv (f (a.succAbove j) hj))
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp]
    exact congrArg yonedaEquiv (hf.δ_comp_face_succAbove a j ha hj)

/-- The existing standard-face geometric producer implies the actual Quillen
fibration property for restriction of original regular-family germs. -/
theorem restriction_fibration_of_standard_faces (hXK : X ⊆ K)
    (hlift : LashofLocalStandardFaces.StandardFaceLifting M Q K X hXK) :
    Fibration (restriction (Q := Q) hXK) := by
  apply SSet.fibration_of_compatible_face_lifting
  intro n i f hf b hbase
  let faces : {j : Fin (n+2) // j ≠ i} → Germ (Face n) M Q K :=
    fun j => yonedaEquiv (f j.val j.property)
  have hbase' : ∀ j : {j : Fin (n+2) // j ≠ i},
      LashofLocalGermRestriction.restrict hXK (faces j) =
        reparam (yonedaEquiv b) (cofaceMap j.val) := by
    intro j
    have h := congrArg yonedaEquiv (hbase j.val j.property)
    rw [stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_comp] at h
    exact h
  obtain ⟨F,hF,hrestrict⟩ := hlift n i faces (compatible_face_germs f hf) (yonedaEquiv b) hbase'
  change (regular M Q K) _⦋n+1⦌ at F
  refine ⟨yonedaEquiv.symm F, ?_, ?_⟩
  · intro j hj
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv.apply_symm_apply]
    exact hF ⟨j,hj⟩
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv.apply_symm_apply]
    exact hrestrict

/-- No filling premise: the existing index-one geometric proof supplies it. -/
theorem index_one_restriction_fibration (Q : Type*) [TopologicalSpace Q] [T2Space Q] :
    Fibration (restriction (Q := Q)
      (X := LashofHandleContract.attaching) (K := LashofHandleContract.handleCore)
      (fun _ hx => ⟨hx.1.le,hx.2⟩)) :=
  restriction_fibration_of_standard_faces _ (LashofLocalStandardFaces.index_one Q)

theorem index_zero_restriction_fibration (Q : Type*) [TopologicalSpace Q] :
    Fibration (restriction (Q := Q)
      (X := LashofZeroHandle.attaching) (K := LashofZeroHandle.core)
      (fun _ hx => ⟨hx.1.le,hx.2⟩)) :=
  restriction_fibration_of_standard_faces _ (LashofLocalStandardFaces.index_zero Q)

theorem index_two_restriction_fibration (Q : Type*) [TopologicalSpace Q] [T2Space Q] :
    Fibration (restriction (Q := Q)
      (X := LashofTwoHandleGeometry.attaching) (K := LashofTwoHandleGeometry.core)
      (fun _ hx => ⟨hx.1.le,hx.2⟩)) :=
  restriction_fibration_of_standard_faces _ (LashofLocalStandardFaces.index_two Q)

theorem index_three_restriction_fibration (Q : Type*) [TopologicalSpace Q] [T2Space Q] :
    Fibration (restriction (Q := Q)
      (X := LashofThreeHandleGeometry.attaching) (K := LashofThreeHandleGeometry.core)
      (fun _ hx => ⟨hx.1.le,hx.2⟩)) :=
  restriction_fibration_of_standard_faces _ (LashofLocalStandardFaces.index_three Q)

end LashofRegularGermSSet

#print axioms LashofRegularGermSSet.index_one_restriction_fibration
#print axioms LashofRegularGermSSet.index_zero_restriction_fibration
#print axioms LashofRegularGermSSet.index_two_restriction_fibration
#print axioms LashofRegularGermSSet.index_three_restriction_fibration
