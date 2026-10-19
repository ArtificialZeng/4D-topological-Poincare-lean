import RegularGermSSet
import EmptyParameterGerm
import CompatibleFaceFibration
import CompatibleFaceOverlap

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

/-- The existing standard-face geometric producer implies the actual Quillen
fibration property for restriction of original regular-family germs. -/
theorem restriction_fibration_of_standard_faces (hXK : X ⊆ K)
    (hlift : LashofLocalStandardFaces.StandardFaceLifting M Q K X hXK) :
    Fibration (restriction (Q := Q) hXK) := by
  apply SSet.fibration_of_compatible_face_lifting
  intro n i f hf b hbase
  let faces : {j : Fin (n+2) // j ≠ i} → Germ (Face n) M Q K :=
    fun j => yonedaEquiv (f j.val j.property)
  have hcompat : ∀ (a : Fin (n+2)) (j : Fin (n+1))
      (ha : a ≠ i) (hj : a.succAbove j ≠ i),
      reparam (faces ⟨a,ha⟩) (cofaceMap j) =
        reparam (faces ⟨a.succAbove j,hj⟩) (cofaceMap (j.predAbove a)) := by
    intro a j ha hj
    cases n with
    | zero =>
      letI : IsEmpty (DoubleFace 0) := ⟨fun z => by
        have h := z.property.2
        simpa using h⟩
      exact Subsingleton.elim _ _
    | succ n =>
      change (regular M Q K).δ j (yonedaEquiv (f a ha)) =
        (regular M Q K).δ (j.predAbove a) (yonedaEquiv (f (a.succAbove j) hj))
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp]
      exact congrArg yonedaEquiv (hf.δ_comp_face_succAbove a j ha hj)
  have hbase' : ∀ j : {j : Fin (n+2) // j ≠ i},
      LashofLocalGermRestriction.restrict hXK (faces j) =
        reparam (yonedaEquiv b) (cofaceMap j.val) := by
    intro j
    have h := congrArg yonedaEquiv (hbase j.val j.property)
    simpa only [faces, yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp,
      regular_face, restriction_app] using h
  obtain ⟨F,hF,hrestrict⟩ := hlift n i faces hcompat (yonedaEquiv b) hbase'
  refine ⟨yonedaEquiv.symm F, ?_, ?_⟩
  · intro j hj
    apply yonedaEquiv.injective
    simpa only [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
      regular_face] using hF ⟨j,hj⟩
  · apply yonedaEquiv.injective
    simpa only [yonedaEquiv_comp, Equiv.apply_symm_apply, restriction_app] using hrestrict

/-- No filling premise: the existing index-one geometric proof supplies it. -/
theorem index_one_restriction_fibration (Q : Type*) [TopologicalSpace Q] [T2Space Q] :
    Fibration (restriction (Q := Q)
      (X := LashofHandleContract.attaching) (K := LashofHandleContract.handleCore)
      (fun _ hx => ⟨hx.1.le,hx.2⟩)) :=
  restriction_fibration_of_standard_faces _ (LashofLocalStandardFaces.index_one Q)

end LashofRegularGermSSet

#print axioms LashofRegularGermSSet.index_one_restriction_fibration
