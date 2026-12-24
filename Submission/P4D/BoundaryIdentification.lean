import Submission.P4D.Port436
import Submission.P4D.BoundaryHomotopy
import Submission.P4D.CompatibleFaceOverlap
import Submission.P4D.EmptyParameterGerm

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! DS039 working template: exact original boundary/Yoneda identification.
First three identification proofs by Codex. DS039 bounded worker stopped without a proof edit; root delegated completion to Codex in this isolated scope. -/
noncomputable section
open CategoryTheory Opposite
open scoped Simplicial ContinuousMap
open LashofRegularGerms LashofRegularGermSSet
open LashofRegularBoundaryPasting LashofBoundaryParameters
open LashofBoundaryCylinder

namespace LashofBoundaryIdentification
variable {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q]
  {K : Set M} {m : ℕ}

theorem yonedaEquiv_face_boundaryMap (F : Germ (Boundary m) M Q K)
    (j : Fin (m + 2)) :
    SSet.yonedaEquiv (SSet.boundary.ι j ≫ boundaryMap F) =
      reparam F (faceInBoundary j) := by
  rw [SSet.yonedaEquiv_comp]
  change reparam F (boundaryParameter (SSet.yonedaEquiv (SSet.boundary.ι j))) = _
  congr 1

theorem boundaryMap_of_faces (F : Germ (Boundary m) M Q K)
    (f : (SSet.boundary (m + 1) : SSet) ⟶ regular M Q K)
    (hf : ∀ j : Fin (m + 2), reparam F (faceInBoundary j) =
      SSet.yonedaEquiv (SSet.boundary.ι j ≫ f)) :
    boundaryMap F = f := by
  apply SSet.boundary.hom_ext
  intro j
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_face_boundaryMap]
  exact hf j

theorem boundaryMap_reparam_inclusion
    (G : Germ (LashofSimplexHornPair.Simplex m) M Q K) :
    boundaryMap (reparam G (boundaryInclusion m)) =
      (SSet.boundary (m + 1)).ι ≫ SSet.yonedaEquiv.symm G := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.ext_apply
  intro θ
  change reparam (reparam G (boundaryInclusion m)) (boundaryParameter θ) =
    reparam G (parameterMap (SSet.stdSimplex.objEquiv θ.val))
  rw [reparam_comp]
  rfl

/-- Extract actual compatible double-face germs from the ORIGINAL
arbitrary boundary morphism. No compatibility assumption may be added. -/
theorem original_boundary_faces_compatible
    (f : (SSet.boundary (m + 1) : SSet) ⟶ regular M Q K)
    (a : Fin (m + 2)) (b : Fin (m + 1)) :
    reparam (SSet.yonedaEquiv (SSet.boundary.ι a ≫ f))
        (LashofHornGermRepresentatives.cofaceMap b) =
      reparam (SSet.yonedaEquiv (SSet.boundary.ι (a.succAbove b) ≫ f))
        (LashofHornGermRepresentatives.cofaceMap (b.predAbove a)) := by
  cases m with
  | zero =>
    let : IsEmpty (LashofHornFaceCoordinates.DoubleFace 0) := ⟨fun z => by
      have h := z.property.2
      simp at h⟩
    exact Subsingleton.elim _ _
  | succ n =>
    change (regular M Q K).δ b (SSet.yonedaEquiv (SSet.boundary.ι a ≫ f)) =
      (regular M Q K).δ (b.predAbove a)
        (SSet.yonedaEquiv (SSet.boundary.ι (a.succAbove b) ≫ f))
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp]
    apply congrArg SSet.yonedaEquiv
    have hfaces : SSet.stdSimplex.δ b ≫ SSet.boundary.ι a =
        SSet.stdSimplex.δ (b.predAbove a) ≫ SSet.boundary.ι (a.succAbove b) := by
      rw [← cancel_mono (SSet.boundary (n+2)).ι, Category.assoc, Category.assoc,
        SSet.boundary.ι_ι, SSet.boundary.ι_ι]
      exact SSet.stdSimplex_δ_comp_δ_succAbove a b
    rw [← Category.assoc, ← Category.assoc, hfaces]

end LashofBoundaryIdentification
#print axioms LashofBoundaryIdentification.yonedaEquiv_face_boundaryMap
#print axioms LashofBoundaryIdentification.boundaryMap_of_faces
#print axioms LashofBoundaryIdentification.boundaryMap_reparam_inclusion

#print axioms LashofBoundaryIdentification.original_boundary_faces_compatible
