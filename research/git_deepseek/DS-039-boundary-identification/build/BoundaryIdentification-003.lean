import BoundaryHomotopy

/-! DS039 working template: exact original boundary/Yoneda identification.
First three identification proofs by Codex; original double-face compatibility assigned to DeepSeek. -/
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

/-- DeepSeek task: extract actual compatible double-face germs from the ORIGINAL
arbitrary boundary morphism. No compatibility assumption may be added. -/
theorem original_boundary_faces_compatible
    (f : (SSet.boundary (m + 1) : SSet) ⟶ regular M Q K)
    (a : Fin (m + 2)) (b : Fin (m + 1)) :
    reparam (SSet.yonedaEquiv (SSet.boundary.ι a ≫ f))
        (LashofHornGermRepresentatives.cofaceMap b) =
      reparam (SSet.yonedaEquiv (SSet.boundary.ι (a.succAbove b) ≫ f))
        (LashofHornGermRepresentatives.cofaceMap (b.predAbove a)) := by
  skip

end LashofBoundaryIdentification
#print axioms LashofBoundaryIdentification.yonedaEquiv_face_boundaryMap
#print axioms LashofBoundaryIdentification.boundaryMap_of_faces
#print axioms LashofBoundaryIdentification.boundaryMap_reparam_inclusion

#print axioms LashofBoundaryIdentification.original_boundary_faces_compatible
