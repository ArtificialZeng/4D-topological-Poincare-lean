import Submission.P4D.Port436
import Submission.P4D.BoundaryHomotopy
import Submission.P4D.RelativeCylinderLift

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra
open CategoryTheory.SemiCartesianMonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen ContinuousMap
open LashofRegularGerms LashofRegularGermSSet
open LashofRegularBoundaryPasting LashofRegularDiskBoundary LashofBoundaryCylinder
open LashofSimplexHornPair

namespace LashofStrictDiskPoint
variable {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Q]

omit [NormedSpace ℝ E] in
/-- The faces decoded from the *original* commutative simplicial square have
exactly its prescribed point germs, rather than a replacement base family. -/
theorem original_faces_over_base {m : ℕ}
    (f : (SSet.boundary (m+1) : SSet) ⟶ regular E Q (Metric.closedBall 0 1))
    (g : Δ[m+1] ⟶ regular E Q ({0} : Set E))
    (sq : CommSq f (SSet.boundary (m+1)).ι (restriction origin_subset_disk) g)
    (j : Fin (m+2)) :
    LashofLocalGermRestriction.restrict origin_subset_disk
      (SSet.yonedaEquiv (SSet.boundary.ι j ≫ f)) =
    reparam (SSet.yonedaEquiv g) (LashofHornGermRepresentatives.cofaceMap j) := by
  change SSet.yonedaEquiv ((SSet.boundary.ι j ≫ f) ≫ restriction origin_subset_disk) = _
  rw [Category.assoc, sq.w, ← Category.assoc, SSet.boundary.ι_ι]
  exact SSet.stdSimplex.yonedaEquiv_δ_comp g j

/-- The zero-simplex boundary is empty, and the actual disk extension already
solves its original lifting square without any compatibility premise. -/
theorem exists_zero_boundary_lift
    (f : (SSet.boundary 0 : SSet) ⟶ regular E Q (Metric.closedBall 0 1))
    (g : Δ[0] ⟶ regular E Q ({0} : Set E)) :
    ∃ v : Δ[0] ⟶ regular E Q (Metric.closedBall 0 1),
      (SSet.boundary 0).ι ≫ v = f ∧ v ≫ restriction origin_subset_disk = g := by
  obtain ⟨G,hG⟩ := exists_disk_extension (SSet.yonedaEquiv g)
  refine ⟨SSet.yonedaEquiv.symm G, SSet.boundary.hom_ext₀, ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  erw [Equiv.apply_symm_apply]
  exact hG

omit [NormedSpace ℝ E] in
/-- Strictify a genuine geometric boundary homotopy using the already-proved
relative cylinder lift. The endpoint identifications are stated explicitly
until the separate geometric/simplicial interface producer supplies them. -/
theorem exists_strict_lift_of_identified_homotopy {m : ℕ}
    [Fibration (restriction (Q := Q) (origin_subset_disk (E := E)))]
    (f : (SSet.boundary (m+1) : SSet) ⟶ regular E Q (Metric.closedBall 0 1))
    (g : Δ[m+1] ⟶ regular E Q ({0} : Set E))
    (G : Germ (Simplex m) E Q (Metric.closedBall 0 1))
    (H : Germ (Boundary m × unitInterval) E Q (Metric.closedBall 0 1))
    (hG : LashofLocalGermRestriction.restrict origin_subset_disk G = SSet.yonedaEquiv g)
    (hstart : boundaryMap (reparam H (atTime 0)) = f)
    (hend : boundaryMap (reparam H (atTime 1)) =
      (SSet.boundary (m+1)).ι ≫ SSet.yonedaEquiv.symm G)
    (hbase : (boundaryHomotopy H).h ≫ restriction origin_subset_disk =
      fst (SSet.boundary (m+1) : SSet) Δ[1] ≫ (SSet.boundary (m+1)).ι ≫ g) :
    ∃ v : Δ[m+1] ⟶ regular E Q (Metric.closedBall 0 1),
      (SSet.boundary (m+1)).ι ≫ v = f ∧ v ≫ restriction origin_subset_disk = g := by
  let H' : SSet.Homotopy f ((SSet.boundary (m+1)).ι ≫ SSet.yonedaEquiv.symm G) := {
    h := (boundaryHomotopy H).h
    h₀ := (boundaryHomotopy H).h₀.trans hstart
    h₁ := (boundaryHomotopy H).h₁.trans hend
    rel := (boundaryHomotopy H).rel }
  have hG' : SSet.yonedaEquiv.symm G ≫ restriction origin_subset_disk = g := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    erw [Equiv.apply_symm_apply]
    exact hG
  obtain ⟨v,hv,hvp,_⟩ := LashofRelativeCylinder.exists_relative_cylinder_lift
    (SSet.boundary (m+1)) (restriction origin_subset_disk) f
    (SSet.yonedaEquiv.symm G) g hG' H' hbase
  exact ⟨v,hv,hvp⟩

end LashofStrictDiskPoint
#print axioms LashofStrictDiskPoint.original_faces_over_base
#print axioms LashofStrictDiskPoint.exists_zero_boundary_lift
#print axioms LashofStrictDiskPoint.exists_strict_lift_of_identified_homotopy
