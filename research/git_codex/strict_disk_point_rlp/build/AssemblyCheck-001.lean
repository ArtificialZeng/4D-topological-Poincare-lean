import StrictBoundaryLift
import DS035PointRestrictionLift
import BoundaryIdentificationCore

/-! The actual regular disk-to-origin restriction has the right lifting
property for every full simplex boundary. The maps and all boundary values
are the originally prescribed maps. No lifting or compatibility certificate
is a hypothesis of the terminal theorem. -/
noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra
open CategoryTheory.SemiCartesianMonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen ContinuousMap
open LashofRegularGerms LashofRegularGermSSet
open LashofRegularBoundaryPasting LashofRegularDiskBoundary LashofBoundaryCylinder
open LashofBoundaryIdentification

namespace LashofStrictDiskPointAssemblyCheck
open LashofStrictDiskPoint
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable (hfaces : ∀ {m : ℕ}
    (f : (SSet.boundary (m+1) : SSet) ⟶ regular E E (Metric.closedBall 0 1))
    (a : Fin (m+2)) (b : Fin (m+1)),
    reparam (SSet.yonedaEquiv (SSet.boundary.ι a ≫ f))
      (LashofHornGermRepresentatives.cofaceMap b) =
    reparam (SSet.yonedaEquiv (SSet.boundary.ι (a.succAbove b) ≫ f))
      (LashofHornGermRepresentatives.cofaceMap (b.predAbove a)))

/-- The original positive-dimensional lifting square is solved strictly,
including every original boundary face and the whole original point germ. -/
theorem exists_positive_boundary_lift (h4 : Module.finrank ℝ E = 4) (m : ℕ)
    (f : (SSet.boundary (m+1) : SSet) ⟶ regular E E (Metric.closedBall 0 1))
    (g : Δ[m+1] ⟶ regular E E ({0} : Set E))
    (sq : CommSq f (SSet.boundary (m+1)).ι (restriction origin_subset_disk) g) :
    ∃ v : Δ[m+1] ⟶ regular E E (Metric.closedBall 0 1),
      (SSet.boundary (m+1)).ι ≫ v = f ∧ v ≫ restriction origin_subset_disk = g := by
  letI := DS035.disk_point_restriction_fibration h4
  obtain ⟨G,H,hG,hstart,hend,hbase⟩ := exists_boundary_homotopy_filler m
    (fun j => SSet.yonedaEquiv (SSet.boundary.ι j ≫ f))
    (hfaces f) (SSet.yonedaEquiv g)
    (original_faces_over_base f g sq)
  apply exists_strict_lift_of_identified_homotopy f g G H hG
  · exact boundaryMap_of_faces _ f hstart
  · rw [hend]
    exact boundaryMap_reparam_inclusion G
  · rw [boundaryHomotopy_over_constant origin_subset_disk H _ hbase,
      boundaryMap_reparam_inclusion]
    rw [SSet.yonedaEquiv.symm_apply_apply]

/-- Every original boundary square, including the empty zero-dimensional
boundary, admits a strict lift. -/
theorem exists_boundary_lift (h4 : Module.finrank ℝ E = 4) (n : ℕ)
    (f : (SSet.boundary n : SSet) ⟶ regular E E (Metric.closedBall 0 1))
    (g : Δ[n] ⟶ regular E E ({0} : Set E))
    (sq : CommSq f (SSet.boundary n).ι (restriction origin_subset_disk) g) :
    ∃ v : Δ[n] ⟶ regular E E (Metric.closedBall 0 1),
      (SSet.boundary n).ι ≫ v = f ∧ v ≫ restriction origin_subset_disk = g := by
  cases n with
  | zero => exact exists_zero_boundary_lift f g
  | succ m => exact exists_positive_boundary_lift hfaces h4 m f g sq

/-- Genuine boundary RLP for the actual disk-to-origin map. This terminal
result has no abstract RLP, homotopy, filler or compatible-family input. -/
theorem disk_point_restriction_boundary_rlp (h4 : Module.finrank ℝ E = 4) :
    SSet.modelCategoryQuillen.I.rlp
      (restriction (Q := E) (origin_subset_disk (E := E))) := by
  rintro A B i ⟨n⟩
  constructor
  intro f g sq
  obtain ⟨v,hv,hvp⟩ := exists_boundary_lift hfaces h4 n f g sq
  exact ⟨⟨⟨v,hv,hvp⟩⟩⟩

end LashofStrictDiskPointAssemblyCheck
#print axioms LashofStrictDiskPointAssemblyCheck.exists_positive_boundary_lift
#print axioms LashofStrictDiskPointAssemblyCheck.exists_boundary_lift
#print axioms LashofStrictDiskPointAssemblyCheck.disk_point_restriction_boundary_rlp
