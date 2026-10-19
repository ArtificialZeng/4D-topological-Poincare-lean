import StrictDiskPointRLP
import BoundaryRLPInverse

noncomputable section
open CategoryTheory
open LashofRegularGermSSet LashofRegularDiskBoundary

namespace LashofStrictDiskPoint
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The original regular disk-to-point restriction has an actual strict
section and an actual simplicial homotopy of the opposite composite to
identity. No abstract equivalence or lifting certificate is supplied. -/
theorem exists_disk_point_inverse (h4 : Module.finrank ℝ E = 4) :
    ∃ r : regular E E ({0} : Set E) ⟶ regular E E (Metric.closedBall 0 1),
      r ≫ restriction origin_subset_disk = 𝟙 _ ∧
      Nonempty (SSet.Homotopy (restriction origin_subset_disk ≫ r) (𝟙 _)) :=
  LashofBoundaryRLPInverse.exists_inverse _ (disk_point_restriction_boundary_rlp h4)

/-- Two actual interval homotopies exhibit the same restriction as a
simplicial homotopy equivalence. This is a regular-germ local comparison,
not global smoothing or the Freedman recognition conclusion. -/
theorem exists_disk_point_homotopy_equivalence (h4 : Module.finrank ℝ E = 4) :
    ∃ r : regular E E ({0} : Set E) ⟶ regular E E (Metric.closedBall 0 1),
      Nonempty (SSet.Homotopy (restriction origin_subset_disk ≫ r) (𝟙 _)) ∧
      Nonempty (SSet.Homotopy (r ≫ restriction origin_subset_disk) (𝟙 _)) :=
  LashofBoundaryRLPInverse.exists_homotopy_equivalence _
    (disk_point_restriction_boundary_rlp h4)

end LashofStrictDiskPoint
#print axioms LashofStrictDiskPoint.exists_disk_point_inverse
#print axioms LashofStrictDiskPoint.exists_disk_point_homotopy_equivalence
