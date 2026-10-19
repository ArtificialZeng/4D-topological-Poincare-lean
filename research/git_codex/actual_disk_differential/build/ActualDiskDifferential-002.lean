import HomotopySquareComparison
import DiskPointEquivalence
import FormalCompactConvexEquivalence
import ActualPointHomotopyEquivalence
import RegularGermKan

/-! The differential of the original regular spatial germs on the whole
closed unit disk is an actual simplicial homotopy equivalence in dimension
four. The proof consumes the actual three comparison maps and their literal
commuting restriction square, without replacing any original germ carrier. -/
noncomputable section
open CategoryTheory
open LashofRegularDiskBoundary (origin_subset_disk)

namespace LashofActualDiskDifferential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Actual local disk differential comparison. No desired equivalence,
realization, lifting, geometric compatibility, inverse-map or homotopy
premise remains. The original disk and original differential are retained. -/
theorem actual_unitDisk_differential_homotopy_equivalence
    (h4 : Module.finrank ℝ E = 4) :
    ∃ r : LashofFormalGermSSet.formal (E := E) E E (Metric.closedBall 0 1) ⟶
        LashofRegularGermSSet.regular E E (Metric.closedBall 0 1),
      Nonempty (SSet.Homotopy
        (LashofFormalGermSSet.differential (E := E) E E (Metric.closedBall 0 1) ≫ r)
        (𝟙 (LashofRegularGermSSet.regular E E (Metric.closedBall 0 1)))) ∧
      Nonempty (SSet.Homotopy
        (r ≫ LashofFormalGermSSet.differential (E := E) E E (Metric.closedBall 0 1))
        (𝟙 (LashofFormalGermSSet.formal (E := E) E E (Metric.closedBall 0 1)))) := by
  obtain ⟨ra,ha0,ha1⟩ :=
    LashofStrictDiskPoint.exists_disk_point_homotopy_equivalence h4
  obtain ⟨rb,hb0,_hb1⟩ :=
    LashofFormalCompactConvexEquivalence.actual_unitDisk_restriction_homotopy_equivalence
      (E := E) (Q := E)
  obtain ⟨rp,hp0,hp1⟩ :=
    LashofActualPointEquivalence.actual_point_differential_homotopy_equivalence (E := E)
  exact LashofHomotopySquareComparison.exists_inverse_of_square
    (LashofRegularGermSSet.restriction (Q := E) origin_subset_disk)
    (LashofFormalGermSSet.restriction (E := E) (Q := E) origin_subset_disk)
    (LashofFormalGermSSet.differential (E := E) E E (Metric.closedBall 0 1))
    (LashofFormalGermSSet.differential (E := E) E E ({0} : Set E))
    (LashofFormalGermSSet.differential_restriction origin_subset_disk)
    ra rb rp ha0.some ha1.some hb0.some hp0.some hp1.some

end LashofActualDiskDifferential
#print axioms LashofActualDiskDifferential.actual_unitDisk_differential_homotopy_equivalence
