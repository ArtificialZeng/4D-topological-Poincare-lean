import ActualDiskDifferential

noncomputable section
open CategoryTheory

/-- Concrete nonvacuity/application check on the intended original Euclidean
four-space; this is verification, not an additional comparison theorem. -/
example :
    ∃ r : LashofFormalGermSSet.formal (E := EuclideanSpace ℝ (Fin 4))
        (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) (Metric.closedBall 0 1) ⟶
      LashofRegularGermSSet.regular (EuclideanSpace ℝ (Fin 4))
        (EuclideanSpace ℝ (Fin 4)) (Metric.closedBall 0 1),
      Nonempty (SSet.Homotopy
        (LashofFormalGermSSet.differential (E := EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))
          (Metric.closedBall 0 1) ≫ r) (𝟙 _)) ∧
      Nonempty (SSet.Homotopy
        (r ≫ LashofFormalGermSSet.differential (E := EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))
          (Metric.closedBall 0 1)) (𝟙 _)) :=
  LashofActualDiskDifferential.actual_unitDisk_differential_homotopy_equivalence
    (by simp)

#check @LashofActualDiskDifferential.actual_unitDisk_differential_homotopy_equivalence
#print axioms LashofActualDiskDifferential.actual_unitDisk_differential_homotopy_equivalence
