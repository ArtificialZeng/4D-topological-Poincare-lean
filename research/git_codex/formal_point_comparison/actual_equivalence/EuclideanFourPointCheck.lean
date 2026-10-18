import ActualPointHomotopyEquivalence

noncomputable section
open CategoryTheory
open LashofFormalGermSSet

abbrev PointE4 := EuclideanSpace ℝ (Fin 4)

/-- The proved point comparison really instantiates in the required dimension.
This is NOT a statement about a general four-manifold or a puncture. -/
theorem euclidean4_point_comparison :
    ∃ r : formal (E := PointE4) PointE4 PointE4 ({0} : Set PointE4) ⟶
        LashofRegularGermSSet.regular PointE4 PointE4 ({0} : Set PointE4),
      Nonempty (SSet.Homotopy
        (differential (E := PointE4) PointE4 PointE4 ({0} : Set PointE4) ≫ r)
        (𝟙 (LashofRegularGermSSet.regular PointE4 PointE4 ({0} : Set PointE4)))) ∧
      Nonempty (SSet.Homotopy
        (r ≫ differential (E := PointE4) PointE4 PointE4 ({0} : Set PointE4))
        (𝟙 (formal (E := PointE4) PointE4 PointE4 ({0} : Set PointE4)))) :=
  LashofActualPointEquivalence.actual_point_differential_homotopy_equivalence

#print axioms euclidean4_point_comparison
