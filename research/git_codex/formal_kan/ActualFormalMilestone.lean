import FormalRestrictionFibration
import RegularDifferential
import RegularGermKan
import GeneralComparison

/-! Joint import and terminal-axiom reader for the genuine formal Kan and
restriction-fibration milestone. No new comparison or realization is claimed. -/
noncomputable section
open Set HomotopicalAlgebra
open SSet.modelCategoryQuillen

example : SSet.KanComplex (LashofFormalGermSSet.formal (E := ℝ) ℝ ℝ ({0} : Set ℝ)) :=
  inferInstance

example : Fibration (LashofFormalGermSSet.restriction (E := ℝ) (Q := ℝ)
    (X := ({0} : Set ℝ)) (K := Set.univ) (Set.subset_univ _)) :=
  LashofFormalGermSSet.formal_restriction_fibration _ isClosed_singleton

#print axioms PunctureSmoothing.Microbundle.HornSpatial.glue_finite_closed_representatives
#print axioms LashofFormalHornGermRepresentatives.exists_horn_germ_of_double_faces
#print axioms LashofFormalHornRestriction.exists_horn_extension
#print axioms LashofFormalGermSSet.formal_kan
#print axioms LashofFormalGermSSet.formal_restriction_fibration
#print axioms LashofFormalGermSSet.differential
#print axioms LashofFormalGermSSet.differential_restriction
#print axioms LashofRegularGermSSet.regular_kan
#print axioms LashofComparison.exists_comparison_of_homotopy_equivalences
