import Submission.P4D.Port436
import Submission.P4D.SimplicialPointInverse
import Submission.P4D.SimplicialContraction
import Submission.P4D.CanonicalNormalization
import Submission.P4D.FormalGermKan
import Submission.P4D.KanHomotopyJoin

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual inverse data for the original formal/regular point germ complexes. -/
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory
open scoped Simplicial
open LashofFormalPointSimplicialInverse LashofPointSimplicialContraction

namespace LashofActualPointEquivalence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The same actual normalization is obtained from a formal germ and from
its canonically produced regular differential, in every simplex degree. -/
theorem inverse_differential_normalizer :
    (pointInverseMap E ≫ LashofFormalGermSSet.differential (E := E) E E ({0} : Set E)) ≫
      normalizer = normalizer (E := E) (Q := E) := by
  ext n F
  exact (LashofFormalPointComparison.canonical_normalized_endpoint F).symm

/-- Strict regular-side retraction supplies its literal constant homotopy. -/
def regularInverseHomotopy :
    SSet.Homotopy
      (LashofFormalGermSSet.differential (E := E) E E ({0} : Set E) ≫ pointInverseMap E)
      (𝟙 (LashofRegularGermSSet.regular E E ({0} : Set E))) := by
  rw [differential_comp_pointInverse E]
  exact SSet.RelativeMorphism.Homotopy.refl _

/-- The formal-side inverse homotopy is built from the two actual
contractions, their proved common endpoint and the already proved formal Kan
property. No inverse-homotopy or equivalence premise remains. -/
def formalInverseHomotopy :
    SSet.Homotopy
      (pointInverseMap E ≫ LashofFormalGermSSet.differential (E := E) E E ({0} : Set E))
      (𝟙 (LashofFormalGermSSet.formal (E := E) E E ({0} : Set E))) := by
  let a := pointInverseMap E ≫
    LashofFormalGermSSet.differential (E := E) E E ({0} : Set E)
  have H : SSet.Homotopy a (normalizer (E := E) (Q := E)) := by
    simpa only [a, Category.comp_id, inverse_differential_normalizer] using
      (LashofKanHomotopyJoin.whiskerLeft a
        (contractionHomotopy (E := E) (Q := E)))
  exact LashofKanHomotopyJoin.join H (contractionHomotopy (E := E) (Q := E))

/-- Actual two-sided simplicial homotopy inverse data for the differential
of germs at the Euclidean origin, with the ORIGINAL germ definitions. -/
theorem actual_point_differential_homotopy_equivalence :
    ∃ r : LashofFormalGermSSet.formal (E := E) E E ({0} : Set E) ⟶
        LashofRegularGermSSet.regular E E ({0} : Set E),
      Nonempty (SSet.Homotopy
        (LashofFormalGermSSet.differential (E := E) E E ({0} : Set E) ≫ r)
        (𝟙 (LashofRegularGermSSet.regular E E ({0} : Set E)))) ∧
      Nonempty (SSet.Homotopy
        (r ≫ LashofFormalGermSSet.differential (E := E) E E ({0} : Set E))
        (𝟙 (LashofFormalGermSSet.formal (E := E) E E ({0} : Set E)))) :=
  ⟨pointInverseMap E,⟨regularInverseHomotopy⟩,⟨formalInverseHomotopy⟩⟩

#print axioms inverse_differential_normalizer
#print axioms regularInverseHomotopy
#print axioms formalInverseHomotopy
#print axioms actual_point_differential_homotopy_equivalence

end LashofActualPointEquivalence
