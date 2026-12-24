import Submission.P4D.Port436
import Submission.P4D.ThreeAttachingDifferential
import Submission.P4D.OriginalHigherHandleCores
import Submission.P4D.GeneralComparison
import Submission.P4D.FormalRestrictionFibration
import Submission.P4D.RestrictionFibration

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Lashof's comparison, now instantiated on the actual three-handle core and
its entire original attaching trace. The input chosen attaching homotopy is
preserved exactly, not just at vertices or up to a second homotopy. -/
noncomputable section
open CategoryTheory HomotopicalAlgebra
open SSet.modelCategoryQuillen
open LashofThreeHandleGeometry

namespace LashofOriginalThreeHandleComparison

/-- The original attaching trace includes in the original product core. -/
theorem attaching_subset_core : attaching ⊆ core := fun _ hx => ⟨hx.1.le,hx.2⟩

/-- Unconditional actual relative three-handle comparison in the original four-dimensional product space.
There is no comparison, equivalence, RLP or filler hypothesis. The inputs are
only the prescribed original regular attaching data, original formal core
map, and their given original full attaching homotopy. -/
theorem exists_original_relative_comparison
    (K : SSet)
    (f₂ : K ⟶ LashofRegularGermSSet.regular Space Space attaching)
    (φ₁ : K ⟶ LashofFormalGermSSet.formal (E := Space) Space Space core)
    (h₂ : SSet.Homotopy
      (f₂ ≫ LashofFormalGermSSet.differential (E := Space) Space Space attaching)
      (φ₁ ≫ LashofFormalGermSSet.restriction (E := Space) (Q := Space)
        attaching_subset_core)) :
    ∃ f₁ : K ⟶ LashofRegularGermSSet.regular Space Space core,
      f₁ ≫ LashofRegularGermSSet.restriction (Q := Space) attaching_subset_core = f₂ ∧
      ∃ h₁ : SSet.Homotopy
        (f₁ ≫ LashofFormalGermSSet.differential (E := Space) Space Space core) φ₁,
        h₁.h ≫ LashofFormalGermSSet.restriction (E := Space) (Q := Space)
          attaching_subset_core = h₂.h := by
  let p := LashofRegularGermSSet.restriction (Q := Space) attaching_subset_core
  let q := LashofFormalGermSSet.restriction (E := Space) (Q := Space)
    attaching_subset_core
  let : Fibration p := LashofRegularGermSSet.index_three_restriction_fibration Space
  let : Fibration q := LashofFormalGermSSet.formal_restriction_fibration
    attaching_subset_core LashofThreeHandleGeometry.isCompact_attaching.isClosed
  obtain ⟨r₁,⟨H₁⟩,⟨G₁⟩⟩ :=
    LashofOriginalHigherHandleCores.three_core_differential_homotopy_equivalence
  obtain ⟨r₂,⟨H₂⟩,⟨G₂⟩⟩ :=
    LashofOriginalHigherEquatorComparison.threeAttaching_differential_homotopy_equivalence
  exact LashofComparison.exists_comparison_of_homotopy_equivalences p q
    (LashofFormalGermSSet.differential (E := Space) Space Space core)
    r₁ H₁ G₁
    (LashofFormalGermSSet.differential (E := Space) Space Space attaching)
    r₂ H₂ G₂ (LashofFormalGermSSet.differential_restriction attaching_subset_core)
    K f₂ φ₁ h₂

end LashofOriginalThreeHandleComparison
#print axioms LashofOriginalThreeHandleComparison.attaching_subset_core
#print axioms LashofOriginalThreeHandleComparison.exists_original_relative_comparison
