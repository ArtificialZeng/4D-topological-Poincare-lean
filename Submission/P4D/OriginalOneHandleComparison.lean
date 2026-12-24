import Submission.P4D.Port436
import Submission.P4D.WholeAttachingDifferential
import Submission.P4D.GeneralComparison
import Submission.P4D.FormalRestrictionFibration
import Submission.P4D.RestrictionFibration

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Lashof's comparison, now instantiated on the actual one-handle core and
its entire original attaching trace. The input chosen attaching homotopy is
preserved exactly, not just at vertices or up to a second homotopy. -/
noncomputable section
open CategoryTheory HomotopicalAlgebra Poincare4D
open SSet.modelCategoryQuillen
open LashofHandleContract

namespace LashofOriginalOneHandleComparison

/-- The original attaching trace includes in the original cylindrical core. -/
theorem attaching_subset_core : attaching ⊆ handleCore := fun _ hx => ⟨hx.1.le,hx.2⟩

/-- Unconditional actual relative one-handle comparison in Euclidean four-space.
There is no comparison, equivalence, RLP or filler hypothesis. The inputs are
only the prescribed original regular attaching data, original formal core
map, and their given original full attaching homotopy. -/
theorem exists_original_relative_comparison
    (K : SSet)
    (f₂ : K ⟶ LashofRegularGermSSet.regular Euclidean4 Euclidean4 attaching)
    (φ₁ : K ⟶ LashofFormalGermSSet.formal (E := Euclidean4) Euclidean4 Euclidean4 handleCore)
    (h₂ : SSet.Homotopy
      (f₂ ≫ LashofFormalGermSSet.differential (E := Euclidean4) Euclidean4 Euclidean4 attaching)
      (φ₁ ≫ LashofFormalGermSSet.restriction (E := Euclidean4) (Q := Euclidean4)
        attaching_subset_core)) :
    ∃ f₁ : K ⟶ LashofRegularGermSSet.regular Euclidean4 Euclidean4 handleCore,
      f₁ ≫ LashofRegularGermSSet.restriction (Q := Euclidean4) attaching_subset_core = f₂ ∧
      ∃ h₁ : SSet.Homotopy
        (f₁ ≫ LashofFormalGermSSet.differential (E := Euclidean4) Euclidean4 Euclidean4 handleCore) φ₁,
        h₁.h ≫ LashofFormalGermSSet.restriction (E := Euclidean4) (Q := Euclidean4)
          attaching_subset_core = h₂.h := by
  let p := LashofRegularGermSSet.restriction (Q := Euclidean4) attaching_subset_core
  let q := LashofFormalGermSSet.restriction (E := Euclidean4) (Q := Euclidean4)
    attaching_subset_core
  let : Fibration p := LashofRegularGermSSet.index_one_restriction_fibration Euclidean4
  let : Fibration q := LashofFormalGermSSet.formal_restriction_fibration
    attaching_subset_core LashofWholeAttachingDifferential.attaching_closed
  obtain ⟨r₁,⟨H₁⟩,⟨G₁⟩⟩ :=
    LashofOneHandleDifferential.original_core_differential_homotopy_equivalence
  obtain ⟨r₂,⟨H₂⟩,⟨G₂⟩⟩ :=
    LashofWholeAttachingDifferential.original_attaching_differential_homotopy_equivalence
  exact LashofComparison.exists_comparison_of_homotopy_equivalences p q
    (LashofFormalGermSSet.differential (E := Euclidean4) Euclidean4 Euclidean4 handleCore)
    r₁ H₁ G₁
    (LashofFormalGermSSet.differential (E := Euclidean4) Euclidean4 Euclidean4 attaching)
    r₂ H₂ G₂ (LashofFormalGermSSet.differential_restriction attaching_subset_core)
    K f₂ φ₁ h₂

end LashofOriginalOneHandleComparison
#print axioms LashofOriginalOneHandleComparison.attaching_subset_core
#print axioms LashofOriginalOneHandleComparison.exists_original_relative_comparison
