import Submission.P4D.Port436
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open CategoryTheory

namespace LashofRelativeComparisonIsoTransport
universe u

/-- Exact comparison with the original chosen whole attaching homotopy.
This definition states the contract only; no realization is part of a model. -/
def StrictRelativeComparison {A₁ A₂ B₁ B₂ : SSet.{u}}
    (p : A₁ ⟶ A₂) (q : B₁ ⟶ B₂) (d₁ : A₁ ⟶ B₁) (d₂ : A₂ ⟶ B₂) : Prop :=
  ∀ (K : SSet.{u}) (f₂ : K ⟶ A₂) (φ₁ : K ⟶ B₁)
    (h₂ : SSet.Homotopy (f₂ ≫ d₂) (φ₁ ≫ q)),
    ∃ f₁ : K ⟶ A₁, f₁ ≫ p = f₂ ∧
      ∃ h₁ : SSet.Homotopy (f₁ ≫ d₁) φ₁, h₁.h ≫ q = h₂.h

#check StrictRelativeComparison
end LashofRelativeComparisonIsoTransport
