import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
set_option autoImplicit false
open Function

namespace Poincare4D.ActualComplementaryPlane

abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev Ambient := ℂ × ℂ

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- An actual complementary column map and product equivalence extending A.
The quotient basis has precisely the normal columns at 1 and I. -/
structure ComplementaryPlane (A : ℂ →L[ℝ] V) where
  normal : ℂ →L[ℝ] V
  equiv : (ℂ × ℂ) ≃L[ℝ] V
  equiv_left : ∀ u : ℂ, equiv (u, 0) = A u
  equiv_right : ∀ v : ℂ, equiv (0, v) = normal v
  complementary_ranges : IsCompl A.range normal.range
  quotientBasis : Module.Basis (Fin 2) ℝ (V ⧸ A.range)
  quotientBasis_zero : quotientBasis 0 = Submodule.Quotient.mk (normal 1)
  quotientBasis_one : quotientBasis 1 = Submodule.Quotient.mk (normal Complex.I)

/-- Frozen original target. The sole mathematical hypothesis is injectivity
of the actual complex disk derivative into native Euclidean four-space. -/
def rawTarget : Prop :=
  ∀ (A : ℂ →L[ℝ] E4), Injective A → Nonempty (ComplementaryPlane A)

/-- Raw coordinate consumer with C3's actual complex product codomain. -/
def ambientTarget : Prop :=
  ∀ (A : ℂ →L[ℝ] Ambient), Injective A → Nonempty (ComplementaryPlane A)

end Poincare4D.ActualComplementaryPlane
