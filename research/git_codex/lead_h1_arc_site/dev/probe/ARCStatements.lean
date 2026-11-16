import ARCReach
import Mathlib.Analysis.InnerProductSpace.PiL2
noncomputable section
open Set Function
open scoped ContDiff
namespace ARC
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Frozen Euclidean target. A fixed positive initial speed c is allowed. At the
terminal endpoint only a positive multiple of v is prescribed. This is enough for
transversality: for a defining function ρ, Dρ(q)(d • v) = d * Dρ(q)(v), so its
strict sign is preserved. This does not assert that manifold transport is supplied.

The dimension-one variant is false: in E = ℝ, take O = univ, p = 0, q = 1,
u = -1, v = 1 and a = 1. All input ray conditions hold. A continuous injective
real arc with endpoints 0 and 1 is strictly increasing, whereas the required
positive-speed initial germ is strictly decreasing on a nontrivial interval.
The dimension hypothesis therefore cannot be erased. -/
def embeddedArcTarget : Prop :=
  2 ≤ Module.finrank ℝ E →
  ∀ (O : Set E), IsOpen O → ∀ p q : E, p ≠ q → JoinedIn O p q →
  ∀ (u v : E) (a : ℝ), 0 < a →
  (∀ t ∈ Icc (0 : ℝ) a, p + t • u ∈ O) →
  (∀ t ∈ Icc (0 : ℝ) a, q - t • v ∈ O) → u ≠ 0 → v ≠ 0 →
  ∃ (γ : ℝ → E) (b c d : ℝ),
    0 < b ∧ b ≤ 1 ∧ 0 < c ∧ 0 < d ∧ ContDiff ℝ ∞ γ ∧
    γ 0 = p ∧ γ 1 = q ∧ InjOn γ (Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ≠ 0) ∧ γ '' Icc 0 1 ⊆ O ∧
    (∀ t ∈ Icc (0 : ℝ) b, γ t = p + (c * t) • u) ∧ deriv γ 1 = d • v
end ARC
