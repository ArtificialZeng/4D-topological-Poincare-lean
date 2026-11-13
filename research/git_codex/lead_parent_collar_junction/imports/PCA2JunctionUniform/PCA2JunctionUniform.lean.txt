import PCollStatementsR2

/-! Frozen uniform-in-junction strengthening for A2. The analytic body is unchanged. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas

def junctionUniformTarget : Prop :=
  ∀ (negative : Bool) (ρ : ℝ), ρ < 1 / 16 → ∃ η₀ c : ℝ, 0 < η₀ ∧ η₀ ≤ 1 / 32 ∧ 0 < c ∧
    ∀ j : Bool, ∀ (δ : ℝ) (lam : ℝ → ℝ) (L κ : ℝ), 0 < δ → δ < ρ → IsProfile lam δ L κ → L ≤ c → κ ≤ c * η₀ →
      ContDiffOn ℝ ∞ (jPolarR2 negative j lam η₀) (jBoxR2 j δ ρ η₀) ∧
      InjOn (jPolarR2 negative j lam η₀) (jBoxR2 j δ ρ η₀ ∩ {q | q.1.im ≤ 0}) ∧
      (∀ q ∈ jBoxR2 j δ ρ η₀ ∩ {q | q.1.im ≤ 0}, (fderiv ℝ (jPolarR2 negative j lam η₀) q).IsInvertible) ∧
      IsOpen (jPolarR2 negative j lam η₀ '' (jBoxR2 j δ ρ η₀ ∩ {q | q.1.im < 0}))

/-- Forgetting uniformity in j gives exactly the frozen original A3 target. -/
theorem pcollA3JunctionTargetR2_of_junctionUniform : junctionUniformTarget → pcollA3JunctionTargetR2 := by
  intro h negative j ρ hρ
  obtain ⟨η₀, c, hη, hηsmall, hc, hvalid⟩ := h negative ρ hρ
  exact ⟨η₀, c, hη, hηsmall, hc, hvalid j⟩

end Poincare4D.ParentCollarLead
