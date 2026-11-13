import PCA2JunctionUniform

/-! Frozen arbitrarily-small, uniform-in-junction analytic statement. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas

def junctionSmallTarget : Prop :=
  ∀ (negative : Bool) (ρ : ℝ), ρ < 1 / 16 → ∀ η₁ : ℝ, 0 < η₁ → ∃ η₀ c : ℝ, 0 < η₀ ∧ η₀ ≤ η₁ ∧ η₀ ≤ 1 / 32 ∧ 0 < c ∧
    ∀ j : Bool, ∀ (δ : ℝ) (lam : ℝ → ℝ) (L κ : ℝ), 0 < δ → δ < ρ → IsProfile lam δ L κ → L ≤ c → κ ≤ c * η₀ →
      ContDiffOn ℝ ∞ (jPolarR2 negative j lam η₀) (jBoxR2 j δ ρ η₀) ∧
      InjOn (jPolarR2 negative j lam η₀) (jBoxR2 j δ ρ η₀ ∩ {q | q.1.im ≤ 0}) ∧
      (∀ q ∈ jBoxR2 j δ ρ η₀ ∩ {q | q.1.im ≤ 0}, (fderiv ℝ (jPolarR2 negative j lam η₀) q).IsInvertible) ∧
      IsOpen (jPolarR2 negative j lam η₀ '' (jBoxR2 j δ ρ η₀ ∩ {q | q.1.im < 0}))

theorem junctionUniformTarget_of_junctionSmall : junctionSmallTarget → junctionUniformTarget := by
  intro h negative ρ hρ
  obtain ⟨η, c, hη, _, hη32, hc, hg⟩ := h negative ρ hρ (1 / 32) (by norm_num)
  exact ⟨η, c, hη, hη32, hc, hg⟩

end Poincare4D.ParentCollarLead
