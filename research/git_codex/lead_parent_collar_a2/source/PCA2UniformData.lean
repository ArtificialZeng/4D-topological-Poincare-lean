import PCA2JunctionUniform
import PCA2Junction

/-! Uniform analytic data at the actual single cutoff scale supplied by the hypothesis. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ParentCollarLead
namespace PCA2

structure UniformPreparation (negative : Bool) (δ ρ ε₀ : ℝ) where
  η : ℝ
  η_pos : 0 < η
  η_small : η ≤ 1 / 32
  ε : ℝ
  ε_pos : 0 < ε
  ε_le : ε ≤ ε₀
  ε_lt : ε < δ
  ε_small : δ + ε ≤ 1 / 16
  κ : ℝ
  κ_pos : 0 < κ
  ratio : κ / η < 1 / 8
  cone_fits : ε + κ ≤ η
  lam : ℝ → ℝ
  profile : IsProfile lam δ (1 / 4) κ
  good : ∀ j, JunctionGood negative j δ ρ lam η

/-- A common cutoff, not two scales later transported by taking a minimum. -/
theorem prepare_uniform (hJ : junctionUniformTarget) (negative : Bool) (δ ρ ε₀ : ℝ)
    (hδ : 0 < δ) (hδρ : δ < ρ) (hρ : ρ < 1 / 16) (hε₀ : 0 < ε₀) :
    Nonempty (UniformPreparation negative δ ρ ε₀) := by
  obtain ⟨η, c, hη, hη32, hc, hg⟩ := hJ negative ρ hρ
  obtain ⟨ε, κ, L, lam, hε, hεle, hεδ, hεsmall, hκ, hL, hL4, hLc, hκc, hratio, hfits, hp⟩ :=
    exists_small_data δ η c ε₀ hδ (hδρ.trans hρ) hη hc hε₀
  exact ⟨{
    η := η, η_pos := hη, η_small := hη32,
    ε := ε, ε_pos := hε, ε_le := hεle, ε_lt := hεδ, ε_small := hεsmall,
    κ := κ, κ_pos := hκ, ratio := hratio, cone_fits := hfits,
    lam := lam, profile := profile_mono hp hL4,
    good := fun j => hg j δ lam L κ hδ hδρ hp hLc hκc }⟩

end PCA2
end Poincare4D.ParentCollarLead
