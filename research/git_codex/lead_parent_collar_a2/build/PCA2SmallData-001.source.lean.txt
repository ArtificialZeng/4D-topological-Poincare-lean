import PCA2JunctionSmall
import PCA2UniformData
import PCA2Coords2

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ParentCollarLead
namespace PCA2

def etaCap : ℝ := 1 / 128

structure SmallPreparation (negative : Bool) (δ ρ ε₀ η₁ : ℝ) where
  data : UniformPreparation negative δ ρ ε₀
  eta_bound : data.η ≤ η₁
  eta_cap : data.η ≤ etaCap
  epsilon_bound : data.ε ≤ data.η / 16
  kappa_bound : data.κ / data.η < 1 / 16

/-- Request the small scale BEFORE the profile; reuse the accepted scalar supplier at eta/2. -/
theorem prepare_small (hJ : junctionSmallTarget) (negative : Bool) (δ ρ ε₀ η₁ : ℝ)
    (hδ : 0 < δ) (hδρ : δ < ρ) (hρ : ρ < 1 / 16) (hε₀ : 0 < ε₀) (hη₁ : 0 < η₁) :
    Nonempty (SmallPreparation negative δ ρ ε₀ η₁) := by
  obtain ⟨η, c, hη, hηreq, hη32, hc, hg⟩ :=
    hJ negative ρ hρ (min η₁ etaCap) (lt_min hη₁ (by norm_num [etaCap]))
  let E : ℝ := min ε₀ (η / 16)
  have hE : 0 < E := lt_min hε₀ (by positivity)
  obtain ⟨ε, κ, L, lam, hε, hεE, hεδ, hεsmall, hκ, hL, hL4, hLc, hκc, hratio, hfits, hp⟩ :=
    exists_small_data δ (η / 2) c E hδ (hδρ.trans hρ) (by positivity) hc hE
  have hκratio : κ / η < 1 / 16 := by
    rw [div_lt_iff₀ (by positivity : 0 < η / 2)] at hratio
    rw [div_lt_iff₀ hη]
    linarith
  have hκc' : κ ≤ c * η := hκc.trans (by nlinarith)
  refine ⟨{
    data := {
      η := η, η_pos := hη, η_small := hη32,
      ε := ε, ε_pos := hε, ε_le := hεE.trans (min_le_left _ _), ε_lt := hεδ, ε_small := hεsmall,
      κ := κ, κ_pos := hκ, ratio := by linarith,
      cone_fits := by linarith,
      lam := lam, profile := profile_mono hp hL4,
      good := fun j => hg j δ lam L κ hδ hδρ hp hLc hκc' },
    eta_bound := hηreq.trans (min_le_left _ _), eta_cap := hηreq.trans (min_le_right _ _),
    epsilon_bound := hεE.trans (min_le_right _ _), kappa_bound := hκratio }⟩

/-- Actual-tube preparation also leaves room in the protected outside strip. -/
theorem prepare_small_tube (hJ : junctionSmallTarget) {n : ℕ} (sign : Fin n → Bool) (k : Fin n)
    (ε₀ η₁ : ℝ) (hε₀ : 0 < ε₀) (hη₁ : 0 < η₁) :
    ∃ (ρ b : ℝ) (P : SmallPreparation (sign k) (ExplicitFiniteGeneratorTubes.radius sign k) ρ b η₁),
      ExplicitFiniteGeneratorTubes.radius sign k < ρ ∧ ρ < 1 / 16 ∧
      ρ < BoundaryPeriodicFamily.outsideWidth ∧ P.data.ε ≤ ε₀ ∧
      ExplicitFiniteGeneratorTubes.radius sign k + P.data.ε < ρ := by
  obtain ⟨ρ, hδρ, hρ⟩ := exists_between
    (lt_min (tube_radius_lt_sixteenth sign k) (ThreeStageSmoothAtlas.seamRadius_lt_outsideWidth sign k))
  let b : ℝ := min ε₀ ((ρ - ExplicitFiniteGeneratorTubes.radius sign k) / 2)
  have hb : 0 < b := lt_min hε₀ (by positivity)
  obtain ⟨P⟩ := prepare_small hJ (sign k) _ ρ b η₁ (ExplicitFiniteGeneratorTubes.radius_pos sign k)
    hδρ (hρ.trans_le (min_le_left _ _)) hb hη₁
  have hbρ : b ≤ (ρ - ExplicitFiniteGeneratorTubes.radius sign k) / 2 := min_le_right _ _
  exact ⟨ρ, b, P, hδρ, hρ.trans_le (min_le_left _ _), hρ.trans_le (min_le_right _ _),
    P.data.ε_le.trans (min_le_left _ _), by linarith [P.data.ε_le]⟩

end PCA2
end Poincare4D.ParentCollarLead
