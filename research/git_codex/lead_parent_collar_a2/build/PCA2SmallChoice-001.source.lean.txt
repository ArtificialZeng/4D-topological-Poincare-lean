import PCA2ConeMem
import PCA2Separation

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ParentCollarLead
namespace PCA2
open ThreeStageSmoothAtlas

/-- Only the actual output type of the small preparation, with outside-strip room. -/
structure PreparedTube {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (ε₀ : ℝ) where
  ρ : ℝ
  b : ℝ
  small : SmallPreparation (sign k) (ExplicitFiniteGeneratorTubes.radius sign k) ρ b (controlRadius (sign k) / 2)
  radius_lt : ExplicitFiniteGeneratorTubes.radius sign k < ρ
  rho_lt : ρ < 1 / 16
  rho_out : ρ < BoundaryPeriodicFamily.outsideWidth
  epsilon_le : small.data.ε ≤ ε₀
  disk_lt : ExplicitFiniteGeneratorTubes.radius sign k + small.data.ε < ρ

theorem exists_prepared_tube (hJ : junctionSmallTarget) {n : ℕ} (sign : Fin n → Bool) (k : Fin n)
    (ε₀ : ℝ) (hε₀ : 0 < ε₀) : Nonempty (PreparedTube sign k ε₀) := by
  obtain ⟨ρ, b, P, hδρ, hρ, hout, hε, hdisk⟩ := prepare_small_tube hJ sign k ε₀ (controlRadius (sign k) / 2) hε₀
    (div_pos (controlRadius_pos (sign k)) (by norm_num))
  exact ⟨⟨ρ, b, P, hδρ, hρ, hout, hε, hdisk⟩⟩

def chosenTube (hJ : junctionSmallTarget) {n : ℕ} (sign : Fin n → Bool) (k : Fin n)
    (ε₀ : ℝ) (hε₀ : 0 < ε₀) : PreparedTube sign k ε₀ :=
  Classical.choice (exists_prepared_tube hJ sign k ε₀ hε₀)

/-- All coordinate membership fields are now produced, not assumed. -/
def PreparedTube.coordinates {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) : PieceParameters sign k where
  ε := T.small.data.ε
  ε_pos := T.small.data.ε_pos
  η := T.small.data.η
  η_pos := T.small.data.η_pos
  η_small := T.small.data.η_small
  κ := T.small.data.κ
  lam := T.small.data.lam
  profile := T.small.data.profile
  small := T.small.data.ε_small
  fits := T.small.data.cone_fits
  outside_width := (T.disk_lt.trans T.rho_out).le
  cone_mem := fun j q hq hlo hhi => cone_membership T.small T.small.eta_bound j q hq hlo hhi

def producedMap (hJ : junctionSmallTarget) {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (N : ℕ)
    (ε₀ : ℝ) (hε₀ : 0 < ε₀) := pieceMap (chosenTube hJ sign k ε₀ hε₀).coordinates N

end PCA2
end Poincare4D.ParentCollarLead
