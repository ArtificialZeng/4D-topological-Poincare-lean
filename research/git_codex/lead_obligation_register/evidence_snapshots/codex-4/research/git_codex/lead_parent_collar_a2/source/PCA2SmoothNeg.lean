import PCA2SmallChoice
import PCA2Smooth

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
namespace PCA2
open ThreeStageSmoothAtlas

/-- Exactly both canonical block transition directions, for the actual chosen map only. -/
def SmoothNegProduced (hJ : junctionSmallTarget) : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (τ₀ : ℝ) (i : Option (FiniteKinkPorts.Label n)),
    compatOn (fun p : negWindow (ExplicitFiniteGeneratorTubes.radius sign k)
        (chosenTube hJ sign k ε₀ hε₀).coordinates.ε τ₀ => producedMap hJ sign k N ε₀ hε₀ p)
      (fun p : blockSrc i => (blockMap sign i p : FiniteKinkPlumbing.Space sign)) ∧
    compatOn (fun p : blockSrc i => (blockMap sign i p : FiniteKinkPlumbing.Space sign))
      (fun p : negWindow (ExplicitFiniteGeneratorTubes.radius sign k)
        (chosenTube hJ sign k ε₀ hε₀).coordinates.ε τ₀ => producedMap hJ sign k N ε₀ hε₀ p)

/-- Forward local polar smoothness for each actually chosen window; no substitute inverse chart is claimed. -/
theorem prepared_local_smooth {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (τ₀ : ℝ) :
    ContDiffOn ℝ ∞ (fun q => collarRealR (sign k) T.coordinates.lam (toCollar q))
      (negWindow (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε τ₀) :=
  local_polar_contDiffOn_negWindow (sign k) T.coordinates.lam
    (ExplicitFiniteGeneratorTubes.radius_pos sign k) T.coordinates.profile T.coordinates.small τ₀

end PCA2
end Poincare4D.ParentCollarLead
