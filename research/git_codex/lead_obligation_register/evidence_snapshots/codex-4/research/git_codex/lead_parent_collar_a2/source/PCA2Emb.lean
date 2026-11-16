import PCA2SmallChoice
import PCA2Embedding

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
namespace PCA2

/-- Exactly the still-open relative block embeddings, only for chosenTube outputs. -/
def EmbProduced (hJ : junctionSmallTarget) : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀) (τ₀ : ℝ),
    IsOpenEmbedding (fun q :
      (parentSide (ExplicitFiniteGeneratorTubes.radius sign k) (chosenTube hJ sign k ε₀ hε₀).coordinates.ε ∩
        SmoothStageLead.phaseWindow τ₀ : Set (ℂ × ℂ)) => producedMap hJ sign k N ε₀ hε₀ q)

/-- The full negative polar-box open embedding is already obtained for every actual preparation.
The passage to the block and the closed core is the remaining EmbProduced input. -/
theorem prepared_polar_embedding {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) :
    IsOpenEmbedding (fun q : junctionNeg j (ExplicitFiniteGeneratorTubes.radius sign k) T.ρ T.coordinates.η =>
      jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η q) :=
  (uniform_neg_chart T.small.data j).1

end PCA2
end Poincare4D.ParentCollarLead
