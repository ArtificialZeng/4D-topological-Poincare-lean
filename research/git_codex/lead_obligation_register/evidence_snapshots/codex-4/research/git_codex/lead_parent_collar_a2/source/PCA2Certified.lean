import PCA2MainS
import PCA2Main
import SBA5R4Certified

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ParentCollarLead
namespace PCA2

/-- Reuse the accepted collar constructor on the same actual chosen preparation. -/
def producedCollar (hJ : junctionSmallTarget)
    (hT : OffTubesAnnulusProduced hJ) (hI : FundamentalInjectivityProduced hJ)
    (hE : EmbProduced hJ) (hS : SmoothNegProduced hJ)
    {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ParentCollarR2 sign k N :=
  let T := chosenTube hJ sign k ε₀ hε₀
  collar_of_residual T.coordinates N T.small.data.ε_lt {
    inj := fun q hq q' hq' heq => inj_of_fundamental hJ hI sign k N ε₀ hε₀ q q' hq hq' heq
    emb := hE n sign k N ε₀ hε₀
    boundary := fun q hq => pieceMap_boundary T N q hq
    off_tubes := fun q hq count k' a heq => off_tubes_of_annulus hJ hT sign k N ε₀ hε₀ q hq count k' a heq
    off_outer := fun q hq a => pieceMap_off_outer T.coordinates N q hq a
    smooth_neg := hS n sign k N ε₀ hε₀ }

/-- The certificate uses the collar's own cutoff/profile and the preparation's actual extended radius. -/
theorem producedCollar_certified (hJ : junctionSmallTarget)
    (hT : OffTubesAnnulusProduced hJ) (hI : FundamentalInjectivityProduced hJ)
    (hE : EmbProduced hJ) (hS : SmoothNegProduced hJ)
    {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ParentJunctionCertified (producedCollar hJ hT hI hE hS sign k N ε₀ hε₀) := by
  let T := chosenTube hJ sign k ε₀ hε₀
  exact ⟨T.ρ, T.disk_lt, T.rho_lt, T.small.data.good⟩

end PCA2
open PCA2

/-- Certified A2, with exactly the five hypotheses of the accepted noncertified conditional. -/
theorem pcollA2CertifiedTargetR2_of_junctionSmall
    (hJ : junctionSmallTarget)
    (hT : OffTubesAnnulusProduced hJ)
    (hI : FundamentalInjectivityProduced hJ)
    (hE : EmbProduced hJ)
    (hS : SmoothNegProduced hJ) : pcollA2CertifiedTargetR2 := by
  intro n sign k N ε₀ hε₀
  exact ⟨producedCollar hJ hT hI hE hS sign k N ε₀ hε₀,
    (chosenTube hJ sign k ε₀ hε₀).epsilon_le,
    producedCollar_certified hJ hT hI hE hS sign k N ε₀ hε₀⟩

end Poincare4D.ParentCollarLead
