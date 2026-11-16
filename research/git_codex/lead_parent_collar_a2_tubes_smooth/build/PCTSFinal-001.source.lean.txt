import PCTSMain4
import PCEGlue
import PCJJunctionSmall4
import PCA2Certified
import OGIMain
import PCA2InjFinal

/-! Accepted-theorem compositions. The unresolved injection cases stay explicit. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ParentCollarLead

/-- Certified A2 from actual fundamental injectivity alone. -/
theorem pcollA2CertifiedTargetR2_of_injectivity
    (hI : PCA2.FundamentalInjectivityProduced junctionSmallTarget_holds) :
    pcollA2CertifiedTargetR2 :=
  pcollA2CertifiedTargetR2_of_junctionSmall junctionSmallTarget_holds
    (offTubesAnnulusProduced_of_inj junctionSmallTarget_holds hI) hI
    (PCE.embProduced_of_inj junctionSmallTarget_holds hI)
    (smoothNegProduced_of_inj junctionSmallTarget_holds hI)

/-- Ordinary A2 with the same sole injectivity input. -/
theorem pcollA2TargetR2_of_injectivity
    (hI : PCA2.FundamentalInjectivityProduced junctionSmallTarget_holds) :
    pcollA2TargetR2 :=
  pcollA2TargetR2_of_junctionSmall_inj_emb junctionSmallTarget_holds hI
    (PCE.embProduced_of_inj junctionSmallTarget_holds hI)

theorem fundamentalInjectivityProduced_of_remaining
    (hR : PCA2.RemainingInjectionCases junctionSmallTarget_holds) :
    PCA2.FundamentalInjectivityProduced junctionSmallTarget_holds :=
  PCA2.fundamentalInjectivityProduced_of_remaining_cases junctionSmallTarget_holds hR

theorem pcollA2CertifiedTargetR2_of_remaining
    (hR : PCA2.RemainingInjectionCases junctionSmallTarget_holds) :
    pcollA2CertifiedTargetR2 :=
  pcollA2CertifiedTargetR2_of_injectivity (fundamentalInjectivityProduced_of_remaining hR)

theorem pcollA2TargetR2_of_remaining
    (hR : PCA2.RemainingInjectionCases junctionSmallTarget_holds) : pcollA2TargetR2 :=
  pcollA2TargetR2_of_injectivity (fundamentalInjectivityProduced_of_remaining hR)

section ThreeCases
variable
    (core_other : ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ)
      (ε₀ : ℝ) (hε₀ : 0 < ε₀),
      PCA2.CoreOtherCase (PCA2.chosenTube junctionSmallTarget_holds sign k ε₀ hε₀) N)
    (cone_local : ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ)
      (ε₀ : ℝ) (hε₀ : 0 < ε₀),
      PCA2.ConeLocalRemainingCase (PCA2.chosenTube junctionSmallTarget_holds sign k ε₀ hε₀) N)
    (cone_far : ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ)
      (ε₀ : ℝ) (hε₀ : 0 < ε₀),
      PCA2.ConeFarOutsideCase (PCA2.chosenTube junctionSmallTarget_holds sign k ε₀ hε₀) N)

include core_other cone_local cone_far

/-- The accepted gamma theorem discharges the fourth, outside-diagonal field. -/
theorem remainingInjectionCases_of_three :
    PCA2.RemainingInjectionCases junctionSmallTarget_holds :=
  { core_other := core_other
    cone_local := cone_local
    cone_far := cone_far
    outside := fun _ _ _ _ _ _ =>
      PCA2.outsideDiagonal_of_gamma PCA2.outsideGammaInjective_holds _ _ }

theorem fundamentalInjectivityProduced_of_three_cases :
    PCA2.FundamentalInjectivityProduced junctionSmallTarget_holds :=
  fundamentalInjectivityProduced_of_remaining
    (remainingInjectionCases_of_three core_other cone_local cone_far)

theorem pcollA2CertifiedTargetR2_of_three_cases : pcollA2CertifiedTargetR2 :=
  pcollA2CertifiedTargetR2_of_injectivity
    (fundamentalInjectivityProduced_of_three_cases core_other cone_local cone_far)

theorem pcollA2TargetR2_of_three_cases : pcollA2TargetR2 :=
  pcollA2TargetR2_of_injectivity
    (fundamentalInjectivityProduced_of_three_cases core_other cone_local cone_far)

end ThreeCases
end Poincare4D.ParentCollarLead
