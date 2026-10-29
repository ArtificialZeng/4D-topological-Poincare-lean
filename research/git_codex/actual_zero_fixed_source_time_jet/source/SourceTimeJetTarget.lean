import FootProductIsotopyMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualZeroFixedSourceTimeJet
open Set Function Filter Metric Topology
open scoped ContDiff

def sourceTimeSubstitution (Phi : ℝ × (ℂ × ℂ) → ℂ × ℂ)
    (kappa : ℝ × ℂ → ℝ) (q : ℝ × (ℂ × ℂ)) : ℂ × ℂ :=
  Phi (kappa (q.1,q.2.1),q.2)

/-- OPEN-time zero-fixed families preserve their complete source zero jet
under source-dependent time substitution. -/
structure SourceTimeZeroJet (Phi : ℝ × (ℂ × ℂ) → ℂ × ℂ)
    (kappa : ℝ × ℂ → ℝ) (J : Set ℝ) (O : Set ℂ) (rho : ℝ) where
  joint_smooth : ContDiffOn ℝ ∞ (sourceTimeSubstitution Phi kappa)
    (univ ×ˢ (O ×ˢ ball (0:ℂ) rho))
  zero : ∀ (s : ℝ), ∀ z ∈ O, sourceTimeSubstitution Phi kappa (s,(z,0)) = (z,0)
  complete_jet : ∀ (s : ℝ), ∀ z ∈ O,
    fderiv ℝ (fun p => sourceTimeSubstitution Phi kappa (s,p)) (z,0) =
      fderiv ℝ (fun p => Phi (kappa (s,z),p)) (z,0)
  derivative_invertible :
    (∀ t ∈ J, ∀ z ∈ O, (fderiv ℝ (fun p => Phi (t,p)) (z,0)).IsInvertible) →
    ∀ (s : ℝ), ∀ z ∈ O,
      (fderiv ℝ (fun p => sourceTimeSubstitution Phi kappa (s,p)) (z,0)).IsInvertible
  horizontal :
    (∀ t ∈ J, ∀ z ∈ O, ∀ a : ℂ, fderiv ℝ (fun p => Phi (t,p)) (z,0) (a,0) = (a,0)) →
    ∀ (s : ℝ), ∀ z ∈ O, ∀ a : ℂ,
      fderiv ℝ (fun p => sourceTimeSubstitution Phi kappa (s,p)) (z,0) (a,0) = (a,0)

def sourceTimeZeroJetTarget : Prop :=
  ∀ (J : Set ℝ) (O : Set ℂ) (rho : ℝ)
    (Phi : ℝ × (ℂ × ℂ) → ℂ × ℂ) (kappa : ℝ × ℂ → ℝ),
    IsOpen J → IsOpen O → 0 < rho →
    ContDiffOn ℝ ∞ Phi (J ×ˢ (O ×ˢ ball (0:ℂ) rho)) →
    (∀ t ∈ J, ∀ z ∈ O, Phi (t,(z,0)) = (z,0)) →
    ContDiffOn ℝ ∞ kappa (univ ×ˢ O) → MapsTo kappa (univ ×ˢ O) J →
    Nonempty (SourceTimeZeroJet Phi kappa J O rho)

end Poincare4D.ActualZeroFixedSourceTimeJet
#print axioms Poincare4D.ActualZeroFixedSourceTimeJet.sourceTimeZeroJetTarget
