import PCollStatementsR2
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff
namespace Poincare4D.ParentCollarLead

def ParentJunctionCertified {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}
    (P : ParentCollarR2 sign k N) : Prop :=
  ∃ ρ : ℝ, ExplicitFiniteGeneratorTubes.radius sign k + P.ε < ρ ∧ ρ < 1 / 16 ∧ ∀ j : Bool,
    ContDiffOn ℝ ∞ (jPolarR2 (sign k) j P.lam P.η₀)
      (jBoxR2 j (ExplicitFiniteGeneratorTubes.radius sign k) ρ P.η₀) ∧
    InjOn (jPolarR2 (sign k) j P.lam P.η₀)
      (jBoxR2 j (ExplicitFiniteGeneratorTubes.radius sign k) ρ P.η₀ ∩ {q | q.1.im ≤ 0}) ∧
    (∀ q ∈ jBoxR2 j (ExplicitFiniteGeneratorTubes.radius sign k) ρ P.η₀ ∩ {q | q.1.im ≤ 0},
      (fderiv ℝ (jPolarR2 (sign k) j P.lam P.η₀) q).IsInvertible) ∧
    IsOpen (jPolarR2 (sign k) j P.lam P.η₀ ''
      (jBoxR2 j (ExplicitFiniteGeneratorTubes.radius sign k) ρ P.η₀ ∩ {q | q.1.im < 0}))

def pcollA2CertifiedTargetR2 : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ), 0 < ε₀ →
    ∃ P : ParentCollarR2 sign k N, P.ε ≤ ε₀ ∧ ParentJunctionCertified P

theorem pcollA2TargetR2_of_certified : pcollA2CertifiedTargetR2 → pcollA2TargetR2 := by
  intro h n sign k N ε₀ hε₀
  obtain ⟨P,hP,_⟩ := h n sign k N ε₀ hε₀
  exact ⟨P,hP⟩
end Poincare4D.ParentCollarLead
