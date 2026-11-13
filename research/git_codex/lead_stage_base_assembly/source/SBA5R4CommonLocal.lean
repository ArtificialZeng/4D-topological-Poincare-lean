import SBA5R4CertifiedCommon
noncomputable section
set_option autoImplicit false
namespace Poincare4D.SBA5.R4
open ParentCollarLead ThreeStageSmoothAtlas SmoothStageLead
open GlobalSelfPlumbing (Ambient)

theorem boundaryLocalCaseTargetR4_iff_restrictions : BoundaryLocalCaseTargetR4 ↔
    ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (P : ParentCollarR2 sign k N),
      ParentJunctionCertified P → ∀ (τ : ℝ) (e : SBase.Chart sign), R2.A1Shape sign e →
      ∀ q : Ambient, q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε →
      q.1.im = 0 → P.η₀ ≤ q.1.re → q.1.re ≤ 1/2-P.η₀ →
      P.G q ∈ (rawParentChart P τ).source → P.G q ∈ e.source →
      ∃ U : Set (SBase.Block sign), IsOpen U ∧ P.G q ∈ U ∧ Compat ((rawParentChart P τ).restr U) e := by
  constructor
  · intro h n sign k N P hP τ e he q hq hz hleft hright hs ht
    exact (common_boundary_iff_neighborhood P τ e (P.G q) hs).mp
      (h n sign k N P hP τ e he q hq hz hleft hright hs ht)
  · intro h n sign k N P hP τ e he q hq hz hleft hright hs ht
    exact (common_boundary_iff_neighborhood P τ e (P.G q) hs).mpr
      (h n sign k N P hP τ e he q hq hz hleft hright hs ht)
end Poincare4D.SBA5.R4
