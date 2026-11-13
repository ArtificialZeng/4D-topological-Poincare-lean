import SBA5R4CertifiedCommon
noncomputable section
set_option autoImplicit false
namespace Poincare4D.SBA5.R4
open ParentCollarLead ThreeStageSmoothAtlas SmoothStageLead
open GlobalSelfPlumbing (Ambient)

theorem boundaryConeCaseTargetR4_iff_restrictions : BoundaryConeCaseTargetR4 ↔
    ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (P : ParentCollarR2 sign k N),
      ParentJunctionCertified P → ∀ (τ : ℝ) (e : SBase.Chart sign), R2.A1Shape sign e →
      ∀ (q : Ambient) (j : Bool), q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε →
      q.1.im = 0 → 0 ≤ jSide j * (q.1.re-jTau j) → jSide j * (q.1.re-jTau j) < P.η₀ →
      P.G q ∈ (rawParentChart P τ).source → P.G q ∈ e.source →
      ∃ U : Set (SBase.Block sign), IsOpen U ∧ P.G q ∈ U ∧ Compat ((rawParentChart P τ).restr U) e := by
  constructor
  · intro h n sign k N P hP τ e he q j hq hz hleft hright hs ht
    exact (common_boundary_iff_neighborhood P τ e (P.G q) hs).mp
      (h n sign k N P hP τ e he q j hq hz hleft hright hs ht)
  · intro h n sign k N P hP τ e he q j hq hz hleft hright hs ht
    exact (common_boundary_iff_neighborhood P τ e (P.G q) hs).mpr
      (h n sign k N P hP τ e he q j hq hz hleft hright hs ht)

theorem common_from_port_coordinates {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}
    (P : ParentCollarR2 sign k N) (τ : ℝ) (e : SBase.Chart sign) (x : SBase.Block sign)
    (a : FiniteKinkPorts.Label n) (U : Set (SBase.Block sign)) (hU : IsOpen U) (hx : x ∈ U)
    (hs : x ∈ (rawParentChart P τ).source)
    (A : SBase.FullPortCoordinates sign a ((rawParentChart P τ).restr U))
    (B : SBase.FullPortCoordinates sign a e) : HasCommonBoundaryChart P τ e x := by
  apply (common_boundary_iff_neighborhood P τ e x hs).mpr
  exact ⟨U,hU,hx,SBase.fullPort_coordinates_compat sign a A B⟩
end Poincare4D.SBA5.R4
