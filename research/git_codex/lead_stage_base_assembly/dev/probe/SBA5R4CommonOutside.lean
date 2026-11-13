import SBA5R4CertifiedCommon
noncomputable section
set_option autoImplicit false
namespace Poincare4D.SBA5.R4
open ParentCollarLead ThreeStageSmoothAtlas SmoothStageLead
open GlobalSelfPlumbing (Ambient)

theorem boundaryOutsideCaseTargetR4_iff_restrictions : BoundaryOutsideCaseTargetR4 ↔
    ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (P : ParentCollarR2 sign k N),
      ParentJunctionCertified P → ∀ (τ : ℝ) (e : SBase.Chart sign), R2.A1Shape sign e →
      ∀ q : Ambient, q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε →
      q.1.im = 0 → (1/2 : ℝ) ≤ q.1.re → q.1.re ≤ 1 →
      P.G q ∈ (rawParentChart P τ).source → P.G q ∈ e.source →
      ∃ U : Set (SBase.Block sign), IsOpen U ∧ P.G q ∈ U ∧ Compat ((rawParentChart P τ).restr U) e := by
  constructor
  · intro h n sign k N P hP τ e he q hq hz hleft hright hs ht
    exact (common_boundary_iff_neighborhood P τ e (P.G q) hs).mp
      (h n sign k N P hP τ e he q hq hz hleft hright hs ht)
  · intro h n sign k N P hP τ e he q hq hz hleft hright hs ht
    exact (common_boundary_iff_neighborhood P τ e (P.G q) hs).mpr
      (h n sign k N P hP τ e he q hq hz hleft hright hs ht)

theorem common_from_outside_coordinates {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}
    (P : ParentCollarR2 sign k N) (τ : ℝ) (e : SBase.Chart sign) (x : SBase.Block sign)
    (U : Set (SBase.Block sign)) (hU : IsOpen U) (hx : x ∈ U)
    (hs : x ∈ (rawParentChart P τ).source)
    (A : SBase.OutsideCoordinates sign ((rawParentChart P τ).restr U))
    (B : SBase.OutsideCoordinates sign e) : HasCommonBoundaryChart P τ e x := by
  apply (common_boundary_iff_neighborhood P τ e x hs).mpr
  exact ⟨U,hU,hx,SBase.outside_coordinates_compat sign A B⟩
theorem boundaryOutsideCaseTargetR4_of_interior_and_cone
    (hInterior : ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (P : ParentCollarR2 sign k N),
      ParentJunctionCertified P → ∀ (τ : ℝ) (e : SBase.Chart sign), R2.A1Shape sign e →
      ∀ q : Ambient, q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε →
      q.1.im = 0 → (1/2 : ℝ) < q.1.re → q.1.re < 1 →
      P.G q ∈ (rawParentChart P τ).source → P.G q ∈ e.source → HasCommonBoundaryChart P τ e (P.G q))
    (hCone : BoundaryConeCaseTargetR4) : BoundaryOutsideCaseTargetR4 := by
  intro n sign k N P hP τ e he q hq hz hleft hright hs ht
  by_cases hl : (1/2 : ℝ) < q.1.re
  · by_cases hr : q.1.re < 1
    · exact hInterior n sign k N P hP τ e he q hq hz hl hr hs ht
    · have hphase : q.1.re = 1 := le_antisymm hright (le_of_not_gt hr)
      have hnorm : (normalizeParentPhase q).1.re = 0 := by simp [normalizeParentPhase,hphase]
      have hmap := normalizeParentPhase_map P hq
      have h := hCone n sign k N P hP τ e he (normalizeParentPhase q) false
        ((normalizeParentPhase_mem _ _ _).mpr hq) hz
        (by simp [jSide,jTau,hnorm]) (by simpa [jSide,jTau,hnorm] using P.η₀_pos)
        (by simpa only [hmap] using hs) (by simpa only [hmap] using ht)
      simpa only [hmap] using h
  · have hphase : q.1.re = 1/2 := le_antisymm (le_of_not_gt hl) hleft
    exact hCone n sign k N P hP τ e he q true hq hz
      (by simp [jSide,jTau,hphase]) (by simpa [jSide,jTau,hphase] using P.η₀_pos) hs ht
end Poincare4D.SBA5.R4
