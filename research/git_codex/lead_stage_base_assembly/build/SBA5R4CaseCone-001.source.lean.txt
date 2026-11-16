import SBA5R4PortModelPoint
noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.SBA5.R4
open SmoothStageLead ThreeStageSmoothAtlas ParentCollarLead
open GlobalSelfPlumbing (Ambient normalRadius)
variable {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}

theorem common_cone_from_centered_record (P : ParentCollarR2 sign k N) (τ : ℝ)
    (q : Ambient) (j : Bool)
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε) (hz : q.1.im = 0)
    (hl : 0 ≤ jSide j * (q.1.re-jTau j)) (hr : jSide j * (q.1.re-jTau j) < P.η₀)
    (e : SBase.Chart sign) (he : R2.A1Shape sign e)
    (U : Set (SBase.Block sign)) (hU : IsOpen U) (hxU : P.G q ∈ U)
    (A : SBase.FullPortCoordinates sign (k,j) ((rawParentChart P q.1.re).restr U)) :
    HasCommonBoundaryChart P τ e (P.G q) := by
  apply common_boundary_from_centered_phase P τ e q hq
  obtain ⟨hreg,hg⟩ := P.cone_formula j q ⟨hq.1,RevPC.parentPiece_im hq⟩ (parent_regular P hq) hl hr
  let p : cReg (k,j) := ⟨_,hreg⟩
  have hb : cdisk sign (k,j) p ∈ FiniteKinkBoundary.boundarySet sign := by
    rw [← hg]
    exact (P.boundary q ⟨hq.1,RevPC.parentPiece_im hq⟩).mpr hz
  have hn : ‖p.val.2‖ = normalRadius := by
    apply le_antisymm p.property.2.2
    by_contra h
    exact ((cdisk_interior_iff sign (k,j) p).mpr (lt_of_not_ge h)) hb
  rw [hg]
  exact common_from_fullPort_record P q.1.re e he (k,j) p hn U hU (hg ▸ hxU)
    (hg ▸ parent_center_source P q hq) A

theorem boundaryConeCaseTargetR4_of_records
    (hrecords : ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (P : ParentCollarR2 sign k N),
      ParentJunctionCertified P → ∀ (q : Ambient) (j : Bool),
      q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε → q.1.im = 0 →
      0 ≤ jSide j * (q.1.re-jTau j) → jSide j * (q.1.re-jTau j) < P.η₀ →
      ∃ U : Set (SBase.Block sign), ∃ hU : IsOpen U, P.G q ∈ U ∧
        Nonempty (SBase.FullPortCoordinates sign (k,j) ((rawParentChart P q.1.re).restr U))) :
    BoundaryConeCaseTargetR4 := by
  intro n sign k N P hP τ e he q j hq hz hl hr hs ht
  obtain ⟨U,hU,hxU,⟨A⟩⟩ := hrecords n sign k N P hP q j hq hz hl hr
  exact common_cone_from_centered_record P τ q j hq hz hl hr e he U hU hxU A
end Poincare4D.SBA5.R4
