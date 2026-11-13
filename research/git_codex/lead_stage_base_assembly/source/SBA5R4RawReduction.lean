import SBA5R4ParentTransport
import SBA5R4ModelCoordinates
noncomputable section
set_option autoImplicit false
namespace Poincare4D.SBA5.R4
open FiniteBranchingPlumbingTower (LevelTree)
open SmoothStageLead ParentCollarLead

theorem rawParentChart_reads {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}
    (P : ParentCollarR2 sign k N) (τ : ℝ) (x : SBase.Block sign)
    (hx : x ∈ (rawParentChart P τ).source) :
    x ∈ FiniteKinkBoundary.boundarySet sign ↔ ((rawParentChart P τ) x).val 0 = 0 := by
  rw [rawParentChart_source] at hx
  obtain ⟨q,hq,rfl⟩ := hx
  rw [rawParentChart_apply P τ q hq]
  rw [P.boundary q ⟨hq.1.1,RevPC.parentPiece_im hq.1⟩]
  simp

theorem parentCompatibilityTargetR4_of_shape_compat
    (hCanon : ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ)
      (P : ParentCollarR2 sign k N), ParentJunctionCertified P → ∀ τ b,
        Compat (rawParentChart P τ) ((SBase.blockPatch sign b).half))
    (hShape : ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ)
      (P : ParentCollarR2 sign k N), ParentJunctionCertified P → ∀ τ e,
        R2.A1Shape sign e → Compat (rawParentChart P τ) e) : ParentCompatibilityTargetR4 := by
  intro hA1 T m s P hP
  obtain ⟨Q⟩ := R2.parentCharts_of_plug s (R3.concreteHalves s P) pcollParentHalfTargetR2_holds
  refine ⟨Q,parent_compat_certified_base_of_raw s P hA1 Q ?_⟩
  intro τ i
  rcases BaseR3.rawFamily_literal T hA1 s.d s.parent i with h | ⟨b,hb⟩
  · exact hShape _ _ _ _ P hP τ _ h
  · rw [hb]
    exact hCanon _ _ _ _ P hP τ b
end Poincare4D.SBA5.R4
