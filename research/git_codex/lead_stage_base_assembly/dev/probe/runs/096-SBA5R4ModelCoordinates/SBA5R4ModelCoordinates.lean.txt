import SBA5R4ParentModels
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff
namespace Poincare4D.SBA5.R4
open ParentCollarLead ThreeStageSmoothAtlas
open SmoothStageLead
variable {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}

theorem parent_local_model_inverse (P : ParentCollarR2 sign k N) :
    ∃ Q : ℝ × ℝ × ℝ × ℝ → (ℝ × ℂ) × ℝ,
      ∀ q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε,
        ContDiffAt ℝ ∞ (collarCoordR (sign k) P.lam) (toCollar q) ∧
        ContDiffAt ℝ ∞ Q (collarCoordR (sign k) P.lam (toCollar q)) ∧
        Q (collarCoordR (sign k) P.lam (toCollar q)) = toCollar q := by
  obtain ⟨hs,ho,Q,hQ,hleft⟩ := pcollCornerSmoothTarget_holds (sign k) P.lam
    (ExplicitFiniteGeneratorTubes.radius sign k) (1/4) P.κ
    (ExplicitFiniteGeneratorTubes.radius_pos sign k) P.lam_profile (by norm_num) (by norm_num)
  refine ⟨Q,?_⟩
  intro q hq
  have hp := parent_in_regRegion P hq
  exact ⟨hs.contDiffAt ((isOpen_regRegion _ _).mem_nhds hp),
    hQ.contDiffAt (ho.mem_nhds ⟨toCollar q,hp,rfl⟩),hleft _ hp⟩

def outsideModel (negative : Bool) (q : ℂ × ℂ) : ℝ × ℂ × ℝ :=
  (-q.1.im, BoundaryPeriodicOutside.gamma (2 - 2 * q.1.re) q.2.re,
    BoundaryPeriodicFamily.normalAngle negative (2 - 2 * q.1.re) q.2.re q.2.im)

theorem parent_outside_model_inverse (P : ParentCollarR2 sign k N) {q : ℂ × ℂ}
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε)
    (hphase : q.1.re ∈ Icc (1/2 : ℝ) 1) :
    ∃ Q : ℝ × ℂ × ℝ → ℂ × ℂ,
      ContDiffAt ℝ ∞ (outsideModel (sign k)) q ∧
      ContDiffAt ℝ ∞ Q (outsideModel (sign k) q) ∧ Q (outsideModel (sign k) q) = q := by
  obtain ⟨U,hU,hqU,hs,_,ho,Q,hQ,hleft⟩ := pcollA3OutsideTarget_holds (sign k) q hphase
    (hq.1.2.1.trans_le P.ε_small)
  exact ⟨Q,hs.contDiffAt (hU.mem_nhds hqU),hQ.contDiffAt (ho.mem_nhds ⟨q,hqU,rfl⟩),hleft q hqU⟩
end Poincare4D.SBA5.R4
