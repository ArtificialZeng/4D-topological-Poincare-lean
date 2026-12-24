import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_16_PunctureSheetTransport4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The exact graph crossing and the spherical complement determine
clearance of the punctured open core from the entire closed retained
shell. The equality-radius case is excluded by the literal boundary
parametrization and injectivity, not by a strict-radius approximation. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

theorem cdx25B2_puncture_interior_avoids_closed_patch
    (σ : ClosedD2 → SphereS2) (hσ : Injective σ)
    (γ : Euc 2 → Euc 3) {R : ℝ} (hR : 0 < R)
    (hRange : ∀ u : ClosedD2, (σ u).1 ∉ γ '' Metric.ball (0 : Euc 2) R)
    (hBoundary : ∀ u : ClosedD2, ‖(u : Euc 2)‖ = 1 → (σ u).1 = γ (R • u.1))
    (u : ClosedD2) (hu : ‖(u : Euc 2)‖ < 1)
    (v : Euc 2) (hv : ‖v‖ ≤ R) :
    (σ u).1 ≠ γ v := by
  intro he
  rcases lt_or_eq_of_le hv with hv' | hv'
  · exact hRange u ⟨v,mem_ball_zero_iff.mpr hv',he.symm⟩
  · let a := R⁻¹ • v
    have ha : ‖a‖ = 1 := by
      dsimp [a]
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le),hv',inv_mul_cancel₀ hR.ne']
    let w : ClosedD2 := ⟨a,mem_closedBall_zero_iff.mpr ha.le⟩
    have hRw : R • w.1 = v := by
      change R • (R⁻¹ • v) = _
      rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul]
    have hσeq : σ u = σ w := Subtype.ext (he.trans ((hBoundary w ha).trans (congrArg γ hRw)).symm)
    have h := hσ hσeq
    rw [h] at hu
    rw [show ‖(w : Euc 2)‖ = 1 from ha] at hu
    exact lt_irrefl _ hu

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}

/-- The open core of the punctured sphere clears even the *closed*
retained-base disk times the full closed normal disk of radius R. -/
theorem cdx25B2_punctured_core_clear_shell
    (G : CInfFramedSphere M K) (D : SmoothCap4D b)
    (σ : ClosedD2 → SphereS2) (hσ : Injective σ)
    (hCore : ∀ q, D.disc.core q = G.core (σ q))
    (γ : Euc 2 → Euc 3) {R : ℝ} (hR : 0 < R)
    (hRange : ∀ u : ClosedD2, (σ u).1 ∉ γ '' Metric.ball (0 : Euc 2) R)
    (hBoundary : ∀ u : ClosedD2, ‖(u : Euc 2)‖ = 1 → (σ u).1 = γ (R • u.1))
    (A : Set (Euc 2)) (Fstr : Euc4 → M)
    (hGraph : ∀ (q : SphereS2) (u v : Euc 2), u ∈ A → ‖v‖ ≤ R →
      G.core q = Fstr (euc2ProdToEuc4 (u,v)) → q.1 = γ v) :
    Disjoint (D.disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      (Fstr '' (euc2ProdToEuc4 '' (A ×ˢ Metric.closedBall (0 : Euc 2) R))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q,hq,rfl⟩ ⟨_,⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩,he⟩
  exact cdx25B2_puncture_interior_avoids_closed_patch σ hσ γ hR hRange hBoundary q
    (mem_ball_zero_iff.mp hq) v (mem_closedBall_zero_iff.mp hv)
    (hGraph (σ q) u v hu (mem_closedBall_zero_iff.mp hv) ((hCore q).symm.trans he.symm))

#print axioms cdx25B2_puncture_interior_avoids_closed_patch
#print axioms cdx25B2_punctured_core_clear_shell
end Poincare4DModern.Core
