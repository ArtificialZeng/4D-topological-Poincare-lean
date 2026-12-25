import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_31_RelativeSphereFiberChart4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_19_SmoothRetainedStrip4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! The fixed neck point is a separate finite obstacle, not a round hole
that could overlap a puncture. The strip is smooth with uniform width. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private cdx25B_roundDisc_eq from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_19_SmoothRetainedStrip4D

theorem cdx25B_exists_strip_avoid_point
    {n : ℕ} {u : Fin n → Euc 2} {δ : Fin n → ℝ}
    (hδ : ∀ j, 0 < δ j)
    (hroom : ∀ j, ‖u j‖+δ j < 1)
    (hgap : Pairwise fun i j => δ i+δ j < ‖u i-u j‖)
    {a b x : Euc 2} (hab : a ≠ b) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (ha_clear : ∀ j, δ j < ‖a-u j‖) (hb_clear : ∀ j, δ j < ‖b-u j‖)
    (hax : a ≠ x) (hbx : b ≠ x) (hx_clear : ∀ j, δ j < ‖x-u j‖) :
    ∃ (Ψ : SmoothEucDiffeo 2) (y d : ℝ), 0 < d ∧
      Ψ.toEquiv (WithLp.toLp 2 ![-(1/4 : ℝ),y]) = a ∧
      Ψ.toEquiv (WithLp.toLp 2 ![(1/4 : ℝ),y]) = b ∧
      ∀ p : Euc 2, |p 0| ≤ 1/4+d → |p 1-y| ≤ d →
        ‖Ψ.toEquiv p‖ < 1 ∧ Ψ.toEquiv p ≠ x ∧ ∀ j, δ j < ‖Ψ.toEquiv p-u j‖ := by
  let D : Fin n → EmbeddedDisc2D := fun j => EmbeddedDisc2D.ofRoundBall (u j) (hδ j)
  have hD (j : Fin n) : (D j).disc = Metric.closedBall (u j) (δ j) := cdx25B_roundDisc_eq _ _
  have hsub (j : Fin n) : (D j).disc ⊆ OpenD2 := by
    intro z hz
    rw [hD,Metric.mem_closedBall,dist_eq_norm] at hz
    have h := norm_add_le (z-u j) (u j)
    rw [sub_add_cancel] at h
    exact mem_ball_zero_iff.mpr (by linarith [hroom j])
  have hpw : Pairwise fun i j => Disjoint (D i).disc (D j).disc := by
    intro i j hij
    rw [hD,hD,Set.disjoint_left]
    intro z hi hj
    rw [Metric.mem_closedBall,dist_eq_norm] at hi hj
    have h := norm_add_le (u i-z) (z-u j)
    rw [sub_add_sub_cancel,norm_sub_rev (u i) z] at h
    linarith [hgap hij]
  have havoid (z : Euc 2) (hz : ∀ j, δ j < ‖z-u j‖) (j : Fin n) : z ∉ (D j).disc := by
    rw [hD,Metric.mem_closedBall,dist_eq_norm]
    exact not_le_of_gt (hz j)
  have hDZ (j : Fin n) : Disjoint (D j).disc {x} := by
    rw [Set.disjoint_left]
    intro z hz hx
    have he : z = x := hx
    subst z
    exact havoid x hx_clear j hz
  obtain ⟨Φ,y,d,hd,hΦ,hΦinv,_,ha',hb',hstrip⟩ :=
    exists_arc_avoiding_disjoint_closedDiscs_openD2 a b hab (mem_ball_zero_iff.mpr ha)
      (mem_ball_zero_iff.mpr hb) (Z := {x}) (finite_singleton x) hax hbx
      D hsub hpw (fun j => ⟨havoid a ha_clear j,havoid b hb_clear j⟩) hDZ
  let Ψ : SmoothEucDiffeo 2 := ⟨Φ.toEquiv,hΦ,hΦinv⟩
  refine ⟨Ψ,y,d,hd,ha',hb',fun p hp hq => ?_⟩
  obtain ⟨hn,hx,hh⟩ := hstrip p hp hq
  refine ⟨mem_ball_zero_iff.mp hn,hx,fun j => ?_⟩
  have hj := hh j
  rw [hD,Metric.mem_closedBall,dist_eq_norm] at hj
  exact lt_of_not_ge hj

#print axioms cdx25B_exists_strip_avoid_point
end Poincare4DModern.Core
