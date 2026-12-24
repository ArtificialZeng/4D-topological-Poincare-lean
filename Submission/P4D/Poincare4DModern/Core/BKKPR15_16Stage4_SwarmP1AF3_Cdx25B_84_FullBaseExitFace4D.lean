import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_83_PointwiseThreePieceCoreEntry4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The complete outgoing frame, including the normal-disk edge,
fits into any prescribed seam-center neighborhood. The sphere-side
frame and all native radial separation and obstacle avoidance are
retained by taking subsets of the actual annulus images. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

theorem cdx25B_full_base_exit_face_in_ball
    (A : Cdx25B2RegularAnnulus M) (F : Euc4 → M)
    (a b : Euc 2) {δ R T : ℝ} (hδ : 0 < δ) (hT : 0 < T)
    (hPos : dist a b < T/2)
    (hOut : ∀ q : attachingRegion,
      A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        F (euc2ProdToEuc4 (a+δ • q.1.2.1,R • q.1.1.1))) :
    ∃ (δ' : ℝ) (A' : Cdx25B2RegularAnnulus M),
      0 < δ' ∧ δ' ≤ δ ∧ δ' ≤ T/2 ∧
      A'.F '' cdx25B_annulus ⊆ A.F '' cdx25B_annulus ∧
      A'.F '' cdx25B_openAnnulus ⊆ A.F '' cdx25B_openAnnulus ∧
      (∀ q : attachingRegion, A'.F (handleToEuc4 q.1) = A.F (handleToEuc4 q.1)) ∧
      (∀ q : attachingRegion,
        A'.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
          F (euc2ProdToEuc4 (a+δ' • q.1.2.1,R • q.1.1.1))) ∧
      (∀ w : Euc 2, ‖w‖ ≤ 1 → a+δ' • w ∈ Metric.ball b T) := by
  let s := min 1 ((T/2)/δ)
  have hs : 0 < s := lt_min zero_lt_one (div_pos (half_pos hT) hδ)
  have hs1 : s ≤ 1 := min_le_left _ _
  let δ' := δ*s
  have hδ' : 0 < δ' := mul_pos hδ hs
  have hδ'δ : δ' ≤ δ := mul_le_of_le_one_right hδ.le hs1
  have hδ'T : δ' ≤ T/2 := by
    have h := (le_div_iff₀ hδ).mp (min_le_right (1:ℝ) ((T/2)/δ))
    simpa [δ',mul_comm] using h
  obtain ⟨A',hcl,hop,hO,hI⟩ := cdx25B_relative_regularBaseOuterThin A hs hs1
  refine ⟨δ',A',hδ',hδ'δ,hδ'T,hcl,hop,hI,?_,?_⟩
  · intro q
    let q' : attachingRegion := ⟨(q.1.1,⟨s • q.1.2.1,mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_of_nonneg hs.le]
      exact (mul_le_of_le_one_right hs.le (mem_closedBall_zero_iff.mp q.1.2.2)).trans hs1)⟩),q.2⟩
    rw [hO]
    change A.F (euc2ProdToEuc4 ((3/2:ℝ) • q'.1.1.1,q'.1.2.1)) = _
    rw [hOut q']
    simp [q',δ',smul_smul]
  · intro w hw
    rw [Metric.mem_ball,dist_eq_norm]
    have heq : a+δ' • w-b = (a-b)+δ' • w := by abel
    rw [heq]
    have h := norm_add_le (a-b) (δ' • w)
    rw [norm_smul,Real.norm_of_nonneg hδ'.le] at h
    rw [dist_eq_norm] at hPos
    linarith [mul_le_of_le_one_right hδ'.le hw]

#print axioms cdx25B_full_base_exit_face_in_ball
end Poincare4DModern.Core
