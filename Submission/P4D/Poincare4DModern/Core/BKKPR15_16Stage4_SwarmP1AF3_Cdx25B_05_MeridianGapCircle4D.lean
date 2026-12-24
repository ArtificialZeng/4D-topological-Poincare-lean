import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B0_Sub25ChildBAssembly4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact common meridian circle of the pinched-shell exit and the first
leg of the S31C corridor. This is a model-level statement; it does not
assume that a path of circles automatically has a globally embedded framing. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Every normal direction is attained by the pinched B-core exit at
the same radial parameter. Both choices of shell partner and of reflection
are included. -/
theorem cdx25B_gap_circle_mem_exit
    (isB sgn : Bool) {τ φ s ε_s ε_t0 ε_t1 δ_exit r_gap : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1)
    (hd : δ_exit ≤ 1 / 16)
    (hrlo : 1 + ε_s - (1 + δ_exit) * ε_t0 < r_gap)
    (hrhi : r_gap < 1 + ε_s - ε_t0)
    {u : Euc 2} (hu : ‖u‖ = 1) :
    torusThickMap (s31cMerTubeTorusPt isB τ φ).1
      (s31cMerTubeTorusPt isB τ φ).2 (r_gap • u) ∈
      s31cShellExitOpenSet isB τ φ s ε_s ε_t0 ε_t1 sgn δ_exit := by
  let t : ℝ := (1 + ε_s - r_gap) / ε_t0 - 1
  have he : ε_t0 ≠ 0 := hp.hεt0_pos.ne'
  have ht_eq : (1 + t) * ε_t0 = 1 + ε_s - r_gap := by
    dsimp [t]; field_simp; ring
  have ht0 : 0 < t := by nlinarith [hp.hεt0_pos]
  have htD : t ≤ δ_exit := by
    by_contra h
    have hm := mul_lt_mul_of_pos_right (show 1 + δ_exit < 1 + t by linarith) hp.hεt0_pos
    linarith
  let w : Euc 2 := (1 + t) • torusAntiE0
  have hw0 : w 0 = -(1 + t) := by simp [w, torusAntiE0]
  have hw1 : w 1 = 0 := by simp [w, torusAntiE0]
  have hw0b : |w 0| < 2 := by
    rw [hw0, abs_neg, abs_of_nonneg (by linarith : 0 ≤ 1 + t)]
    linarith
  have hw1b : |w 1| < 2 := by rw [hw1]; norm_num
  have hwr0 : (tgReflY2D (!sgn) w) 0 = -(1 + t) := by simpa [tgReflY2D] using hw0
  have hwr1 : (tgReflY2D (!sgn) w) 1 = 0 := by cases sgn <;> simp [tgReflY2D, hw1]
  have hrad : 1 + ε_s + ε_t0 * (tgReflY2D (!sgn) w) 0 = r_gap := by rw [hwr0]; linarith
  have hangle : τ + ε_t1 * (tgReflY2D (!sgn) w) 1 = τ := by rw [hwr1]; ring
  let v : Euc 2 := if isB then -(rotAngle2D (-s) u) else rotAngle2D (-s) u
  have hv : ‖v‖ = 1 := by dsimp [v]; cases isB <;> simp [norm_rotAngle2D, hu]
  obtain ⟨a, ha, hap⟩ := s2bPinch2D_surj_sphere hv
  refine ⟨torusThickMap torusAntiE0 a w, ?_, ?_⟩
  · refine ⟨a, 0, t, ha, by simp, ht0, htD, ?_⟩
    simp [w, rotAngle2D_zero]
  · unfold s2bShellPinched
    rw [s2bPinchTorus_on_thick hw1b, hap]
    cases isB
    · change s2bShellMidA τ φ s ε_s ε_t0 ε_t1 sgn (torusThickMap torusAntiE0 v w) = _
      rw [s2bShellMidA_on_thick _ _ _ _ _ _ sgn norm_torusAntiE0 hv hw0b hw1b, hrad, hangle]
      have hneg : -torusAntiE0 = torusBaseE0 := by ext i; fin_cases i <;> simp [torusAntiE0, torusBaseE0]
      have hrot : rotAngle2D s v = u := by
        dsimp [v]
        rw [← rotAngle2D_add, add_neg_cancel, rotAngle2D_zero]
      simp [s31cMerTubeTorusPt, hneg, hrot]
    · change s2bShellMidB τ φ s ε_s ε_t0 ε_t1 sgn (torusThickMap torusAntiE0 v w) = _
      rw [s2bShellMidB_on_thick _ _ _ _ _ _ sgn norm_torusAntiE0 hv hw0b hw1b, hrad, hangle]
      have hneg : -torusAntiE0 = torusBaseE0 := by ext i; fin_cases i <;> simp [torusAntiE0, torusBaseE0]
      have hrot : rotAngle2D s v = -u := by
        dsimp [v]
        have hh : rotAngle2D s (-(rotAngle2D (-s) u)) = -(rotAngle2D s (rotAngle2D (-s) u)) := by
          ext i; fin_cases i <;> simp [rotAngle2D] <;> ring
        rw [hh, ← rotAngle2D_add, add_neg_cancel, rotAngle2D_zero]
      simp [s31cMerTubeTorusPt, hneg, hrot, neg_smul]

/-- The first leg really contains the same complete circle. -/
theorem cdx25B_gap_circle_mem_path
    (isB : Bool) {τ φ r_gap r_cross r_seam : ℝ} (hτ : τ ≤ 7 / 64)
    {u : Euc 2} (hu : ‖u‖ = 1) :
    torusThickMap (s31cMerTubeTorusPt isB τ φ).1
      (s31cMerTubeTorusPt isB τ φ).2 (r_gap • u) ∈
      s31cMerTubeModelPath isB τ φ r_gap r_cross r_seam := by
  exact ⟨τ, φ, r_gap, u, hu, rfl, Or.inl ⟨⟨le_rfl, hτ⟩, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩⟩

/-- No connectivity assumption between the two model legs is needed:
their intersection contains the radial gap meridian. -/
theorem cdx25B_exit_path_meet
    (isB sgn : Bool) {τ φ s ε_s ε_t0 ε_t1 δ_exit r_gap r_cross r_seam : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1)
    (hd : δ_exit ≤ 1 / 16)
    (hrlo : 1 + ε_s - (1 + δ_exit) * ε_t0 < r_gap)
    (hrhi : r_gap < 1 + ε_s - ε_t0) :
    (s31cShellExitOpenSet isB τ φ s ε_s ε_t0 ε_t1 sgn δ_exit ∩
      s31cMerTubeModelPath isB τ φ r_gap r_cross r_seam).Nonempty := by
  refine ⟨_, cdx25B_gap_circle_mem_exit isB sgn hp hd hrlo hrhi norm_torusBaseE0,
    cdx25B_gap_circle_mem_path isB ?_ norm_torusBaseE0⟩
  linarith [(abs_le.mp hp.hτ_abs).2]

#print axioms cdx25B_gap_circle_mem_exit
#print axioms cdx25B_gap_circle_mem_path
#print axioms cdx25B_exit_path_meet
end Poincare4DModern.Core
