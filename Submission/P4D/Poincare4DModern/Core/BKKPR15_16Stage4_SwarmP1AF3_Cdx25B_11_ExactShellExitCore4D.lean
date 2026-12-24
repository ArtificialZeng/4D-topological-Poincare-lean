import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_05_MeridianGapCircle4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The complete B-core circle, not just one point, departs along the
radial shell-exit collar with a common time parameter. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

def cdx25B_exitDirection (isB : Bool) (s : ℝ) (u : BoundaryS1) : Euc 2 :=
  rotAngle2D s (if isB then -s2bPinch2D u.1 else s2bPinch2D u.1)

lemma cdx25B_exitDirection_norm (isB : Bool) (s : ℝ) (u : BoundaryS1) :
    ‖cdx25B_exitDirection isB s u‖ = 1 := by
  unfold cdx25B_exitDirection
  rw [norm_rotAngle2D]
  cases isB <;> simp [norm_s2bPinch2D]

def cdx25B_exitCore (isB : Bool) (τ φ s R0 R1 : ℝ)
    (p : unitInterval × BoundaryS1) : Euc4 :=
  torusThickMap (s31cMerTubeTorusPt isB τ φ).1
    (s31cMerTubeTorusPt isB τ φ).2
    (((1 - p.1.1) * R0 + p.1.1 * R1) • cdx25B_exitDirection isB s p.2)

theorem cdx25B_exitCore_source
    (isB sgn : Bool) (τ φ s ε_s ε_t0 ε_t1 R1 : ℝ) (u : BoundaryS1) :
    cdx25B_exitCore isB τ φ s (1 + ε_s - ε_t0) R1 (0,u) =
      s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn
        (torusBasisBMap ⟨(boundaryS1ToD2 u, ⟨0, mem_closedBall_self zero_le_one⟩), u.2⟩) := by
  let q : attachingRegion := ⟨(boundaryS1ToD2 u, ⟨0, mem_closedBall_self zero_le_one⟩), u.2⟩
  have hw0 : (tgReflY2D (!sgn) (rotAngle2D ((1/8 : ℝ) * (q.1.2 : Euc 2) 1) torusAntiE0)) 0 = -1 := by
    simp [q, rotAngle2D_zero, tgReflY2D, torusAntiE0]
  have hw1 : (tgReflY2D (!sgn) (rotAngle2D ((1/8 : ℝ) * (q.1.2 : Euc 2) 1) torusAntiE0)) 1 = 0 := by
    cases sgn <;> simp [q, rotAngle2D_zero, tgReflY2D, torusAntiE0]
  have hrad : 1 + ε_s + ε_t0 * (tgReflY2D (!sgn)
      (rotAngle2D ((1/8 : ℝ) * (q.1.2 : Euc 2) 1) torusAntiE0)) 0 = 1 + ε_s - ε_t0 := by
    rw [hw0]; ring
  have hang : τ + ε_t1 * (tgReflY2D (!sgn)
      (rotAngle2D ((1/8 : ℝ) * (q.1.2 : Euc 2) 1) torusAntiE0)) 1 = τ := by rw [hw1]; ring
  change cdx25B_exitCore isB τ φ s (1 + ε_s - ε_t0) R1 (0,u) =
    s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisBMap q)
  cases isB
  · rw [s2bShellPinchedA_at_basisB]
    dsimp only
    rw [hrad, hang]
    simp [cdx25B_exitCore, cdx25B_exitDirection, s31cMerTubeTorusPt, q, boundaryS1ToD2]
  · rw [s2bShellPinchedB_at_basisB]
    dsimp only
    rw [hrad, hang]
    simp [cdx25B_exitCore, cdx25B_exitDirection, s31cMerTubeTorusPt, q, boundaryS1ToD2]

theorem cdx25B_exitCore_target
    (isB : Bool) (τ φ s R0 R1 : ℝ) (u : BoundaryS1) :
    cdx25B_exitCore isB τ φ s R0 R1 (1,u) =
      torusThickMap (s31cMerTubeTorusPt isB τ φ).1
        (s31cMerTubeTorusPt isB τ φ).2 (R1 • cdx25B_exitDirection isB s u) := by
  simp [cdx25B_exitCore]

theorem cdx25B_exitCore_positive_mem
    (isB sgn : Bool) {τ φ s ε_s ε_t0 ε_t1 δ_exit r_gap : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1)
    (hd : δ_exit ≤ 1 / 16)
    (hrlo : 1 + ε_s - (1 + δ_exit) * ε_t0 < r_gap)
    (hrhi : r_gap < 1 + ε_s - ε_t0)
    (p : unitInterval × BoundaryS1) (ht : 0 < (p.1 : ℝ)) :
    cdx25B_exitCore isB τ φ s (1 + ε_s - ε_t0) r_gap p ∈
      s31cShellExitOpenSet isB τ φ s ε_s ε_t0 ε_t1 sgn δ_exit := by
  have hRlo : 1 + ε_s - (1 + δ_exit) * ε_t0 <
      (1 - p.1.1) * (1 + ε_s - ε_t0) + p.1.1 * r_gap := by
    have h := p.1.2.2
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hrhi.le)]
  have hRhi : (1 - p.1.1) * (1 + ε_s - ε_t0) + p.1.1 * r_gap <
      1 + ε_s - ε_t0 := by nlinarith [mul_pos ht (sub_pos.mpr hrhi)]
  exact cdx25B_gap_circle_mem_exit isB sgn hp hd hRlo hRhi (cdx25B_exitDirection_norm isB s p.2)

theorem cdx25B_exitDirection_continuous (isB : Bool) (s : ℝ) :
    Continuous (cdx25B_exitDirection isB s) := by
  have hpinch : Continuous (fun u : BoundaryS1 => s2bPinch2D u.1) :=
    contDiffOn_s2bPinch2D.continuousOn.comp_continuous continuous_subtype_val
      (fun u => norm_ne_zero_iff.mp (by rw [norm_eq_one_of_boundaryS1 u]; norm_num))
  have hrot : Continuous (rotAngle2D s) := by
    unfold rotAngle2D
    fun_prop
  cases isB
  · exact hrot.comp hpinch
  · exact hrot.comp hpinch.neg

theorem cdx25B_exitCore_continuous (isB : Bool) (τ φ s R0 R1 : ℝ) :
    Continuous (cdx25B_exitCore isB τ φ s R0 R1) := by
  have ht : Continuous (fun p : unitInterval × BoundaryS1 => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hr : Continuous (fun p : unitInterval × BoundaryS1 => (1-p.1.1)*R0 + p.1.1*R1) :=
    ((continuous_const.sub ht).mul continuous_const).add (ht.mul continuous_const)
  have hDir := (cdx25B_exitDirection_continuous isB s).comp
    (continuous_snd : Continuous (fun p : unitInterval × BoundaryS1 => p.2))
  exact s32c_torusThickMap_continuous.comp (continuous_const.prodMk (hr.smul hDir))

#print axioms cdx25B_exitCore_source
#print axioms cdx25B_exitCore_target
#print axioms cdx25B_exitCore_positive_mem
#print axioms cdx25B_exitDirection_continuous
#print axioms cdx25B_exitCore_continuous
end Poincare4DModern.Core
