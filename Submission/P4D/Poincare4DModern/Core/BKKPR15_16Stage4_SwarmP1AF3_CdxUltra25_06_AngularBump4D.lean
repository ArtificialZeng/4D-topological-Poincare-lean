import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_02_OpenBaseClear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
A smooth angular excursion on the complete exterior normal annulus.
It is fixed in the narrow near-zero normal-coordinate band, and enters
the lower angular quadrant before a possible full B-boundary hit.
This local sweep does not assert the existence of glued Stage-2 bodies.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Smooth cutoff, identically zero near the shell's negative/positive
normal-axis meridians and identically one outside the wider band. -/
def cdxUltra25_angleBump (y : ℝ) : ℝ :=
  Real.smoothTransition ((16 / 3 : ℝ) * (y ^ 2 - 1 / 16))

theorem cdxUltra25_angleBump_smooth : ContDiff ℝ ∞ cdxUltra25_angleBump :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul ((contDiff_id.pow 2).sub contDiff_const))

theorem cdxUltra25_angleBump_zero {y : ℝ} (hy : |y| ≤ 1 / 4) :
    cdxUltra25_angleBump y = 0 := by
  unfold cdxUltra25_angleBump
  apply Real.smoothTransition.zero_of_nonpos
  have hs : y ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  nlinarith

theorem cdxUltra25_angleBump_one {y : ℝ} (hy : 1 / 2 ≤ |y|) :
    cdxUltra25_angleBump y = 1 := by
  unfold cdxUltra25_angleBump
  apply Real.smoothTransition.one_of_one_le
  have hs : (1 / 2 : ℝ) ^ 2 ≤ y ^ 2 := by
    rw [← sq_abs y]
    exact pow_le_pow_left₀ (by norm_num) hy 2
  nlinarith

def cdxUltra25_bumpedAngle (δ : ℝ) (v : Euc 2) : ℝ :=
  -Real.pi + (Real.pi / 2 + 1 / 8) * cdxUltra25_angleBump (v 1) + δ

def cdxUltra25_bumpedShellCoord (δ : ℝ) (φ v : Euc 2) : Euc4 :=
  torusThickMap (rotAngle2D (cdxUltra25_bumpedAngle δ v) torusBaseE0) φ v

/-- The original local chart is unchanged, exactly, on the near-axis
normal band. -/
theorem cdxUltra25_bumpedShellCoord_agrees_near_axis
    (δ : ℝ) (φ v : Euc 2) (hv : |v 1| ≤ 1 / 4) :
    cdxUltra25_bumpedShellCoord δ φ v =
      torusThickMap (rotAngle2D (-Real.pi + δ) torusBaseE0) φ v := by
  unfold cdxUltra25_bumpedShellCoord cdxUltra25_bumpedAngle
  rw [cdxUltra25_angleBump_zero hv, mul_zero, add_zero]

theorem cdxUltra25_bumpedAngle_smooth (δ : ℝ) :
    ContDiff ℝ ∞ (cdxUltra25_bumpedAngle δ) := by
  unfold cdxUltra25_bumpedAngle
  have hy : ContDiff ℝ ∞ (fun v : Euc 2 => v 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact (contDiff_const.add (contDiff_const.mul (cdxUltra25_angleBump_smooth.comp hy))).add contDiff_const

/-- Even during the smooth angular excursion, the first angular
coordinate stays far enough from e₀ for the entire extended collar,
regardless of the second angular coordinate. -/
theorem cdxUltra25_bumpedAngle_exterior
    {δ : ℝ} (hδ : |δ| ≤ 1 / 16) (φ v : Euc 2) :
    (7 / 16 : ℝ) ^ 2 <
      ‖rotAngle2D (cdxUltra25_bumpedAngle δ v) torusBaseE0 - torusBaseE0‖ ^ 2 +
      ‖φ - torusBaseE0‖ ^ 2 := by
  let t := cdxUltra25_bumpedAngle δ v
  have hb0 : 0 ≤ cdxUltra25_angleBump (v 1) :=
    Real.smoothTransition.nonneg _
  have hb1 : cdxUltra25_angleBump (v 1) ≤ 1 :=
    Real.smoothTransition.le_one _
  have hbmul : 0 ≤ (Real.pi / 2 + 1 / 8) * cdxUltra25_angleBump (v 1) ∧
      (Real.pi / 2 + 1 / 8) * cdxUltra25_angleBump (v 1) ≤ (Real.pi / 2 + 1 / 8) := by
    exact ⟨mul_nonneg (by linarith [Real.pi_pos]) hb0,
      mul_le_of_le_one_right (by linarith [Real.pi_pos]) hb1⟩
  have htp : |t + Real.pi| ≤ 2 * Real.pi / 3 := by
    rw [abs_le]
    dsimp [t, cdxUltra25_bumpedAngle]
    constructor <;> linarith [hbmul.1, hbmul.2, (abs_le.mp hδ).1,
      (abs_le.mp hδ).2, Real.two_le_pi]
  have hc' : Real.cos (2 * Real.pi / 3) ≤ Real.cos |t + Real.pi| :=
    Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, htp.trans (by linarith [Real.pi_pos])⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ htp
  rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three, Real.cos_abs, Real.cos_add] at hc'
  simp at hc'
  change _ < ‖rotAngle2D t torusBaseE0 - torusBaseE0‖ ^ 2 + _
  rw [rotAngle2D_torusBaseE0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, torusBaseE0,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, sub_zero]
  nlinarith [Real.cos_sq_add_sin_sq t, sq_nonneg ‖φ - torusBaseE0‖]

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Uniform, full-B clearance of the smooth bumped exterior shell
coordinates for arbitrary second angular coordinate, arbitrary small
angular thickness, and every normal coordinate in the exterior collar.
The model point also lies in the actual corner-chart budget. -/
theorem cdxUltra25_bumpedShellCoord_clear_fullB
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun m l : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart m).chart.imgBall (Qv.Q.cornerChart l).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hpar : S1.isParTorus k j) :
    ∃ m : Qv.Q.S.κ, ∃ ε_ext : ℝ, 0 < ε_ext ∧
      ∀ (δ : ℝ) (φ : BoundaryS1) (v : Euc 2),
        |δ| ≤ 1 / 16 → 1 < ‖v‖ → ‖v‖ < min (5/4) (1 + ε_ext) →
        cdxUltra25_bumpedShellCoord δ φ.1 v ∈ (S1.t k).torusOpenDom j ∧
        (S1.t k).torusMap j (cdxUltra25_bumpedShellCoord δ φ.1 v) ∉ v6StepDKbB Qv ∧
        (S1.t k).torusMap j (cdxUltra25_bumpedShellCoord δ φ.1 v) ∈
          (Qv.Q.cornerChart m).chart.imgBall := by
  have hKd := hKind k j
  have hEx := hExt k j
  cases hk : S1.kind k j with
  | localFill =>
    simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
  | parallelTorus m sg α ρ hα hρ0 hρ hA hB =>
    rw [hk] at hKd hEx
    obtain ⟨hα0, hα200, hρ8, _, _⟩ := hKd
    obtain ⟨ε_ext, hε0, hEq⟩ := hEx
    refine ⟨m, ε_ext, hε0, fun δ φ v hδ hv1 hvbd => ?_⟩
    let t := cdxUltra25_bumpedAngle δ v
    let θ : BoundaryS1 := ⟨rotAngle2D t torusBaseE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    have hQ := cdxUltra25_bumpedAngle_exterior hδ φ.1 v
    have h1 := hEq θ φ v hQ (hvbd.trans_le (min_le_right _ _))
    have hvb0 : |v 0| < 5 / 4 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt (hvbd.trans_le (min_le_left _ _))
    have hvb1 : |v 1| < 5 / 4 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt (hvbd.trans_le (min_le_left _ _))
    refine ⟨h1.1, ?_, ?_⟩
    · change (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) ∉ _
      rw [h1.2, (SwarmV5.swarmLiftParTorus Qv hLift m sg hα hρ0 hρ).torusMap_eq]
      by_cases hy : |v 1| ≤ 1 / 2
      · exact cdxUltra25_parTorus_off_v6KbB_of_wall Qv hLift hCorner_pw hα0 hα200 hρ0 hρ8
          θ φ hvb0 hvb1 (cdxUltra25_v_off_wall_of_norm_gt_one_and_y_le_half hv1 hy)
      · have hT : t = -Real.pi / 2 + 1/8 + δ := by
          dsimp [t, cdxUltra25_bumpedAngle]
          rw [cdxUltra25_angleBump_one (le_of_not_ge hy), mul_one]
          ring
        have htlo : -Real.pi / 2 ≤ t := by rw [hT]; linarith [(abs_le.mp hδ).1]
        have hthi : t ≤ 0 := by rw [hT]; linarith [(abs_le.mp hδ).2, Real.two_le_pi]
        exact r2b_parTorus_neg_quad_disj_v6KbB Qv hLift hCorner_pw m sg hα0 hα200 hρ0 hρ8
          htlo hthi φ hvb0 hvb1
    · change (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) ∈ _
      rw [h1.2, (SwarmV5.swarmLiftParTorus Qv hLift m sg hα hρ0 hρ).torusMap_eq]
      have hball := (v0_cliffRhoSq_swarmParTorusMap sg hα hρ0 hρ
        (norm_eq_one_of_boundaryS1 θ) (norm_eq_one_of_boundaryS1 φ) hvb0 hvb1).2
      exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
        ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hball), rfl⟩

#print axioms cdxUltra25_angleBump_smooth
#print axioms cdxUltra25_angleBump_zero
#print axioms cdxUltra25_angleBump_one
#print axioms cdxUltra25_bumpedShellCoord_agrees_near_axis
#print axioms cdxUltra25_bumpedAngle_smooth
#print axioms cdxUltra25_bumpedAngle_exterior
#print axioms cdxUltra25_bumpedShellCoord_clear_fullB

end Poincare4DModern.Core
