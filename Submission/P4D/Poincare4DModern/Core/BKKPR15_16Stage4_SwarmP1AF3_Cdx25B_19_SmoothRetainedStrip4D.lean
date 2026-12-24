import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_18_StraightenedNormalCollar4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3DiscAvoidingArcs4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Smooth planar strips in the actual retained base, not merely paths of circles.
The existing closed-disc avoidance theorem handles arbitrarily sized disjoint
round holes after a single scaling. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private lemma cdx25B_roundDisc_eq (c : Euc 2) {d : ℝ} (hd : 0 < d) :
    (EmbeddedDisc2D.ofRoundBall c hd).disc = Metric.closedBall c d := by
  ext x; constructor
  · rintro ⟨u,hu,rfl⟩
    change c + d • u ∈ Metric.closedBall c d
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
    exact mul_le_of_le_one_right hd.le (mem_closedBall_zero_iff.mp hu)
  · intro hx
    have hx' : ‖x-c‖ ≤ d := by simpa [Metric.mem_closedBall,dist_eq_norm] using hx
    refine ⟨d⁻¹ • (x-c),?_,?_⟩
    · rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hd,inv_mul_le_iff₀ hd]
      simpa using hx'
    · change c+d • (d⁻¹ • (x-c)) = x
      rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul,add_sub_cancel]

set_option maxHeartbeats 800000 in
/-- A globally smooth coordinate strip joins any two distinct strict retained
points. It includes a positive transverse width and extension beyond both
endpoints, all contained in the strict retained region. -/
theorem cdx25B_exists_smooth_retainedStrip
    {n : ℕ} {R : ℝ} {u : Fin n → Euc 2} {δ : Fin n → ℝ}
    (hR : 0 < R)
    (hδ : ∀ j, 0 < δ j)
    (hroom : ∀ j, ‖u j‖ + δ j < R)
    (hgap : Pairwise fun i j => δ i + δ j < ‖u i-u j‖)
    {a b : Euc 2} (hab : a ≠ b)
    (ha : ‖a‖ < R) (hb : ‖b‖ < R)
    (ha_clear : ∀ j, δ j < ‖a-u j‖) (hb_clear : ∀ j, δ j < ‖b-u j‖) :
    ∃ (Ψ : SmoothEucDiffeo 2) (y d : ℝ), 0 < d ∧
      Ψ.toEquiv (WithLp.toLp 2 ![-(1/4 : ℝ),y]) = a ∧
      Ψ.toEquiv (WithLp.toLp 2 ![(1/4 : ℝ),y]) = b ∧
      ∀ v : Euc 2, |v 0| ≤ 1/4+d → |v 1-y| ≤ d →
        ‖Ψ.toEquiv v‖ < R ∧ ∀ j, δ j < ‖Ψ.toEquiv v-u j‖ := by
  let c : Fin n → Euc 2 := fun j => R⁻¹ • u j
  let d₀ : Fin n → ℝ := fun j => R⁻¹ * δ j
  have hd₀ (j : Fin n) : 0 < d₀ j := mul_pos (inv_pos.mpr hR) (hδ j)
  let D : Fin n → EmbeddedDisc2D := fun j => EmbeddedDisc2D.ofRoundBall (c j) (hd₀ j)
  have hD (j : Fin n) : (D j).disc = Metric.closedBall (c j) (d₀ j) := cdx25B_roundDisc_eq _ _
  have hnorm (v : Euc 2) : ‖R⁻¹ • v‖ = R⁻¹ * ‖v‖ := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
  have hDsub (j : Fin n) : (D j).disc ⊆ OpenD2 := by
    intro v hv
    rw [hD,Metric.mem_closedBall,dist_eq_norm] at hv
    have ht := norm_add_le (v-c j) (c j)
    rw [sub_add_cancel] at ht
    have hc : ‖c j‖ = R⁻¹ * ‖u j‖ := hnorm _
    have hsum : d₀ j + ‖c j‖ < 1 := by
      rw [hc]; dsimp only [d₀]
      rw [← mul_add, inv_mul_lt_iff₀ hR, mul_one]
      linarith [hroom j]
    exact mem_ball_zero_iff.mpr (lt_of_le_of_lt (ht.trans (add_le_add_left hv ‖c j‖)) hsum)
  have hDpw : Pairwise fun i j => Disjoint (D i).disc (D j).disc := by
    intro i j hij
    rw [hD,hD,Set.disjoint_left]
    intro v hi hj
    rw [Metric.mem_closedBall,dist_eq_norm] at hi hj
    have ht := norm_add_le (c i-v) (v-c j)
    rw [show c i-v+(v-c j)=c i-c j by abel,norm_sub_rev (c i) v] at ht
    have hcd : ‖c i-c j‖ = R⁻¹ * ‖u i-u j‖ := by
      dsimp only [c]; rw [← smul_sub,hnorm]
    have hs : d₀ i + d₀ j < ‖c i-c j‖ := by
      rw [hcd]; dsimp only [d₀]; rw [← mul_add]
      exact mul_lt_mul_of_pos_left (hgap hij) (inv_pos.mpr hR)
    linarith
  let a₀ : Euc 2 := R⁻¹ • a
  let b₀ : Euc 2 := R⁻¹ • b
  have ha₀ : a₀ ∈ OpenD2 := by
    apply mem_ball_zero_iff.mpr
    dsimp only [a₀]; rw [hnorm,inv_mul_lt_iff₀ hR,mul_one]; exact ha
  have hb₀ : b₀ ∈ OpenD2 := by
    apply mem_ball_zero_iff.mpr
    dsimp only [b₀]; rw [hnorm,inv_mul_lt_iff₀ hR,mul_one]; exact hb
  have hab₀ : a₀ ≠ b₀ := by
    intro he
    apply hab
    have h := congrArg (fun v : Euc 2 => R • v) he
    simpa [a₀,b₀,smul_smul,mul_inv_cancel₀ hR.ne'] using h
  have havoid (v : Euc 2) (hv : ∀ j, δ j < ‖v-u j‖) (j : Fin n) :
      R⁻¹ • v ∉ (D j).disc := by
    rw [hD,Metric.mem_closedBall,dist_eq_norm]
    dsimp only [c,d₀]
    rw [← smul_sub,hnorm]
    exact not_le_of_gt (mul_lt_mul_of_pos_left (hv j) (inv_pos.mpr hR))
  obtain ⟨Φ,y,d,hd,hΦ,hΦinv,_,hΦa,hΦb,hstrip⟩ :=
    exists_arc_avoiding_disjoint_closedDiscs_openD2 a₀ b₀ hab₀ ha₀ hb₀
      (Z := ∅) Set.finite_empty (by simp) (by simp) D hDsub hDpw
      (fun j => ⟨havoid a ha_clear j,havoid b hb_clear j⟩) (fun j => disjoint_empty _)
  let Ψ : SmoothEucDiffeo 2 := {
    toEquiv := Φ.toEquiv.trans {
      toFun := fun v => R • v
      invFun := fun v => R⁻¹ • v
      left_inv := fun v => by change R⁻¹ • (R • v) = v; rw [smul_smul,inv_mul_cancel₀ hR.ne',one_smul]
      right_inv := fun v => by change R • (R⁻¹ • v) = v; rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul] }
    contDiff_toFun := hΦ.const_smul R
    contDiff_invFun := hΦinv.comp (contDiff_id.const_smul R⁻¹) }
  refine ⟨Ψ,y,d,hd,?_,?_,?_⟩
  · change R • Φ (WithLp.toLp 2 ![-(1/4 : ℝ),y]) = a
    rw [hΦa]; simp [a₀,smul_smul,mul_inv_cancel₀ hR.ne']
  · change R • Φ (WithLp.toLp 2 ![(1/4 : ℝ),y]) = b
    rw [hΦb]; simp [b₀,smul_smul,mul_inv_cancel₀ hR.ne']
  · intro v h1 h2
    have hs := hstrip v h1 h2
    change ‖R • Φ v‖ < R ∧ ∀ j, δ j < ‖R • Φ v-u j‖
    refine ⟨?_,fun j => ?_⟩
    · rw [norm_smul,Real.norm_of_nonneg hR.le]
      exact mul_lt_of_lt_one_right hR (mem_ball_zero_iff.mp hs.1)
    · have h := hs.2.2 j
      rw [hD,Metric.mem_closedBall,dist_eq_norm] at h
      have hEq : R • (Φ v-c j) = R • Φ v-u j := by
        dsimp only [c]; rw [smul_sub,smul_smul,mul_inv_cancel₀ hR.ne',one_smul]
      rw [← hEq,norm_smul,Real.norm_of_nonneg hR.le]
      have H := mul_lt_mul_of_pos_left (lt_of_not_ge h) hR
      simpa [d₀,← mul_assoc,mul_inv_cancel₀ hR.ne'] using H

#print axioms cdx25B_exists_smooth_retainedStrip
end Poincare4DModern.Core
