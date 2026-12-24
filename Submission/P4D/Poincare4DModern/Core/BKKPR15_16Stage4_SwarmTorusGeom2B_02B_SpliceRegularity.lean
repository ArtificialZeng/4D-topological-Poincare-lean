import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusGeom2B_02A_SpliceProfile

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Geom2B — Module 02B: `ε`-Proximity & Regularity of `spOutA_ext ε`
(`BKKPR15_16Stage4_SwarmTorusGeom2B_02B_SpliceRegularity`)

Proves:
1. **`spOutA_ext_near_stage_or_meridianA`**: for EVERY `0 < ε ≤ 1/128` and `p : StandardHandle`
   with `1/2 ≤ ‖p.1‖`, `spOutA_ext ε (handleToEuc4 p)` stays within Euclidean distance `≤ ε` of
   `swarmModelStage.toThickened.thickening ∪ swarmModelMeridianA.framing '' {q | 1/2 ≤ ‖q.1‖}`!
2. **`spOutA_det_pos`** and **`spOutA_ext_bijective_fderiv`**: bijective `fderiv` at EVERY
   `p : StandardHandle` with `1/2 ≤ ‖p.1‖`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section SpliceProximity

private lemma spOutA_mem_thickening_of_unit_v {θ φ v : Euc 2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ ≤ 1)
    (hfar : (1 / 16 : ℝ) ≤ ‖φ - torusBaseE0‖ ^ 2) :
    swarmPsiShift (a4CliffordTwist (torusThickMap θ φ v)) ∈
      swarmModelStage.toThickened.thickening := by
  rw [swarmModelStage.thickening_eq]
  right
  refine Set.mem_iUnion.mpr ⟨swarmModelIdx0, torusThickMap θ φ v, ?_, rfl⟩
  let θS : BoundaryS1 := ⟨θ, mem_sphere_zero_iff_norm.mpr hθ⟩
  let φS : BoundaryS1 := ⟨φ, mem_sphere_zero_iff_norm.mpr hφ⟩
  let vD : ClosedD2 := ⟨v, mem_closedBall_zero_iff.mpr hv⟩
  refine ⟨((θS, φS), vD), ⟨?_, trivial⟩, rfl⟩
  change (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2
  linarith [sq_nonneg ‖θ - torusBaseE0‖]

set_option maxHeartbeats 800000 in
private lemma spOutA_near_mid {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 128)
    (p : StandardHandle) (h25 : 25 / 32 < ‖(p.1 : Euc 2)‖) (h78 : ‖(p.1 : Euc 2)‖ ≤ 7 / 8) :
    ∃ z₀ ∈ swarmModelMeridianA.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖},
      ‖spOutA_ext ε (handleToEuc4 p) - z₀‖ ≤ ε := by
  set u : Euc 2 := p.1.1
  set w : Euc 2 := p.2.1
  set r : ℝ := ‖u‖
  set β : ℝ := w 1 / 8
  have hr1 : r ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
  have hβ : |β| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans (mem_closedBall_zero_iff.mp p.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hsq : Real.sqrt 2 ≠ 0 := by linarith [spOutA_sqrt2_bounds.1]
  obtain ⟨hcs_lo, hcs_hi⟩ := spOutA_cos_sub_sin_bounds hβ
  obtain ⟨hca_lo, hca_hi⟩ := spOutA_cos_add_sin_bounds hβ
  have hden_pos : 0 < 1 + (1 / 64) * (Real.cos β - Real.sin β) := by linarith
  let r' : ℝ := spOutA_R1 ε r β / (1 + (1 / 64) * (Real.cos β - Real.sin β))
  have hR1_lo : (25 / 32 : ℝ) * (1 + (1 / 64) * (Real.cos β - Real.sin β)) ≤ spOutA_R1 ε r β := by
    obtain ⟨hτ0, hτ1⟩ := spOutA_tau1_bounds r
    have h1 : (25 / 32 : ℝ) * (1 + (1 / 64) * (Real.cos β - Real.sin β)) ≤
        r * (1 + (1 / 64) * (Real.cos β - Real.sin β)) := by nlinarith
    by_cases h13 : r ≤ 13 / 16
    · unfold spOutA_R1; rw [spOutA_tau1_zero h13]; linarith
    · push Not at h13
      obtain ⟨hs0, _⟩ := spOutA_s2_bounds h13.le
      have hρhi := (spOutA_rhoEff_bounds hε0 hr1).2
      have hρpos : 0 ≤ spOutA_rhoEff ε r := le_trans (by positivity) (spOutA_rhoEff_bounds hε0 hr1).1
      have hcos_ge : -1 ≤ Real.cos (spOutA_theta r - β) := Real.neg_one_le_cos _
      have hρlt : spOutA_rhoEff ε r ≤ 1 / 16 := by linarith [spOutA_sqrt2_bounds.2]
      have hfac : 15 / 16 ≤ 1 + spOutA_rhoEff ε r * Real.cos (spOutA_theta r - β) := by nlinarith
      have h2 : (25 / 32 : ℝ) * (1 + (1 / 64) * (Real.cos β - Real.sin β)) ≤
          spOutA_s2 r * (1 + spOutA_rhoEff ε r * Real.cos (spOutA_theta r - β)) := by nlinarith
      unfold spOutA_R1; nlinarith
  have hR1_hi : spOutA_R1 ε r β ≤ 1 + (1 / 64) * (Real.cos β - Real.sin β) := by
    obtain ⟨hτ0, hτ1⟩ := spOutA_tau1_bounds r
    have h1 : r * (1 + (1 / 64) * (Real.cos β - Real.sin β)) ≤ 1 + (1 / 64) * (Real.cos β - Real.sin β) := by nlinarith
    by_cases h13 : r ≤ 13 / 16
    · unfold spOutA_R1; rw [spOutA_tau1_zero h13]; linarith
    · push Not at h13
      obtain ⟨hs0, hs1⟩ := spOutA_s2_bounds h13.le
      have hcos_neg : Real.cos (spOutA_theta r - β) < 0 := by
        rw [spOutA_theta_eq_3pi4 h78, spOutA_cos_3pi4_sub]
        exact div_neg_of_neg_of_pos (by linarith) (by linarith [spOutA_sqrt2_bounds.1])
      have hρpos : 0 < spOutA_rhoEff ε r := lt_of_lt_of_le (by positivity) (spOutA_rhoEff_bounds hε0 hr1).1
      have hfac_le : 1 + spOutA_rhoEff ε r * Real.cos (spOutA_theta r - β) ≤ 1 := by nlinarith
      have h2 : spOutA_s2 r * (1 + spOutA_rhoEff ε r * Real.cos (spOutA_theta r - β)) ≤ 1 := by nlinarith
      unfold spOutA_R1; nlinarith
  have hr'_lo : 25 / 32 ≤ r' := (le_div_iff₀ hden_pos).mpr hR1_lo
  have hr'_hi : r' ≤ 1 := (div_le_one hden_pos).mpr hR1_hi
  have hr_pos : 0 < r := by linarith
  have hr'_pos : 0 < r' := by linarith
  let u' : Euc 2 := (r' / r) • u
  have hu'_norm : ‖u'‖ = r' := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr'_pos.le hr_pos.le), div_mul_cancel₀ _ hr_pos.ne']
  let q : StandardHandle := (⟨u', mem_closedBall_zero_iff.mpr (by rw [hu'_norm]; exact hr'_hi)⟩,
    ⟨spOutA_flipW1 w, by rw [mem_closedBall_zero_iff, spOutA_flipW1_norm]; exact mem_closedBall_zero_iff.mp p.2.2⟩)
  refine ⟨swarmModelMeridianA.framing q, ⟨q, by change (1 / 2 : ℝ) ≤ ‖u'‖; rw [hu'_norm]; linarith, rfl⟩, ?_⟩
  have hfst_L : euc4FstCLM (spOutA_ext ε (handleToEuc4 p)) = spOutA_R1Hat ε r β • swarmDiskShift2D (-u) := by
    simp [spOutA_ext, handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, u, w, r, β]
  have hfst_R : euc4FstCLM (swarmModelMeridianA.framing q) =
      (1 + (Real.cos (-w 1 / 8) + Real.sin (-w 1 / 8)) / 64) • swarmDiskShift2D (-u') := by
    simp [swarmModelMeridianA, swarmMeridianAExt, q, handleToEuc4, euc4FstCLM, euc4SndCLM,
      euc4ToEuc2Prod_euc2ProdToEuc4, spOutA_flipW1]
  have hfst_eq : euc4FstCLM (spOutA_ext ε (handleToEuc4 p)) = euc4FstCLM (swarmModelMeridianA.framing q) := by
    rw [hfst_L, hfst_R]
    have hu_sq : 1 / 2 ≤ ‖-u‖ ^ 2 := by rw [norm_neg]; nlinarith
    have hu'_sq : 1 / 2 ≤ ‖-u'‖ ^ 2 := by rw [norm_neg, hu'_norm]; nlinarith
    rw [swarmDiskShift2D_eq_angleShift hu_sq, swarmDiskShift2D_eq_angleShift hu'_sq,
      show -u' = (r' / r) • (-u) by simp [u', smul_neg],
      swarmAngleShift2D_smul_pos (div_pos hr'_pos hr_pos), smul_smul,
      neg_div, Real.cos_neg, Real.sin_neg]
    congr 1
    have hhat : spOutA_R1Hat ε r β = spOutA_R1 ε r β / r := by
      unfold spOutA_R1Hat; simp only [show ¬(r ≤ 1 / 2) by linarith, ↓reduceIte]
    rw [hhat]
    have hden_eq : (1 + (Real.cos β - Real.sin β) / 64) = 1 + (1 / 64) * (Real.cos β - Real.sin β) := by ring
    change spOutA_R1 ε r β / r = (1 + (Real.cos β - Real.sin β) / 64) * (r' / r)
    rw [hden_eq]; dsimp only [r']; field_simp [hr_pos.ne', hden_pos.ne']
  have hdiff_fst : euc4FstCLM (spOutA_ext ε (handleToEuc4 p) - swarmModelMeridianA.framing q) = 0 := by
    rw [map_sub, hfst_eq, sub_self]
  have hsnd_L : euc4SndCLM (spOutA_ext ε (handleToEuc4 p)) =
      spOutA_R2 ε r β • rotAngle2D (swarmShiftAngle (w 0 / 8)) torusBaseE0 := by
    simp [spOutA_ext, handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, u, w, r, β]
  have hsnd_R : euc4SndCLM (swarmModelMeridianA.framing q) =
      (1 + (Real.cos (-w 1 / 8) - Real.sin (-w 1 / 8)) / 64) •
        rotAngle2D (swarmShiftAngle (w 0 / 8)) torusBaseE0 := by
    simp [swarmModelMeridianA, swarmMeridianAExt, q, handleToEuc4, euc4FstCLM, euc4SndCLM,
      euc4ToEuc2Prod_euc2ProdToEuc4, spOutA_flipW1]
  have hdiff_snd : euc4SndCLM (spOutA_ext ε (handleToEuc4 p) - swarmModelMeridianA.framing q) =
      (spOutA_R2 ε r β - (1 + (1 / 64) * (Real.cos β + Real.sin β))) •
        rotAngle2D (swarmShiftAngle (w 0 / 8)) torusBaseE0 := by
    rw [map_sub, hsnd_L, hsnd_R, neg_div, Real.cos_neg, Real.sin_neg, ← sub_smul]
    congr 1; dsimp only [β]; ring
  have hnorm_eq : ‖spOutA_ext ε (handleToEuc4 p) - swarmModelMeridianA.framing q‖ =
      |spOutA_R2 ε r β - (1 + (1 / 64) * (Real.cos β + Real.sin β))| := by
    have hsqn : ‖spOutA_ext ε (handleToEuc4 p) - swarmModelMeridianA.framing q‖ ^ 2 =
        |spOutA_R2 ε r β - (1 + (1 / 64) * (Real.cos β + Real.sin β))| ^ 2 := by
      have heq := euc2ProdToEuc4_euc4ToEuc2Prod (spOutA_ext ε (handleToEuc4 p) - swarmModelMeridianA.framing q)
      conv_lhs => rw [← heq]
      rw [spOutA_euc4_norm_sq]
      change ‖euc4FstCLM _‖ ^ 2 + ‖euc4SndCLM _‖ ^ 2 = _
      rw [hdiff_fst, hdiff_snd, norm_zero, zero_pow two_ne_zero, zero_add, norm_smul,
        norm_rotAngle2D, norm_torusBaseE0, mul_one, Real.norm_eq_abs]
    nlinarith [norm_nonneg (spOutA_ext ε (handleToEuc4 p) - swarmModelMeridianA.framing q),
      abs_nonneg (spOutA_R2 ε r β - (1 + (1 / 64) * (Real.cos β + Real.sin β)))]
  rw [hnorm_eq]
  obtain ⟨hρlo, hρhi⟩ := spOutA_rhoEff_bounds hε0 hr1
  have hsub_eq : spOutA_R2 ε r β - (1 + (1 / 64) * (Real.cos β + Real.sin β)) =
      (spOutA_rhoEff ε r - Real.sqrt 2 / 64) * ((Real.cos β + Real.sin β) / Real.sqrt 2) := by
    unfold spOutA_R2; rw [spOutA_theta_eq_3pi4 h78, spOutA_sin_3pi4_sub]; field_simp [hsq]; ring
  rw [hsub_eq, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg 2))]
  have hfrac_le : (Real.cos β + Real.sin β) / Real.sqrt 2 ≤ 1 := by
    rw [div_le_one (by linarith [spOutA_sqrt2_bounds.1])]
    have hsq2 : (5 / 4 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    have h54 : (5 / 4 : ℝ) < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
    linarith
  nlinarith

private lemma spOutA_near_outer {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 128)
    (p : StandardHandle) (h78 : 7 / 8 < ‖(p.1 : Euc 2)‖) :
    ∃ z₀ ∈ swarmModelStage.toThickened.thickening,
      ‖spOutA_ext ε (handleToEuc4 p) - z₀‖ ≤ ε := by
  set u : Euc 2 := p.1.1
  set w : Euc 2 := p.2.1
  set r : ℝ := ‖u‖
  set β : ℝ := w 1 / 8
  have hr1 : r ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
  have hr_pos : 0 < r := by linarith
  have hw0 : |w 0 / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans (mem_closedBall_zero_iff.mp p.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hsq : Real.sqrt 2 ≠ 0 := by linarith [spOutA_sqrt2_bounds.1]
  set α : ℝ := spOutA_theta r - β
  let θ_u : Euc 2 := r⁻¹ • (-u)
  have hθu_norm : ‖θ_u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), norm_neg, inv_mul_cancel₀ hr_pos.ne']
  let θ' : Euc 2 := -θ_u
  have hθ'_norm : ‖θ'‖ = 1 := by rw [norm_neg, hθu_norm]
  let φ' : Euc 2 := rotAngle2D (w 0 / 8) torusAntiE0
  have hφ'_norm : ‖φ'‖ = 1 := by
    rw [norm_rotAngle2D]
    have hsqa : ‖torusAntiE0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [torusAntiE0]
    nlinarith [norm_nonneg torusAntiE0]
  let v : Euc 2 := WithLp.toLp 2 ![(Real.cos α + Real.sin α) / Real.sqrt 2, (Real.cos α - Real.sin α) / Real.sqrt 2]
  have hv_norm : ‖v‖ ≤ 1 := by
    have hsqv : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hcs := Real.cos_sq_add_sin_sq α
      nlinarith
    nlinarith [norm_nonneg v]
  have hφ'_far : (1 / 16 : ℝ) ≤ ‖φ' - torusBaseE0‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, φ', rotAngle2D, torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero, add_zero, Real.norm_eq_abs, sq_abs]
    have hcs := Real.cos_sq_add_sin_sq (w 0 / 8)
    have hcos : 0 < Real.cos (w 0 / 8) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [(abs_le.mp hw0).1, Real.two_le_pi], by linarith [(abs_le.mp hw0).2, Real.two_le_pi]⟩
    nlinarith
  let z₀ : Euc4 := swarmPsiShift (a4CliffordTwist (torusThickMap θ' φ' v))
  refine ⟨z₀, spOutA_mem_thickening_of_unit_v hθ'_norm hφ'_norm hv_norm hφ'_far, ?_⟩
  have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv_norm
  have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv_norm
  have hv0_lt : |v 0| < 2 := by linarith
  have hv1_lt : |v 1| < 2 := by linarith
  have htw := a4CliffordTwist_torusThickMap hθ'_norm hφ'_norm hv0_lt hv1_lt
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hv_sum : (v 0 + v 1) / 64 = (Real.sqrt 2 / 64) * Real.cos α := by
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hsq]; rw [h2]; ring
  have hv_diff : (v 0 - v 1) / 64 = (Real.sqrt 2 / 64) * Real.sin α := by
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hsq]; rw [h2]; ring
  have hneg_φ' : -φ' = rotAngle2D (w 0 / 8) torusBaseE0 := by
    ext i; fin_cases i <;> simp [φ', rotAngle2D, torusAntiE0, torusBaseE0]
  have h1pos : 0 < 1 + (Real.sqrt 2 / 64) * Real.cos α := by
    nlinarith [(abs_le.mp (Real.abs_cos_le_one α)).1, spOutA_sqrt2_bounds.2, Real.sqrt_nonneg 2]
  have h2pos : 0 < 1 + (Real.sqrt 2 / 64) * Real.sin α := by
    nlinarith [(abs_le.mp (Real.abs_sin_le_one α)).1, spOutA_sqrt2_bounds.2, Real.sqrt_nonneg 2]
  let e1 : Euc 2 := swarmAngleShift2D θ_u
  let e2 : Euc 2 := rotAngle2D (swarmShiftAngle (w 0 / 8)) torusBaseE0
  have hz₀_eq : z₀ = euc2ProdToEuc4
      ((1 + (Real.sqrt 2 / 64) * Real.cos α) • e1, (1 + (Real.sqrt 2 / 64) * Real.sin α) • e2) := by
    dsimp only [z₀, e1, e2]; rw [htw, hv_sum, hv_diff, hneg_φ', show -θ' = θ_u from neg_neg θ_u]
    unfold swarmPsiShift
    simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [swarmAngleShift2D_smul_pos h1pos, swarmAngleShift2D_smul_rotBase h2pos]
  have hz_eq : spOutA_ext ε (handleToEuc4 p) = euc2ProdToEuc4
      ((1 + spOutA_rhoEff ε r * Real.cos α) • e1, (1 + spOutA_rhoEff ε r * Real.sin α) • e2) := by
    have hhat : spOutA_R1Hat ε r β = (1 + spOutA_rhoEff ε r * Real.cos α) / r := by
      unfold spOutA_R1Hat spOutA_R1
      simp only [show ¬(r ≤ 1 / 2) by linarith, ↓reduceIte, spOutA_tau1_one (by linarith : (27 / 32 : ℝ) ≤ r),
        spOutA_s2_eq_one h78.le]
      ring
    have hu_sq : 1 / 2 ≤ ‖-u‖ ^ 2 := by rw [norm_neg]; nlinarith
    have hu_eq : -u = r • θ_u := by simp [θ_u, smul_smul, mul_inv_cancel₀ hr_pos.ne']
    have hf : euc4FstCLM (spOutA_ext ε (handleToEuc4 p)) = (1 + spOutA_rhoEff ε r * Real.cos α) • e1 := by
      have h1 : euc4FstCLM (spOutA_ext ε (handleToEuc4 p)) = spOutA_R1Hat ε r β • swarmDiskShift2D (-u) := by
        simp [spOutA_ext, handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, u, w, r, β]
      rw [h1, swarmDiskShift2D_eq_angleShift hu_sq, hu_eq, swarmAngleShift2D_smul_pos hr_pos, smul_smul,
        hhat, div_mul_cancel₀ _ hr_pos.ne']
    have hs : euc4SndCLM (spOutA_ext ε (handleToEuc4 p)) = (1 + spOutA_rhoEff ε r * Real.sin α) • e2 := by
      simp [spOutA_ext, spOutA_R2, handleToEuc4, euc4FstCLM, euc4SndCLM,
        euc4ToEuc2Prod_euc2ProdToEuc4, u, w, r, β, α, e2]
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod (spOutA_ext ε (handleToEuc4 p))]
    exact congrArg euc2ProdToEuc4 (Prod.ext hf hs)
  rw [hz_eq, hz₀_eq]
  let dρ : ℝ := spOutA_rhoEff ε r - Real.sqrt 2 / 64
  have hsub : euc2ProdToEuc4 ((1 + spOutA_rhoEff ε r * Real.cos α) • e1,
        (1 + spOutA_rhoEff ε r * Real.sin α) • e2) -
      euc2ProdToEuc4 ((1 + Real.sqrt 2 / 64 * Real.cos α) • e1,
        (1 + Real.sqrt 2 / 64 * Real.sin α) • e2) =
      euc2ProdToEuc4 ((dρ * Real.cos α) • e1, (dρ * Real.sin α) • e2) := by
    change euc2ProdToEuc4CLM _ - euc2ProdToEuc4CLM _ = euc2ProdToEuc4CLM _
    rw [← map_sub]
    refine congrArg euc2ProdToEuc4CLM (Prod.ext ?_ ?_)
    · change (1 + spOutA_rhoEff ε r * Real.cos α) • e1 - (1 + Real.sqrt 2 / 64 * Real.cos α) • e1 = _
      rw [← sub_smul]; congr 1; dsimp only [dρ]; ring
    · change (1 + spOutA_rhoEff ε r * Real.sin α) • e2 - (1 + Real.sqrt 2 / 64 * Real.sin α) • e2 = _
      rw [← sub_smul]; congr 1; dsimp only [dρ]; ring
  rw [hsub]
  obtain ⟨hρlo, hρhi⟩ := spOutA_rhoEff_bounds hε0 hr1
  have hsqn : ‖euc2ProdToEuc4 ((dρ * Real.cos α) • e1, (dρ * Real.sin α) • e2)‖ ^ 2 = dρ ^ 2 := by
    rw [spOutA_euc4_norm_sq, norm_smul, norm_smul, show ‖e1‖ = 1 by rw [norm_swarmAngleShift2D, hθu_norm],
      show ‖e2‖ = 1 by rw [norm_rotAngle2D, norm_torusBaseE0], mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    have hcs := Real.cos_sq_add_sin_sq α
    nlinarith
  have hdρ0 : 0 ≤ dρ := by dsimp only [dρ]; linarith
  have hdρ1 : dρ ≤ ε := by dsimp only [dρ]; linarith
  nlinarith [norm_nonneg (euc2ProdToEuc4 ((dρ * Real.cos α) • e1, (dρ * Real.sin α) • e2))]

/-- **Uniform `ε`-Proximity Theorem (`spOutA_ext_near_stage_or_meridianA`)**:
For EVERY `0 < ε ≤ 1/128` and EVERY `p : StandardHandle` with `1/2 ≤ ‖p.1‖`, `spOutA_ext ε p` lies
within Euclidean distance `≤ ε` of
`swarmModelStage.toThickened.thickening ∪ swarmModelMeridianA.framing '' {q | 1/2 ≤ ‖q.1‖}`! -/
theorem spOutA_ext_near_stage_or_meridianA {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 128)
    (p : StandardHandle) (hp : 1 / 2 ≤ ‖(p.1 : Euc 2)‖) :
    ∃ z₀ ∈ swarmModelStage.toThickened.thickening ∪
        swarmModelMeridianA.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖},
      ‖spOutA_ext ε (handleToEuc4 p) - z₀‖ ≤ ε := by
  by_cases h25 : ‖(p.1 : Euc 2)‖ ≤ 25 / 32
  · let q : StandardHandle := (p.1, ⟨spOutA_flipW1 p.2.1, by
      rw [mem_closedBall_zero_iff, spOutA_flipW1_norm]; exact mem_closedBall_zero_iff.mp p.2.2⟩)
    refine ⟨swarmModelMeridianA.framing q, Or.inr ⟨q, hp, rfl⟩, ?_⟩
    have heq := spOutA_ext_eq_inner ε (z := handleToEuc4 p) (by simpa [handleToEuc4, euc4FstCLM] using h25)
    have hq_eq : swarmModelMeridianA.framing q =
        swarmMeridianAExt (euc2ProdToEuc4 (euc4FstCLM (handleToEuc4 p), spOutA_flipW1 (euc4SndCLM (handleToEuc4 p)))) := rfl
    rw [heq, hq_eq, sub_self, norm_zero]; exact hε0.le
  · push Not at h25
    by_cases h78 : ‖(p.1 : Euc 2)‖ ≤ 7 / 8
    · obtain ⟨z₀, hz₀, hd⟩ := spOutA_near_mid hε0 hε1 p h25 h78
      exact ⟨z₀, Or.inr hz₀, hd⟩
    · push Not at h78
      obtain ⟨z₀, hz₀, hd⟩ := spOutA_near_outer hε0 hε1 p h78
      exact ⟨z₀, Or.inl hz₀, hd⟩

end SpliceProximity

section SpliceRegularity

set_option maxHeartbeats 800000 in
lemma spOutA_det_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 128)
    {r β : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r ≤ 1) (hβ : |β| ≤ 1 / 8) :
    0 < deriv (fun t => spOutA_R1 ε t β) r * deriv (fun b => spOutA_R2 ε r b) β -
        deriv (fun b => spOutA_R1 ε r b) β * deriv (fun t => spOutA_R2 ε t β) r := by
  have hsq_pos : 0 < Real.sqrt 2 := by linarith [spOutA_sqrt2_bounds.1]
  obtain ⟨hcs_lo, hcs_hi⟩ := spOutA_cos_sub_sin_bounds hβ
  obtain ⟨hca_lo, hca_hi⟩ := spOutA_cos_add_sin_bounds hβ
  obtain ⟨hρlo, hρhi⟩ := spOutA_rhoEff_bounds hε0 hr1
  have hρpos : 0 < spOutA_rhoEff ε r := lt_of_lt_of_le (by positivity) hρlo
  have hρlt : spOutA_rhoEff ε r < 1 / 16 := by linarith [spOutA_sqrt2_bounds.2]
  have hτ_d : HasDerivAt spOutA_tau1 (deriv spOutA_tau1 r) r :=
    (contDiff_spOutA_tau1.differentiable (by simp) r).hasDerivAt
  have hs_d : HasDerivAt spOutA_s2 (deriv spOutA_s2 r) r :=
    (contDiff_spOutA_s2.differentiable (by simp) r).hasDerivAt
  have hρ_d : HasDerivAt (spOutA_rhoEff ε) (deriv (spOutA_rhoEff ε) r) r :=
    ((contDiff_spOutA_rhoEff ε).differentiable (by simp) r).hasDerivAt
  have hθ_d : HasDerivAt spOutA_theta (deriv spOutA_theta r) r :=
    (contDiff_spOutA_theta.differentiable (by simp) r).hasDerivAt
  have hcos_r : HasDerivAt (fun t => Real.cos (spOutA_theta t - β))
      (-Real.sin (spOutA_theta r - β) * deriv spOutA_theta r) r := by
    have h := (Real.hasDerivAt_cos (spOutA_theta r - β)).comp r (hθ_d.sub_const β)
    convert h using 1; funext t; rfl
  have hsin_r : HasDerivAt (fun t => Real.sin (spOutA_theta t - β))
      (Real.cos (spOutA_theta r - β) * deriv spOutA_theta r) r := by
    have h := (Real.hasDerivAt_sin (spOutA_theta r - β)).comp r (hθ_d.sub_const β)
    convert h using 1; funext t; rfl
  have hR2_r : deriv (fun t => spOutA_R2 ε t β) r =
      deriv (spOutA_rhoEff ε) r * Real.sin (spOutA_theta r - β) +
      spOutA_rhoEff ε r * (Real.cos (spOutA_theta r - β) * deriv spOutA_theta r) :=
    ((hρ_d.fun_mul hsin_r).const_add (1 : ℝ)).deriv
  have hR2_b : deriv (fun b => spOutA_R2 ε r b) β =
      -(spOutA_rhoEff ε r * Real.cos (spOutA_theta r - β)) := by
    have hsub : HasDerivAt (fun b => spOutA_theta r - b) (-1) β := by
      have h := (hasDerivAt_id β).const_sub (spOutA_theta r)
      convert h using 1; funext b; rfl
    have hsinb : HasDerivAt (fun b => Real.sin (spOutA_theta r - b))
        (Real.cos (spOutA_theta r - β) * (-1)) β := by
      have h := (Real.hasDerivAt_sin (spOutA_theta r - β)).comp β hsub
      convert h using 1; funext b; rfl
    have h := (hsinb.const_mul (spOutA_rhoEff ε r)).const_add (1 : ℝ)
    have heq : (fun b => spOutA_R2 ε r b) = fun y => 1 + spOutA_rhoEff ε r * Real.sin (spOutA_theta r - y) := rfl
    rw [heq, h.deriv]; ring
  set f₀ := r * (1 + (1 / 64) * (Real.cos β - Real.sin β))
  set f₁ := spOutA_s2 r * (1 + spOutA_rhoEff ε r * Real.cos (spOutA_theta r - β))
  have hf1_r_d : HasDerivAt (fun t => spOutA_s2 t * (1 + spOutA_rhoEff ε t * Real.cos (spOutA_theta t - β)))
      (deriv spOutA_s2 r * (1 + spOutA_rhoEff ε r * Real.cos (spOutA_theta r - β)) +
       spOutA_s2 r * (deriv (spOutA_rhoEff ε) r * Real.cos (spOutA_theta r - β) +
         spOutA_rhoEff ε r * (-Real.sin (spOutA_theta r - β) * deriv spOutA_theta r))) r :=
    hs_d.fun_mul ((hρ_d.fun_mul hcos_r).const_add (1 : ℝ))
  have hR1_r : deriv (fun t => spOutA_R1 ε t β) r =
      (1 - spOutA_tau1 r) * (1 + (1 / 64) * (Real.cos β - Real.sin β)) +
      deriv spOutA_tau1 r * (f₁ - f₀) +
      spOutA_tau1 r * (deriv spOutA_s2 r * (1 + spOutA_rhoEff ε r * Real.cos (spOutA_theta r - β)) +
        spOutA_s2 r * (deriv (spOutA_rhoEff ε) r * Real.cos (spOutA_theta r - β) +
          spOutA_rhoEff ε r * (-Real.sin (spOutA_theta r - β) * deriv spOutA_theta r))) := by
    have hf0_d : HasDerivAt (fun t => t * (1 + (1 / 64) * (Real.cos β - Real.sin β)))
        (1 + (1 / 64) * (Real.cos β - Real.sin β)) r := by
      simpa using (hasDerivAt_id r).mul_const (1 + (1 / 64) * (Real.cos β - Real.sin β))
    have h := ((hτ_d.const_sub (1 : ℝ)).fun_mul hf0_d).fun_add (hτ_d.fun_mul hf1_r_d)
    have heq : (fun t => spOutA_R1 ε t β) = fun i =>
        (1 - spOutA_tau1 i) * (i * (1 + 1 / 64 * (Real.cos β - Real.sin β))) +
        spOutA_tau1 i * (spOutA_s2 i * (1 + spOutA_rhoEff ε i * Real.cos (spOutA_theta i - β))) := rfl
    rw [heq, h.deriv]; dsimp only [f₀, f₁]; ring
  have hR1_b : deriv (fun b => spOutA_R1 ε r b) β =
      (1 - spOutA_tau1 r) * (r * ((1 / 64) * (-Real.sin β - Real.cos β))) +
      spOutA_tau1 r * (spOutA_s2 r * (spOutA_rhoEff ε r * Real.sin (spOutA_theta r - β))) := by
    have hcs_b : HasDerivAt (fun b => 1 + (1 / 64) * (Real.cos b - Real.sin b))
        ((1 / 64) * (-Real.sin β - Real.cos β)) β :=
      (((Real.hasDerivAt_cos β).fun_sub (Real.hasDerivAt_sin β)).const_mul (1 / 64 : ℝ)).const_add (1 : ℝ)
    have hsub : HasDerivAt (fun b => spOutA_theta r - b) (-1) β := by
      have h := (hasDerivAt_id β).const_sub (spOutA_theta r)
      convert h using 1; funext b; rfl
    have hcosb : HasDerivAt (fun b => Real.cos (spOutA_theta r - b))
        (-Real.sin (spOutA_theta r - β) * (-1)) β := by
      have h := (Real.hasDerivAt_cos (spOutA_theta r - β)).comp β hsub
      convert h using 1; funext b; rfl
    have h1 := (hcs_b.const_mul r).const_mul (1 - spOutA_tau1 r)
    have h2 := (((hcosb.const_mul (spOutA_rhoEff ε r)).const_add (1 : ℝ)).const_mul (spOutA_s2 r)).const_mul (spOutA_tau1 r)
    have h := h1.fun_add h2
    have heq : (fun b => spOutA_R1 ε r b) = fun i =>
        (1 - spOutA_tau1 r) * (r * (1 + 1 / 64 * (Real.cos i - Real.sin i))) +
        spOutA_tau1 r * (spOutA_s2 r * (1 + spOutA_rhoEff ε r * Real.cos (spOutA_theta r - i))) := rfl
    rw [heq, h.deriv]; ring
  by_cases h13 : r ≤ 13 / 16
  · have hτ0 : spOutA_tau1 r = 0 := spOutA_tau1_zero h13
    have hτ'0 : deriv spOutA_tau1 r = 0 := by
      rcases lt_or_eq_of_le h13 with hlt | rfl
      · have hev : spOutA_tau1 =ᶠ[𝓝 r] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds hlt] with t ht; exact spOutA_tau1_zero ht.le
        rw [hev.deriv_eq, deriv_const]
      · have hcont : Continuous (deriv spOutA_tau1) := contDiff_spOutA_tau1.continuous_deriv (by simp)
        have htend : Tendsto (deriv spOutA_tau1) (𝓝[<] (13 / 16 : ℝ)) (𝓝 (deriv spOutA_tau1 (13 / 16))) :=
          hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => by
          have hev : spOutA_tau1 =ᶠ[𝓝 t] fun _ => 0 := by
            filter_upwards [Iio_mem_nhds ht] with s hs; exact spOutA_tau1_zero hs.le
          exact (hev.deriv_eq.trans (deriv_const t 0)).symm))
    have hθ0 : spOutA_theta r = 3 * Real.pi / 4 := spOutA_theta_eq_3pi4 (by linarith)
    have hθ'0 : deriv spOutA_theta r = 0 := by
      have hev : spOutA_theta =ᶠ[𝓝 r] fun _ => 3 * Real.pi / 4 := by
        filter_upwards [Iio_mem_nhds (by linarith : r < 7 / 8)] with t ht; exact spOutA_theta_eq_3pi4 ht.le
      rw [hev.deriv_eq, deriv_const]
    have hρ'nn : 0 ≤ deriv (spOutA_rhoEff ε) r := deriv_spOutA_rhoEff_nonneg hε0 h13
    have hcos_neg : Real.cos (3 * Real.pi / 4 - β) < 0 := by
      rw [spOutA_cos_3pi4_sub]; exact div_neg_of_neg_of_pos (by linarith) hsq_pos
    have hsin_pos : 0 < Real.sin (3 * Real.pi / 4 - β) := by
      rw [spOutA_sin_3pi4_sub]; exact div_pos (by linarith) hsq_pos
    rw [hR1_r, hR2_b, hR1_b, hR2_r, hτ0, hτ'0, hθ0, hθ'0]
    have ht1 : 0 < (1 + (1 / 64) * (Real.cos β - Real.sin β)) * (-(spOutA_rhoEff ε r * Real.cos (3 * Real.pi / 4 - β))) :=
      mul_pos (by linarith) (by nlinarith)
    have hneg_rb : 0 ≤ -(r * ((1 / 64) * (-Real.sin β - Real.cos β))) := by nlinarith
    have ht2 : 0 ≤ -(r * ((1 / 64) * (-Real.sin β - Real.cos β))) *
        (deriv (spOutA_rhoEff ε) r * Real.sin (3 * Real.pi / 4 - β)) :=
      mul_nonneg hneg_rb (mul_nonneg hρ'nn hsin_pos.le)
    linarith
  · push Not at h13
    by_cases h27 : r ≤ 27 / 32
    · have hρ'0 : deriv (spOutA_rhoEff ε) r = 0 := by
        have hev : spOutA_rhoEff ε =ᶠ[𝓝 r] fun _ => Real.sqrt 2 / 64 + ε := by
          filter_upwards [Ioo_mem_nhds h13 (by linarith : r < 55 / 64)] with t ht
          exact spOutA_rhoEff_mid ε ht.1.le ht.2.le
        rw [hev.deriv_eq, deriv_const]
      have hθ0 : spOutA_theta r = 3 * Real.pi / 4 := spOutA_theta_eq_3pi4 (by linarith)
      have hθ'0 : deriv spOutA_theta r = 0 := by
        have hev : spOutA_theta =ᶠ[𝓝 r] fun _ => 3 * Real.pi / 4 := by
          filter_upwards [Iio_mem_nhds (by linarith : r < 7 / 8)] with t ht; exact spOutA_theta_eq_3pi4 ht.le
        rw [hev.deriv_eq, deriv_const]
      have hs'pos : 0 < deriv spOutA_s2 r := deriv_spOutA_s2_pos (by linarith)
      obtain ⟨hτ0, hτ1⟩ := spOutA_tau1_bounds r
      have hτ'nn : 0 ≤ deriv spOutA_tau1 r := deriv_spOutA_tau1_nonneg r
      have hcos_neg : Real.cos (3 * Real.pi / 4 - β) < 0 := by
        rw [spOutA_cos_3pi4_sub]; exact div_neg_of_neg_of_pos (by linarith) hsq_pos
      have hfac_lo : 7 / 8 < 1 + spOutA_rhoEff ε r * Real.cos (3 * Real.pi / 4 - β) := by
        nlinarith [(abs_le.mp (Real.abs_cos_le_one (3 * Real.pi / 4 - β))).1]
      have hf1_gt_f0 : f₀ < f₁ := by
        dsimp only [f₀, f₁]
        rw [hθ0, spOutA_cos_3pi4_sub, spOutA_s2_eq_a h27]
        have ha_ge : (23 / 25 : ℝ) ≤ spOutA_a r := by unfold spOutA_a; linarith
        have hρ_div : spOutA_rhoEff ε r / Real.sqrt 2 ≤ 3 / 128 := by
          rw [div_le_iff₀ hsq_pos]; linarith [spOutA_sqrt2_bounds.1]
        have hfac2 : 1 - (3 / 128 : ℝ) * (5 / 4) ≤
            1 + spOutA_rhoEff ε r * (-(Real.cos β - Real.sin β) / Real.sqrt 2) := by
          have heq : spOutA_rhoEff ε r * (-(Real.cos β - Real.sin β) / Real.sqrt 2) =
              -(spOutA_rhoEff ε r / Real.sqrt 2) * (Real.cos β - Real.sin β) := by ring
          rw [heq]
          have h1 : (spOutA_rhoEff ε r / Real.sqrt 2) * (Real.cos β - Real.sin β) ≤ (3 / 128) * (5 / 4) :=
            mul_le_mul hρ_div hcs_hi (by linarith) (by norm_num)
          linarith
        have h1 : r * (1 + (1 / 64) * (Real.cos β - Real.sin β)) ≤ (27 / 32 : ℝ) * (1 + (1 / 64) * (5 / 4)) :=
          mul_le_mul h27 (by linarith) (by linarith) (by norm_num)
        have h2 : (23 / 25 : ℝ) * (1 - (3 / 128) * (5 / 4)) ≤
            spOutA_a r * (1 + spOutA_rhoEff ε r * (-(Real.cos β - Real.sin β) / Real.sqrt 2)) :=
          mul_le_mul ha_ge hfac2 (by norm_num) (by linarith)
        linarith
      rw [hR1_r, hR2_b, hR1_b, hR2_r, hρ'0, hθ0, hθ'0]
      simp only [zero_mul, add_zero, mul_zero, sub_zero]
      have htA : 0 < 1 + (1 / 64) * (Real.cos β - Real.sin β) := by linarith
      have htB : 0 < deriv spOutA_s2 r * (1 + spOutA_rhoEff ε r * Real.cos (3 * Real.pi / 4 - β)) :=
        mul_pos hs'pos (by linarith)
      have hmix : 0 < (1 - spOutA_tau1 r) * (1 + (1 / 64) * (Real.cos β - Real.sin β)) +
          spOutA_tau1 r * (deriv spOutA_s2 r * (1 + spOutA_rhoEff ε r * Real.cos (3 * Real.pi / 4 - β))) := by
        by_cases hτ : spOutA_tau1 r = 0
        · rw [hτ]; linarith
        · nlinarith [lt_of_le_of_ne hτ0 (Ne.symm hτ)]
      have ht3 : 0 ≤ deriv spOutA_tau1 r * (f₁ - f₀) := mul_nonneg hτ'nn (by linarith)
      exact mul_pos (by linarith) (by nlinarith)
    · push Not at h27
      have hτ1 : spOutA_tau1 r = 1 := spOutA_tau1_one h27.le
      have hτ'0 : deriv spOutA_tau1 r = 0 := by
        have hev : spOutA_tau1 =ᶠ[𝓝 r] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds h27] with t ht; exact spOutA_tau1_one ht.le
        rw [hev.deriv_eq, deriv_const]
      by_cases h78 : r ≤ 7 / 8
      · have hθ0 : spOutA_theta r = 3 * Real.pi / 4 := spOutA_theta_eq_3pi4 h78
        have hθ'0 : deriv spOutA_theta r = 0 := by
          rcases lt_or_eq_of_le h78 with hlt | rfl
          · have hev : spOutA_theta =ᶠ[𝓝 r] fun _ => 3 * Real.pi / 4 := by
              filter_upwards [Iio_mem_nhds hlt] with t ht; exact spOutA_theta_eq_3pi4 ht.le
            rw [hev.deriv_eq, deriv_const]
          · have hcont : Continuous (deriv spOutA_theta) := contDiff_spOutA_theta.continuous_deriv (by simp)
            have htend : Tendsto (deriv spOutA_theta) (𝓝[<] (7 / 8 : ℝ)) (𝓝 (deriv spOutA_theta (7 / 8))) :=
              hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => by
              have hev : spOutA_theta =ᶠ[𝓝 t] fun _ => 3 * Real.pi / 4 := by
                filter_upwards [Iio_mem_nhds ht] with s hs; exact spOutA_theta_eq_3pi4 hs.le
              exact (hev.deriv_eq.trans (deriv_const t _)).symm))
        have hcos_neg : Real.cos (3 * Real.pi / 4 - β) < 0 := by
          rw [spOutA_cos_3pi4_sub]; exact div_neg_of_neg_of_pos (by linarith) hsq_pos
        have hfac_pos : 0 < 1 + spOutA_rhoEff ε r * Real.cos (3 * Real.pi / 4 - β) := by
          nlinarith [(abs_le.mp (Real.abs_cos_le_one (3 * Real.pi / 4 - β))).1]
        have hρ'np : deriv (spOutA_rhoEff ε) r ≤ 0 := deriv_spOutA_rhoEff_nonpos hε0 h27.le
        obtain ⟨hs0, _⟩ := spOutA_s2_bounds (r := r) (by linarith)
        have hs'nn : 0 ≤ deriv spOutA_s2 r := by
          rcases lt_or_eq_of_le h78 with hlt | rfl
          · exact (deriv_spOutA_s2_pos hlt).le
          · have hcont : Continuous (deriv spOutA_s2) := contDiff_spOutA_s2.continuous_deriv (by simp)
            have htend : Tendsto (deriv spOutA_s2) (𝓝[<] (7 / 8 : ℝ)) (𝓝 (deriv spOutA_s2 (7 / 8))) :=
              hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht => (deriv_spOutA_s2_pos ht).le)
        rw [hR1_r, hR2_b, hR1_b, hR2_r, hτ1, hτ'0, hθ0, hθ'0]
        have halg :
            ((1 - 1) * (1 + 1 / 64 * (Real.cos β - Real.sin β)) + 0 * (f₁ - f₀) +
              1 * (deriv spOutA_s2 r * (1 + spOutA_rhoEff ε r * Real.cos (3 * Real.pi / 4 - β)) +
                spOutA_s2 r * (deriv (spOutA_rhoEff ε) r * Real.cos (3 * Real.pi / 4 - β) +
                  spOutA_rhoEff ε r * (-Real.sin (3 * Real.pi / 4 - β) * 0)))) *
            -(spOutA_rhoEff ε r * Real.cos (3 * Real.pi / 4 - β)) -
            ((1 - 1) * (r * (1 / 64 * (-Real.sin β - Real.cos β))) +
              1 * (spOutA_s2 r * (spOutA_rhoEff ε r * Real.sin (3 * Real.pi / 4 - β)))) *
            (deriv (spOutA_rhoEff ε) r * Real.sin (3 * Real.pi / 4 - β) +
              spOutA_rhoEff ε r * (Real.cos (3 * Real.pi / 4 - β) * 0)) =
            deriv spOutA_s2 r * (1 + spOutA_rhoEff ε r * Real.cos (3 * Real.pi / 4 - β)) *
              (-(spOutA_rhoEff ε r * Real.cos (3 * Real.pi / 4 - β))) +
            spOutA_s2 r * (-deriv (spOutA_rhoEff ε) r) * spOutA_rhoEff ε r *
              (Real.cos (3 * Real.pi / 4 - β) ^ 2 + Real.sin (3 * Real.pi / 4 - β) ^ 2) := by ring
        rw [halg, Real.cos_sq_add_sin_sq, mul_one]
        have ht1 : 0 ≤ deriv spOutA_s2 r * (1 + spOutA_rhoEff ε r * Real.cos (3 * Real.pi / 4 - β)) *
            (-(spOutA_rhoEff ε r * Real.cos (3 * Real.pi / 4 - β))) :=
          mul_nonneg (mul_nonneg hs'nn hfac_pos.le) (by nlinarith)
        have ht2 : 0 ≤ spOutA_s2 r * (-deriv (spOutA_rhoEff ε) r) * spOutA_rhoEff ε r :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) hρpos.le
        by_cases h55 : 55 / 64 < r
        · have hρ'neg : deriv (spOutA_rhoEff ε) r < 0 := deriv_spOutA_rhoEff_neg hε0 h55
          have ht2p : 0 < spOutA_s2 r * (-deriv (spOutA_rhoEff ε) r) * spOutA_rhoEff ε r :=
            mul_pos (mul_pos (by linarith) (by linarith)) hρpos
          linarith
        · push Not at h55
          have hs'p : 0 < deriv spOutA_s2 r := deriv_spOutA_s2_pos (by linarith)
          have ht1p : 0 < deriv spOutA_s2 r * (1 + spOutA_rhoEff ε r * Real.cos (3 * Real.pi / 4 - β)) *
              (-(spOutA_rhoEff ε r * Real.cos (3 * Real.pi / 4 - β))) :=
            mul_pos (mul_pos hs'p hfac_pos) (by nlinarith)
          linarith
      · push Not at h78
        have hs1 : spOutA_s2 r = 1 := spOutA_s2_eq_one h78.le
        have hs'0 : deriv spOutA_s2 r = 0 := by
          have hev : spOutA_s2 =ᶠ[𝓝 r] fun _ => 1 := by
            filter_upwards [Ioi_mem_nhds h78] with t ht; exact spOutA_s2_eq_one ht.le
          rw [hev.deriv_eq, deriv_const]
        have hρ'neg : deriv (spOutA_rhoEff ε) r < 0 := deriv_spOutA_rhoEff_neg hε0 (by linarith)
        rw [hR1_r, hR2_b, hR1_b, hR2_r, hτ1, hτ'0, hs1, hs'0]
        have halg :
            ((1 - 1) * (1 + 1 / 64 * (Real.cos β - Real.sin β)) + 0 * (f₁ - f₀) +
              1 * (0 * (1 + spOutA_rhoEff ε r * Real.cos (spOutA_theta r - β)) +
                1 * (deriv (spOutA_rhoEff ε) r * Real.cos (spOutA_theta r - β) +
                  spOutA_rhoEff ε r * (-Real.sin (spOutA_theta r - β) * deriv spOutA_theta r)))) *
            -(spOutA_rhoEff ε r * Real.cos (spOutA_theta r - β)) -
            ((1 - 1) * (r * (1 / 64 * (-Real.sin β - Real.cos β))) +
              1 * (1 * (spOutA_rhoEff ε r * Real.sin (spOutA_theta r - β)))) *
            (deriv (spOutA_rhoEff ε) r * Real.sin (spOutA_theta r - β) +
              spOutA_rhoEff ε r * (Real.cos (spOutA_theta r - β) * deriv spOutA_theta r)) =
            (-deriv (spOutA_rhoEff ε) r) * spOutA_rhoEff ε r *
              (Real.cos (spOutA_theta r - β) ^ 2 + Real.sin (spOutA_theta r - β) ^ 2) := by ring
        rw [halg, Real.cos_sq_add_sin_sq, mul_one]
        exact mul_pos (by linarith) hρpos

set_option maxHeartbeats 800000 in
/-- **Regularity (`spOutA_ext_bijective_fderiv`)**: `fderiv ℝ (spOutA_ext ε) (handleToEuc4 p)` is
bijective at EVERY `p : StandardHandle` with `1/2 ≤ ‖p.1‖`! -/
theorem spOutA_ext_bijective_fderiv {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 128)
    (p : StandardHandle) (hp : 1 / 2 ≤ ‖(p.1 : Euc 2)‖) :
    Function.Bijective (fderiv ℝ (spOutA_ext ε) (handleToEuc4 p)) := by
  let z₀ : Euc4 := handleToEuc4 p
  have hr0 : 0 < ‖(p.1 : Euc 2)‖ := by linarith
  have hr1 : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
  have hw1 : |(p.2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans (mem_closedBall_zero_iff.mp p.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hne : -(p.1 : Euc 2) ≠ 0 := neg_ne_zero.mpr (norm_pos_iff.mp hr0)
  obtain ⟨φ, hφ⟩ := euc2_polar_repr hne
  have hnorm_neg : ‖-(p.1 : Euc 2)‖ = ‖(p.1 : Euc 2)‖ := norm_neg _
  let q₀ : Euc4 := WithLp.toLp 2 ![‖(p.1 : Euc 2)‖, φ, (p.2 : Euc 2) 0, (p.2 : Euc 2) 1]
  let P2 : Euc 2 → Euc 2 := fun v => v 0 • rotAngle2D (v 1) torusBaseE0
  let P_in : Euc4 → Euc4 := fun q => euc2ProdToEuc4 (-(P2 (euc4FstCLM q)), euc4SndCLM q)
  let P_out : Euc4 → Euc4 := fun q => euc2ProdToEuc4 (P2 (euc4FstCLM q), P2 (euc4SndCLM q))
  let M4 : Euc4 → Euc4 := fun q =>
    WithLp.toLp 2 ![spOutA_R1 ε (q 0) (q 3 / 8),
      q 1 + swarmDiskCutoff (q 0 ^ 2) * (1 / 16 - (7 / 8 : ℝ) * Real.sin (q 1)),
      spOutA_R2 ε (q 0) (q 3 / 8), swarmShiftAngle (q 2 / 8)]
  have hPin_q0 : P_in q₀ = z₀ := by
    have hf : P2 (euc4FstCLM q₀) = -(p.1 : Euc 2) := by
      change ‖(p.1 : Euc 2)‖ • rotAngle2D φ torusBaseE0 = -(p.1 : Euc 2)
      rw [← hnorm_neg]; exact hφ.symm
    have hs : euc4SndCLM q₀ = p.2.1 := by ext i; fin_cases i <;> rfl
    dsimp only [P_in, z₀, handleToEuc4]; rw [hf, hs, neg_neg]
  have hPin_cd : ContDiff ℝ ∞ P_in :=
    euc2ProdToEuc4CLM.contDiff.comp (((contDiff_outA_polar2D.comp euc4FstCLM.contDiff).neg).prodMk euc4SndCLM.contDiff)
  have hPout_cd : ContDiff ℝ ∞ P_out :=
    euc2ProdToEuc4CLM.contDiff.comp ((contDiff_outA_polar2D.comp euc4FstCLM.contDiff).prodMk
      (contDiff_outA_polar2D.comp euc4SndCLM.contDiff))
  have hM4_cd : ContDiff ℝ ∞ M4 := by
    have h0 : ContDiff ℝ ∞ (fun q : Euc4 => q 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
    have h1 : ContDiff ℝ ∞ (fun q : Euc4 => q 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
    have h2 : ContDiff ℝ ∞ (fun q : Euc4 => q 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
    have h3 : ContDiff ℝ ∞ (fun q : Euc4 => q 3) := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
    have hcut : ContDiff ℝ ∞ (fun q : Euc4 => swarmDiskCutoff (q 0 ^ 2)) :=
      Real.smoothTransition.contDiff.comp (contDiff_const.mul ((h0.pow 2).sub contDiff_const))
    have hβq : ContDiff ℝ ∞ (fun q : Euc4 => q 3 / 8) := h3.div_const 8
    have hτq : ContDiff ℝ ∞ (fun q : Euc4 => spOutA_tau1 (q 0)) := contDiff_spOutA_tau1.comp h0
    have hsq : ContDiff ℝ ∞ (fun q : Euc4 => spOutA_s2 (q 0)) := contDiff_spOutA_s2.comp h0
    have hρq : ContDiff ℝ ∞ (fun q : Euc4 => spOutA_rhoEff ε (q 0)) := (contDiff_spOutA_rhoEff ε).comp h0
    have hθq : ContDiff ℝ ∞ (fun q : Euc4 => spOutA_theta (q 0)) := contDiff_spOutA_theta.comp h0
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact ((contDiff_const.sub hτq).mul (h0.mul (contDiff_const.add
        (contDiff_const.mul ((Real.contDiff_cos.comp hβq).sub (Real.contDiff_sin.comp hβq)))))).add
        (hτq.mul (hsq.mul (contDiff_const.add (hρq.mul (Real.contDiff_cos.comp (hθq.sub hβq))))))
    · exact h1.add (hcut.mul (contDiff_const.sub (contDiff_const.mul (Real.contDiff_sin.comp h1))))
    · exact contDiff_const.add (hρq.mul (Real.contDiff_sin.comp (hθq.sub hβq)))
    · exact contDiff_swarmShiftAngle.comp (h2.div_const 8)
  have hComp_ev : (spOutA_ext ε ∘ P_in) =ᶠ[𝓝 q₀] (P_out ∘ M4) := by
    have hq0_pos : (0 : ℝ) < q₀ 0 := hr0
    filter_upwards [(isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).mem_nhds hq0_pos] with q hq
    have hq' : 0 < q 0 := hq
    have hq_norm : ‖-(P2 (euc4FstCLM q))‖ = q 0 := by
      change ‖-(q 0 • rotAngle2D (q 1) torusBaseE0)‖ = q 0
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hq'.le, norm_rotAngle2D, norm_torusBaseE0, mul_one]
    have hds : swarmDiskShift2D (P2 (euc4FstCLM q)) =
        q 0 • rotAngle2D (q 1 + swarmDiskCutoff (q 0 ^ 2) * (1 / 16 - (7 / 8 : ℝ) * Real.sin (q 1))) torusBaseE0 :=
      swarmDiskShift2D_smul_rotBase hq' (q 1)
    change spOutA_ext ε (P_in q) = P_out (M4 q)
    have hfst : euc4FstCLM (P_in q) = -(P2 (euc4FstCLM q)) := by
      simp [P_in, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsnd : euc4SndCLM (P_in q) = euc4SndCLM q := by
      simp [P_in, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    unfold spOutA_ext; dsimp only
    rw [hfst, hsnd, hq_norm, neg_neg, hds, smul_smul, spOutA_R1Hat_mul]
    rfl
  have hR1_pos : 0 < (M4 q₀) 0 := by
    change 0 < spOutA_R1 ε ‖(p.1 : Euc 2)‖ ((p.2 : Euc 2) 1 / 8)
    obtain ⟨hcs_lo, _⟩ := spOutA_cos_sub_sin_bounds hw1
    obtain ⟨hτ0, hτ1⟩ := spOutA_tau1_bounds ‖(p.1 : Euc 2)‖
    by_cases h13 : ‖(p.1 : Euc 2)‖ ≤ 13 / 16
    · unfold spOutA_R1; rw [spOutA_tau1_zero h13]; nlinarith
    · push Not at h13
      obtain ⟨hs0, _⟩ := spOutA_s2_bounds h13.le
      have hρhi := (spOutA_rhoEff_bounds hε0 hr1).2
      have hρnn : 0 ≤ spOutA_rhoEff ε ‖(p.1 : Euc 2)‖ := le_trans (by positivity) (spOutA_rhoEff_bounds hε0 hr1).1
      have hρlt : spOutA_rhoEff ε ‖(p.1 : Euc 2)‖ < 1 / 16 := by linarith [spOutA_sqrt2_bounds.2]
      have hfac : 0 < 1 + spOutA_rhoEff ε ‖(p.1 : Euc 2)‖ * Real.cos (spOutA_theta ‖(p.1 : Euc 2)‖ - (p.2 : Euc 2) 1 / 8) := by
        nlinarith [(abs_le.mp (Real.abs_cos_le_one (spOutA_theta ‖(p.1 : Euc 2)‖ - (p.2 : Euc 2) 1 / 8))).1]
      have ht1 : 0 < ‖(p.1 : Euc 2)‖ * (1 + (1 / 64) * (Real.cos ((p.2 : Euc 2) 1 / 8) - Real.sin ((p.2 : Euc 2) 1 / 8))) := by
        nlinarith
      have ht2 : 0 < spOutA_s2 ‖(p.1 : Euc 2)‖ * (1 + spOutA_rhoEff ε ‖(p.1 : Euc 2)‖ *
          Real.cos (spOutA_theta ‖(p.1 : Euc 2)‖ - (p.2 : Euc 2) 1 / 8)) := mul_pos (by linarith) hfac
      unfold spOutA_R1
      by_cases hτ : spOutA_tau1 ‖(p.1 : Euc 2)‖ = 0
      · rw [hτ]; linarith
      · nlinarith [lt_of_le_of_ne hτ0 (Ne.symm hτ)]
  have hR2_pos : 0 < (M4 q₀) 2 :=
    lt_trans zero_lt_one (spOutA_R1_R2_pos hε0 hε1 (norm_nonneg _) hr1 hw1).2.1
  have hPout_bij : Function.Bijective (fderiv ℝ P_out (M4 q₀)) := by
    have hfd : fderiv ℝ P_out (M4 q₀) =
        euc2ProdToEuc4CLM.comp (((fderiv ℝ P2 (euc4FstCLM (M4 q₀))).comp euc4FstCLM).prod
          ((fderiv ℝ P2 (euc4SndCLM (M4 q₀))).comp euc4SndCLM)) :=
      (euc2ProdToEuc4CLM.hasFDerivAt.comp (M4 q₀)
        (((contDiff_outA_polar2D.differentiable (by simp) _).hasFDerivAt.comp (M4 q₀) euc4FstCLM.hasFDerivAt).prodMk
         ((contDiff_outA_polar2D.differentiable (by simp) _).hasFDerivAt.comp (M4 q₀) euc4SndCLM.hasFDerivAt))).fderiv
    have hb1 : Function.Bijective (fderiv ℝ P2 (euc4FstCLM (M4 q₀))) :=
      outA_polar2D_bij (by simpa [euc4FstCLM, euc4ToEuc2Prod] using hR1_pos)
    have hb2 : Function.Bijective (fderiv ℝ P2 (euc4SndCLM (M4 q₀))) :=
      outA_polar2D_bij (by simpa [euc4SndCLM, euc4ToEuc2Prod] using hR2_pos)
    rw [hfd]
    have hinj : Function.Injective (euc2ProdToEuc4CLM.comp (((fderiv ℝ P2 (euc4FstCLM (M4 q₀))).comp euc4FstCLM).prod
        ((fderiv ℝ P2 (euc4SndCLM (M4 q₀))).comp euc4SndCLM))) := by
      rw [injective_iff_map_eq_zero]; intro v hv
      have hpr := congrArg euc4ToEuc2Prod hv
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply] at hpr
      have hz42 : euc4ToEuc2Prod 0 = (0, 0) :=
        Prod.ext (by ext i; fin_cases i <;> simp [euc4ToEuc2Prod, mkEuc2])
          (by ext i; fin_cases i <;> simp [euc4ToEuc2Prod, mkEuc2])
      have hpr' : (fderiv ℝ P2 (euc4FstCLM (M4 q₀)) (euc4FstCLM v),
          fderiv ℝ P2 (euc4SndCLM (M4 q₀)) (euc4SndCLM v)) = (0, 0) := by
        calc _ = euc4ToEuc2Prod (euc2ProdToEuc4CLM
              ((fderiv ℝ P2 (euc4FstCLM (M4 q₀))) (euc4FstCLM v),
               (fderiv ℝ P2 (euc4SndCLM (M4 q₀))) (euc4SndCLM v))) :=
              (euc4ToEuc2Prod_euc2ProdToEuc4 _).symm
          _ = euc4ToEuc2Prod 0 := hpr
          _ = (0, 0) := hz42
      have hv1 : euc4FstCLM v = 0 := hb1.1 ((congrArg Prod.fst hpr').trans (map_zero _).symm)
      have hv2 : euc4SndCLM v = 0 := hb2.1 ((congrArg Prod.snd hpr').trans (map_zero _).symm)
      calc v = euc2ProdToEuc4 (euc4ToEuc2Prod v) := (euc2ProdToEuc4_euc4ToEuc2Prod v).symm
        _ = euc2ProdToEuc4 (0, 0) := by congr 1; exact Prod.ext hv1 hv2
        _ = 0 := by ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hM4_bij : Function.Bijective (fderiv ℝ M4 q₀) := by
    let r := ‖(p.1 : Euc 2)‖
    let β := (p.2 : Euc 2) 1 / 8
    let a11 := deriv (fun t => spOutA_R1 ε t β) r
    let a14 := deriv (fun b => spOutA_R1 ε r b) β / 8
    let a21 := deriv (fun t => swarmDiskCutoff (t ^ 2)) r * (1 / 16 - (7 / 8 : ℝ) * Real.sin φ)
    let a22 := 1 - swarmDiskCutoff (r ^ 2) * ((7 / 8 : ℝ) * Real.cos φ)
    let a31 := deriv (fun t => spOutA_R2 ε t β) r
    let a34 := deriv (fun b => spOutA_R2 ε r b) β / 8
    let a43 := deriv swarmShiftAngle ((p.2 : Euc 2) 0 / 8) / 8
    have hM4_diff : DifferentiableAt ℝ M4 q₀ := hM4_cd.differentiable (by simp) q₀
    have hR1_r_d : HasDerivAt (fun t => spOutA_R1 ε t β) a11 r :=
      ((contDiff_spOutA_R1 ε).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) r |>.hasDerivAt
    have hR1_b_d : HasDerivAt (fun b => spOutA_R1 ε r b) (deriv (fun b => spOutA_R1 ε r b) β) β :=
      ((contDiff_spOutA_R1 ε).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) β |>.hasDerivAt
    have hR2_r_d : HasDerivAt (fun t => spOutA_R2 ε t β) a31 r :=
      ((contDiff_spOutA_R2 ε).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) r |>.hasDerivAt
    have hR2_b_d : HasDerivAt (fun b => spOutA_R2 ε r b) (deriv (fun b => spOutA_R2 ε r b) β) β :=
      ((contDiff_spOutA_R2 ε).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) β |>.hasDerivAt
    have hcut_cd : ContDiff ℝ ∞ (fun t : ℝ => swarmDiskCutoff (t ^ 2)) :=
      Real.smoothTransition.contDiff.comp (contDiff_const.mul ((contDiff_id.pow 2).sub contDiff_const))
    have hcut_d : HasDerivAt (fun t => swarmDiskCutoff (t ^ 2)) (deriv (fun t => swarmDiskCutoff (t ^ 2)) r) r :=
      (hcut_cd.differentiable (by simp) r).hasDerivAt
    have hadd_r : HasDerivAt (fun t : ℝ => r + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add r
    have hcol0 : fderiv ℝ M4 q₀ (EuclideanSpace.single (0 : Fin 4) 1) = WithLp.toLp 2 ![a11, a21, a31, 0] := by
      refine outA_fderiv_single_eq hM4_diff (0 : Fin 4) _ (outA_hasDerivAt_euc4 ?_ ?_ ?_ ?_)
      · have h0 : HasDerivAt (fun t => spOutA_R1 ε t β) a11 (r + 0) := by rwa [add_zero]
        convert h0.comp (0 : ℝ) hadd_r using 1
        · funext t; simp [M4, q₀, r, β, EuclideanSpace.single]
        · ring
      · have hc0 : HasDerivAt (fun t => swarmDiskCutoff (t ^ 2)) (deriv (fun t => swarmDiskCutoff (t ^ 2)) r) (r + 0) := by
          rwa [add_zero]
        have h1 := (hc0.comp (0 : ℝ) hadd_r).mul_const (1 / 16 - (7 / 8 : ℝ) * Real.sin φ)
        convert h1.const_add φ using 1
        · funext t; simp [M4, q₀, r, EuclideanSpace.single]
        · dsimp only [a21]; ring
      · have h2 : HasDerivAt (fun t => spOutA_R2 ε t β) a31 (r + 0) := by rwa [add_zero]
        convert h2.comp (0 : ℝ) hadd_r using 1
        · funext t; simp [M4, q₀, r, β, EuclideanSpace.single]
        · ring
      · exact outA_hasDerivAt_const_zero (fun t => by simp [M4, q₀, EuclideanSpace.single])
    have hcol1 : fderiv ℝ M4 q₀ (EuclideanSpace.single (1 : Fin 4) 1) = WithLp.toLp 2 ![0, a22, 0, 0] := by
      refine outA_fderiv_single_eq hM4_diff (1 : Fin 4) _ (outA_hasDerivAt_euc4 ?_ ?_ ?_ ?_)
      · exact outA_hasDerivAt_const_zero (fun t => by simp [M4, q₀, EuclideanSpace.single])
      · have hadd_φ : HasDerivAt (fun t : ℝ => φ + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add φ
        have hsin : HasDerivAt (fun t : ℝ => Real.sin (φ + t)) (Real.cos φ) 0 := by
          convert (Real.hasDerivAt_sin (φ + 0)).comp (0 : ℝ) hadd_φ using 1
          · funext t; rfl
          · simp
        have h1 := hadd_φ.fun_add
          (((hsin.const_mul (7 / 8 : ℝ)).const_sub (1 / 16 : ℝ)).const_mul (swarmDiskCutoff (r ^ 2)))
        convert h1 using 1
        · funext t; simp [M4, q₀, r, EuclideanSpace.single]
        · dsimp only [a22]; ring
      · exact outA_hasDerivAt_const_zero (fun t => by simp [M4, q₀, EuclideanSpace.single])
      · exact outA_hasDerivAt_const_zero (fun t => by simp [M4, q₀, EuclideanSpace.single])
    have hcol2 : fderiv ℝ M4 q₀ (EuclideanSpace.single (2 : Fin 4) 1) = WithLp.toLp 2 ![0, 0, 0, a43] := by
      refine outA_fderiv_single_eq hM4_diff (2 : Fin 4) _ (outA_hasDerivAt_euc4 ?_ ?_ ?_ ?_)
      · exact outA_hasDerivAt_const_zero (fun t => by simp [M4, q₀, EuclideanSpace.single])
      · exact outA_hasDerivAt_const_zero (fun t => by simp [M4, q₀, EuclideanSpace.single])
      · exact outA_hasDerivAt_const_zero (fun t => by simp [M4, q₀, EuclideanSpace.single])
      · have hsh : HasDerivAt swarmShiftAngle (deriv swarmShiftAngle ((p.2 : Euc 2) 0 / 8))
            (((p.2 : Euc 2) 0 + 0) / 8) := by
          rw [add_zero]; exact (contDiff_swarmShiftAngle.differentiable (by simp) _).hasDerivAt
        have hlin : HasDerivAt (fun t : ℝ => ((p.2 : Euc 2) 0 + t) / 8) (1 / 8) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_add (p.2.1 0)).div_const 8
        have hcomp := hsh.comp (0 : ℝ) hlin
        convert hcomp using 1
        · funext t; simp [M4, q₀, EuclideanSpace.single]
        · dsimp only [a43]; ring
    have hcol3 : fderiv ℝ M4 q₀ (EuclideanSpace.single (3 : Fin 4) 1) = WithLp.toLp 2 ![a14, 0, a34, 0] := by
      refine outA_fderiv_single_eq hM4_diff (3 : Fin 4) _ (outA_hasDerivAt_euc4 ?_ ?_ ?_ ?_)
      · have hlin : HasDerivAt (fun t : ℝ => ((p.2 : Euc 2) 1 + t) / 8) (1 / 8) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_add (p.2.1 1)).div_const 8
        have h1 : HasDerivAt (fun b => spOutA_R1 ε r b) (deriv (fun b => spOutA_R1 ε r b) β)
            (((p.2 : Euc 2) 1 + 0) / 8) := by
          simpa [β] using hR1_b_d
        have hcomp := h1.comp (0 : ℝ) hlin
        convert hcomp using 1
        · funext t; simp [M4, q₀, r, EuclideanSpace.single]
        · dsimp only [a14]; ring
      · exact outA_hasDerivAt_const_zero (fun t => by simp [M4, q₀, EuclideanSpace.single])
      · have hlin : HasDerivAt (fun t : ℝ => ((p.2 : Euc 2) 1 + t) / 8) (1 / 8) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_add (p.2.1 1)).div_const 8
        have h2 : HasDerivAt (fun b => spOutA_R2 ε r b) (deriv (fun b => spOutA_R2 ε r b) β)
            (((p.2 : Euc 2) 1 + 0) / 8) := by
          simpa [β] using hR2_b_d
        have hcomp := h2.comp (0 : ℝ) hlin
        convert hcomp using 1
        · funext t; simp [M4, q₀, r, EuclideanSpace.single]
        · dsimp only [a34]; ring
      · exact outA_hasDerivAt_const_zero (fun t => by simp [M4, q₀, EuclideanSpace.single])
    have ha22_pos : 0 < a22 := by
      dsimp only [a22]
      have hc0 := Real.smoothTransition.nonneg (4 * (r ^ 2 - 1 / 4))
      have hc1 := Real.smoothTransition.le_one (4 * (r ^ 2 - 1 / 4))
      have hcos := Real.cos_le_one φ
      change 0 < 1 - Real.smoothTransition (4 * (r ^ 2 - 1 / 4)) * (7 / 8 * Real.cos φ)
      nlinarith
    have ha43_pos : 0 < a43 := by
      dsimp only [a43]
      have hd : deriv swarmShiftAngle ((p.2 : Euc 2) 0 / 8) = 1 - (7 / 8 : ℝ) * Real.cos ((p.2 : Euc 2) 0 / 8) :=
        (hasDerivAt_swarmShiftAngle ((p.2 : Euc 2) 0 / 8)).deriv
      rw [hd]; linarith [Real.cos_le_one ((p.2 : Euc 2) 0 / 8)]
    have hdet_pos : 0 < a11 * a34 - a14 * a31 := by
      dsimp only [a11, a34, a14, a31]
      have h := spOutA_det_pos hε0 hε1 hp hr1 hw1
      linarith
    have hinj : Function.Injective (fderiv ℝ M4 q₀) := by
      rw [injective_iff_map_eq_zero]; intro v hv
      have hv_dec : v = v 0 • EuclideanSpace.single (0 : Fin 4) 1 + v 1 • EuclideanSpace.single (1 : Fin 4) 1 +
          v 2 • EuclideanSpace.single (2 : Fin 4) 1 + v 3 • EuclideanSpace.single (3 : Fin 4) 1 := by
        ext i; fin_cases i <;> simp [EuclideanSpace.single]
      rw [hv_dec, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
        hcol0, hcol1, hcol2, hcol3] at hv
      have he0 : a11 * v 0 + a14 * v 3 = 0 := by simpa [mul_comm] using congrArg (fun x : Euc4 => x 0) hv
      have he1 : a21 * v 0 + a22 * v 1 = 0 := by simpa [mul_comm] using congrArg (fun x : Euc4 => x 1) hv
      have he2 : a31 * v 0 + a34 * v 3 = 0 := by simpa [mul_comm] using congrArg (fun x : Euc4 => x 2) hv
      have he3 : a43 * v 2 = 0 := by simpa [mul_comm] using congrArg (fun x : Euc4 => x 3) hv
      have hv0 : v 0 = 0 := by
        have h := show (a11 * a34 - a14 * a31) * v 0 = 0 by linear_combination a34 * he0 - a14 * he2
        exact (mul_eq_zero.mp h).resolve_left hdet_pos.ne'
      have hv3 : v 3 = 0 := by
        have h := show (a11 * a34 - a14 * a31) * v 3 = 0 by linear_combination a11 * he2 - a31 * he0
        exact (mul_eq_zero.mp h).resolve_left hdet_pos.ne'
      have hv1 : v 1 = 0 := by rw [hv0, mul_zero, zero_add] at he1; exact (mul_eq_zero.mp he1).resolve_left ha22_pos.ne'
      have hv2 : v 2 = 0 := (mul_eq_zero.mp he3).resolve_left ha43_pos.ne'
      ext i; fin_cases i <;> assumption
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hchain : (fderiv ℝ (spOutA_ext ε) z₀).comp (fderiv ℝ P_in q₀) =
      (fderiv ℝ P_out (M4 q₀)).comp (fderiv ℝ M4 q₀) := by
    have hL : HasFDerivAt (spOutA_ext ε ∘ P_in) ((fderiv ℝ (spOutA_ext ε) z₀).comp (fderiv ℝ P_in q₀)) q₀ := by
      have hf : HasFDerivAt (spOutA_ext ε) (fderiv ℝ (spOutA_ext ε) z₀) (P_in q₀) := by
        rw [hPin_q0]; exact ((contDiff_spOutA_ext ε).differentiable (by simp) z₀).hasFDerivAt
      exact hf.comp q₀ (hPin_cd.differentiable (by simp) q₀).hasFDerivAt
    have hR : HasFDerivAt (P_out ∘ M4) ((fderiv ℝ P_out (M4 q₀)).comp (fderiv ℝ M4 q₀)) q₀ :=
      (hPout_cd.differentiable (by simp) (M4 q₀)).hasFDerivAt.comp q₀ (hM4_cd.differentiable (by simp) q₀).hasFDerivAt
    exact (hL.congr_of_eventuallyEq hComp_ev.symm).unique hR
  have hsurj : Function.Surjective (fderiv ℝ (spOutA_ext ε) z₀) := by
    intro y
    obtain ⟨x, hx⟩ := (hPout_bij.comp hM4_bij).2 y
    refine ⟨fderiv ℝ P_in q₀ x, ?_⟩
    have h := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hchain
    exact h.trans hx
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩

end SpliceRegularity

#print axioms spOutA_ext_near_stage_or_meridianA
#print axioms spOutA_det_pos
#print axioms spOutA_ext_bijective_fderiv

end Poincare4DModern.Core
