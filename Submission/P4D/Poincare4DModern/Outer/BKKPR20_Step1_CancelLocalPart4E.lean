import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_CancelLocalPart4C

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR20 Step 1 — Backward Exit Transit Avoiding Spine (`Part 4E`)

Proves `cancelLocalSetup_cbwd_transit_5d`: every point of `C_bwd` transits backward under `D.Φ_str`
to `{F < a}` inside `W₀` while avoiding the spine `S_core`.
-/

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace Classical

private abbrev Euc4 := Poincare4DModern.DiffTop.Euc 4
private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

section Part4EBackwardTransit

set_option maxHeartbeats 600000 in
/-- Every point of `C_bwd` transits backward under `D.Φ_str` to `{F < a}` avoiding `S_core`. -/
lemma cancelLocalSetup_cbwd_transit_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    (I : CancelLocalInput5D M) (S : CancelLocalSetup5D I) :
    ∀ z ∈ S.ψ_ch.symm '' cancelBbwd I.k S.R_out S.δ_box, ∃ T > 0,
      (∀ t ∈ Set.Icc (-T) (0 : ℝ), S.D.Φ_str t z ∈ I.W₀ ∧ S.D.Φ_str t z ∉ cancelScore I.k S.ψ_ch S.δ_box) ∧
      I.F (S.D.Φ_str (-T) z) < I.a := by
  rcases I with ⟨F, hF, X, X_cut₀, W₀, K_cut₀, hW₀_open, hKcut₀_cpt, hXcut₀_eq, hXcut₀_van, Φ₀, hΦ₀0, hΦ₀_add, hΦ₀_sm, hΦ₀_curve, k, p, q, a, b, r_p, r_q, s_p, s_q, T₀, hrp, hrq, hsp, hsp_lt, hsq, hsq_lt, hT₀, hFa_p, hFpq_lt, hFq_b, hX_nn, hX_pos, φ_p, φ_q, hφp_ma, hφq_ma, hcb_p, hcb_q, hp_zero, hq_zero, hφp_W₀, hφq_W₀, hφpq_disj, hφp_F, hφq_F, hφp_X, hφq_X, hγ₀_W₀, hγ₀_end, hγ₀_pos, htrans, hSu_p_transit, hSu_q_transit, hSs_q_transit, hSs_p_transit⟩
  dsimp only at S ⊢
  rcases S with ⟨s_p', s_q', T₀', hsp'_pos, hsq'_pos, hsp'_lt, hsq'_lt, hT₀'_pos, D, B, ψ_ch, R_ch, δ_x, hRch_pos, hδx_pos, hδx_lt, hψ_ma, hψ_tgt, hψ_W₀, hp_ch, hq_ch, hψ_P, hψ_Q, hψ_X, hXstr_nn, hU_uq_transit, hU_sp_transit, η, hη_pos, hba_4η, hFp_gt, hFq_lt, δ_hi, hδhi_pos, hδhi_le, hmobSP_hi, hmobSQ_hi, hγ₀'_str, hspine_le_Fq, hspine_ge_Fp, R_out, hRout_pos, hRout_lt_Rch, hRout_rp, hRout_rq, hRout_props, c_mob, δ_box, hcmob_pos, hcmob_sp, hcmob_sq, hcmob_R, hδbox_pos, hδbox_le_hi, hδbox_le_x, hmobSP_box, hmobSQ_box, hflow_ψ_mid, hBfwd_sub, hBbwd_sub, hBfwd_cpt, hBbwd_cpt, hCfwd_cpt, hCbwd_cpt⟩
  change FourBandStraightenData F X X_cut₀ W₀ Φ₀ k q r_p r_q s_p' s_q' T₀' φ_p φ_q at D
  let T_big : ℝ := D.T_base + D.t_in
  have hTbig_pos : 0 < T_big := add_pos D.hTbase_pos D.htin_pos
  change ∀ x ∈ Set.Icc (-(1 + δ_hi)) (-1 : ℝ), |mobiusSP s_p' T_big x| < s_p' / 2 at hmobSP_hi
  change ∀ x ∈ Set.Icc (1 : ℝ) (1 + δ_hi), |mobiusSQ (s_q' / 5) T_big x| < s_q' / 10 at hmobSQ_hi
  change Real.exp T_big * R_out ≤ r_p / 8 at hRout_rp
  change Real.exp T_big * R_out ≤ r_q / 8 at hRout_rq
  change ∀ w : Euc4, ‖w‖ ≤ R_out →
      (∀ x ∈ Set.Icc (-(1 + δ_hi)) (1 + δ_hi), a + 2 * η < F (ψ_ch.symm (insertCoord k (w, x))) ∧ F (ψ_ch.symm (insertCoord k (w, x))) < b - 2 * η) ∧
      (∀ x ∈ Set.Icc (-Real.tanh (T_big / 2)) (1 + δ_hi), F p + s_p' ^ 2 / 2 < F (ψ_ch.symm (insertCoord k (w, x)))) ∧
      (∀ x ∈ Set.Icc (-(1 + δ_hi)) (Real.tanh (T_big / 2)), F (ψ_ch.symm (insertCoord k (w, x))) < F q - (s_q' / 5) ^ 2 / 2) at hRout_props
  change c_mob ≤ Real.exp T_big * R_out / 2 at hcmob_R
  change |mobiusSP s_p' T_big (-(1 + 3 * δ_box / 4))| < c_mob at hmobSP_box
  change |mobiusSQ (s_q' / 5) T_big (1 + 3 * δ_box / 4)| < c_mob at hmobSQ_box
  let rk : ℝ → ℝ → ℝ := mobiusRK
  let L_mod : ℝ := 1 + 3 * δ_box / 4
  let L_box : ℝ := 1 + 2 * δ_box / 3
  let S_core : Set M := cancelScore k ψ_ch δ_box
  let B_fwd : Set Euc5 := cancelBfwd k R_out δ_box
  let B_bwd : Set Euc5 := cancelBbwd k R_out δ_box
  let C_fwd : Set M := ψ_ch.symm '' B_fwd
  let C_bwd : Set M := ψ_ch.symm '' B_bwd
  have hdrop0 : ∀ x : ℝ, dropCoord k (EuclideanSpace.single k x) = 0 := fun x => by
    ext j; rw [dropCoord_apply_coord, euc5_single_apply, if_neg (k.succAbove_ne j)]; rfl
  have hexp0 : ∀ s : ℝ, expScale4 k s 0 = 0 := fun s => by simp [expScale4]
  have hsingle_tgt : ∀ x : ℝ, |x| < 1 + δ_x → EuclideanSpace.single k x ∈ ψ_ch.target := fun x hx => by
    rw [hψ_tgt]; simp only [Set.mem_setOf_eq, hdrop0, norm_zero]; exact ⟨hRch_pos, by simpa [euc5_single_apply] using hx⟩
  have hCbwd_F_lt : ∀ y ∈ B_bwd, ∀ x ∈ Set.Icc (1 : ℝ) L_box,
      F (ψ_ch.symm y) < F (ψ_ch.symm (EuclideanSpace.single k x)) := by
    intro y hy x hx
    have hFx_ge : F q - (mobiusSQ (s_q' / 5) T_big L_box) ^ 2 ≤ F (ψ_ch.symm (EuclideanSpace.single k x)) := by
      have htgt := hsingle_tgt x (by rw [abs_lt]; exact ⟨by linarith only [hx.1, hδx_pos], by dsimp [L_box] at hx; linarith only [hx.2, hδbox_pos, hδbox_le_x]⟩)
      have hgt_xq : Real.tanh (T_big / 2) < x := (tanh_ratio_identities T_big).2.1.2.trans_le hx.1
      rw [hψ_Q _ htgt (by simpa [euc5_single_apply] using hgt_xq), hdrop0, hexp0, euc5_single_apply, if_pos rfl]
      have hmb := hmobSQ_hi x ⟨hx.1, by dsimp [L_box] at hx; linarith only [hx.2, hδbox_pos, hδbox_le_hi]⟩
      have hcb : insertCoord k (0, mobiusSQ (s_q' / 5) T_big x) ∈ Metric.closedBall (0 : Euc5) r_q := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_insertCoord_le k 0 _).trans (by rw [norm_zero, zero_add]; linarith only [hmb, hsq'_lt, hrq])
      rw [D.hφq'_F _ hcb]; rw [morseQuad_eq_sum_ite]
      rw [Finset.sum_eq_single k (fun i _ hik => by rw [insertCoord_apply_ne k hik]; split_ifs <;> simp) (by simp)]
      simp only [Nat.lt_succ_self, ↓reduceIte, insertCoord_apply_same]
      have hmono : mobiusSQ (s_q' / 5) T_big L_box ≤ mobiusSQ (s_q' / 5) T_big x := by
        dsimp [mobiusSQ]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_div_iff₀ (by dsimp [L_box]; linarith only [hδbox_pos]) (by linarith only [hx.1])]; nlinarith only [hx.2]
      have hnp : mobiusSQ (s_q' / 5) T_big x ≤ 0 := by
        dsimp [mobiusSQ]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg (by linarith only [hx.1]) (by linarith only [hx.1]))
      nlinarith only [hmono, hnp]
    have hFy_lt : F (ψ_ch.symm y) < F q - (mobiusSQ (s_q' / 5) T_big L_box) ^ 2 := by
      have hdn : ‖dropCoord k y‖ ≤ R_out := by
        have h1 : dropCoord k y = projU4 k (dropCoord k y) := by have h := projU4_add_projV4 k (dropCoord k y); rw [hy.1, add_zero] at h; exact h.symm
        rw [h1]; exact hy.2.elim (fun h => h.2) (fun h => h.1.le)
      by_cases hyQ : Real.tanh (T_big / 2) < y k
      · rw [hψ_Q y (hBbwd_sub hy) hyQ]
        have hev : expScale4 k (-T_big / 2) (dropCoord k y) = Real.exp T_big • dropCoord k y := by
          dsimp [expScale4]; rw [hy.1, smul_zero, add_zero]
          have h1 : projU4 k (dropCoord k y) = dropCoord k y := by have h := projU4_add_projV4 k (dropCoord k y); rwa [hy.1, add_zero] at h
          rw [h1]; congr 1; ring
        have hmb_lt : |mobiusSQ (s_q' / 5) T_big (y k)| < s_q' / 5 := by
          by_cases hge1 : 1 ≤ y k
          · exact (hmobSQ_hi (y k) ⟨hge1, by
              rcases hy.2 with ⟨heq, _⟩ | ⟨_, hle⟩
              · rw [heq]; dsimp [L_mod]; linarith only [hδbox_pos, hδbox_le_hi]
              · dsimp [L_mod] at hle; linarith only [(abs_le.mp hle).2, hδbox_pos, hδbox_le_hi]⟩).trans (by linarith only [hsq'_pos])
          · push Not at hge1
            have hpos : 0 < mobiusSQ (s_q' / 5) T_big (y k) := by
              dsimp [mobiusSQ]; exact mul_pos (by positivity) (div_pos (by linarith only [hge1]) (by linarith only [hyQ, (tanh_ratio_identities T_big).2.1.1]))
            rw [abs_of_pos hpos]; dsimp [mobiusSQ]
            have hrat : (1 - y k) / (1 + y k) < Real.exp (-T_big) := by
              rw [← (tanh_ratio_identities T_big).2.2.2.2]
              have hI := (tanh_ratio_identities T_big).2.1
              rw [div_lt_div_iff₀ (by linarith only [hyQ, hI.1]) (by linarith only [hI.1])]; nlinarith only [hyQ]
            have hm := mul_lt_mul_of_pos_left hrat (show 0 < (s_q' / 5) * Real.exp T_big by positivity)
            rw [mul_assoc (s_q' / 5) (Real.exp T_big) (Real.exp (-T_big)), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hm
            exact hm
        have hcb : insertCoord k (expScale4 k (-T_big / 2) (dropCoord k y), mobiusSQ (s_q' / 5) T_big (y k)) ∈ Metric.closedBall (0 : Euc5) r_q := by
          rw [hev, Metric.mem_closedBall, dist_zero_right]
          refine (norm_insertCoord_le k _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          have h1 : Real.exp T_big * ‖dropCoord k y‖ ≤ r_q / 8 :=
            (mul_le_mul_of_nonneg_left hdn (Real.exp_pos _).le).trans hRout_rq
          linarith only [h1, hmb_lt, hsq'_lt, hrq]
        rw [D.hφq'_F _ hcb, hev]
        have hmq : morseQuad (k.1 + 1) 5 (insertCoord k (Real.exp T_big • dropCoord k y, mobiusSQ (s_q' / 5) T_big (y k))) =
            -(Real.exp T_big ^ 2 * ‖dropCoord k y‖ ^ 2 + (mobiusSQ (s_q' / 5) T_big (y k)) ^ 2) := by
          have h1 : morseQuad (k.1 + 1) 5 (insertCoord k (Real.exp T_big • dropCoord k y, mobiusSQ (s_q' / 5) T_big (y k))) =
              -‖insertCoord k (Real.exp T_big • dropCoord k y, mobiusSQ (s_q' / 5) T_big (y k))‖ ^ 2 := by
            rw [morseQuad_eq_sum_ite]; rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Real.norm_eq_abs, sq_abs]
            by_cases hi : i.1 < k.1 + 1
            · simp [hi]
            · simp only [hi, ↓reduceIte]
              have hik : i ≠ k := fun h => hi (by subst h; exact Nat.lt_succ_self _)
              obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
              have hgej : k.1 ≤ j.1 := by
                by_contra hlt; push Not at hlt
                have : (k.succAbove j).1 = j.1 := by rw [Fin.succAbove_of_castSucc_lt k j (by exact hlt)]; rfl
                omega
              have hvj := congrArg (fun v : Euc4 => v j) hy.1
              have hproj : projV4 k (dropCoord k y) j = dropCoord k y j := by rw [projV4_apply, if_neg (not_lt.mpr hgej)]
              rw [hproj] at hvj; rw [insertCoord_apply_succAbove]; simp [hvj]
          rw [h1, norm_sq_insertCoord, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
        rw [hmq]
        rcases hy.2 with ⟨heq, _⟩ | ⟨heqR, _⟩
        · have hlt_m : mobiusSQ (s_q' / 5) T_big L_mod < mobiusSQ (s_q' / 5) T_big L_box := by
            dsimp [mobiusSQ]; refine mul_lt_mul_of_pos_left ?_ (by positivity)
            rw [div_lt_div_iff₀ (by dsimp [L_mod]; linarith only [hδbox_pos]) (by dsimp [L_box]; linarith only [hδbox_pos])]
            dsimp [L_mod, L_box]; nlinarith only [hδbox_pos]
          have hnp : mobiusSQ (s_q' / 5) T_big L_box < 0 := by
            dsimp [mobiusSQ]; exact mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos (by dsimp [L_box]; linarith only [hδbox_pos]) (by dsimp [L_box]; linarith only [hδbox_pos]))
          rw [heq]; nlinarith only [hlt_m, hnp, sq_nonneg (Real.exp T_big * ‖dropCoord k y‖)]
        · have hdn_eq : ‖dropCoord k y‖ = R_out := by
            have h1 : dropCoord k y = projU4 k (dropCoord k y) := by have h := projU4_add_projV4 k (dropCoord k y); rw [hy.1, add_zero] at h; exact h.symm
            rw [h1, heqR]
          have hlt_m : |mobiusSQ (s_q' / 5) T_big L_box| < Real.exp T_big * R_out / 2 := by
            have hle_m : mobiusSQ (s_q' / 5) T_big L_mod ≤ mobiusSQ (s_q' / 5) T_big L_box := by
              dsimp [mobiusSQ]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [div_le_div_iff₀ (by dsimp [L_mod]; linarith only [hδbox_pos]) (by dsimp [L_box]; linarith only [hδbox_pos])]
              dsimp [L_mod, L_box]; nlinarith only [hδbox_pos]
            have hnp : mobiusSQ (s_q' / 5) T_big L_box ≤ 0 := by
              dsimp [mobiusSQ]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg (by dsimp [L_box]; linarith only [hδbox_pos]) (by dsimp [L_box]; linarith only [hδbox_pos]))
            rw [abs_of_nonpos hnp]; rw [abs_of_nonpos (hle_m.trans hnp)] at hmobSQ_box
            have hc2 : c_mob ≤ Real.exp T_big * R_out / 2 := hcmob_R
            linarith only [hle_m, hmobSQ_box, hc2]
          rw [hdn_eq, ← sq_abs (mobiusSQ (s_q' / 5) T_big L_box)]
          nlinarith only [hlt_m, abs_nonneg (mobiusSQ (s_q' / 5) T_big L_box), Real.exp_pos T_big, hRout_pos, sq_nonneg (mobiusSQ (s_q' / 5) T_big (y k))]
      · push Not at hyQ
        have hI : y k ∈ Set.Icc (-(1 + δ_hi)) (Real.tanh (T_big / 2)) := ⟨by
          rcases hy.2 with ⟨heq, _⟩ | ⟨_, hle⟩
          · rw [heq]; dsimp [L_mod]; linarith only [hδbox_pos, hδhi_pos]
          · dsimp [L_mod] at hle; linarith only [(abs_le.mp hle).1, hδbox_pos, hδbox_le_hi], hyQ⟩
        have hFlt := (hRout_props (dropCoord k y) hdn).2.2 (y k) hI
        rw [insertCoord_dropCoord] at hFlt
        have hlt_m : |mobiusSQ (s_q' / 5) T_big L_box| < s_q' / 10 := by
          have hle_m : mobiusSQ (s_q' / 5) T_big L_mod ≤ mobiusSQ (s_q' / 5) T_big L_box := by
            dsimp [mobiusSQ]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_div_iff₀ (by dsimp [L_mod]; linarith only [hδbox_pos]) (by dsimp [L_box]; linarith only [hδbox_pos])]
            dsimp [L_mod, L_box]; nlinarith only [hδbox_pos]
          have hnp : mobiusSQ (s_q' / 5) T_big L_box ≤ 0 := by
            dsimp [mobiusSQ]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg (by dsimp [L_box]; linarith only [hδbox_pos]) (by dsimp [L_box]; linarith only [hδbox_pos]))
          rw [abs_of_nonpos hnp]; rw [abs_of_nonpos (hle_m.trans hnp)] at hmobSQ_box
          have hc1 : c_mob ≤ s_q' / 10 := hcmob_sq
          linarith only [hle_m, hmobSQ_box, hc1]
        rw [← sq_abs (mobiusSQ (s_q' / 5) T_big L_box)]
        nlinarith only [hFlt, hlt_m, abs_nonneg (mobiusSQ (s_q' / 5) T_big L_box), hsq'_pos]
    linarith only [hFx_ge, hFy_lt]
  -- Now prove EVERY `z ∈ C_fwd` transits forward under `D.Φ_str` to `{b < F}` avoiding `S_core`!
  have hCbwd_tr : ∀ z ∈ C_bwd, ∃ T > 0,
      (∀ t ∈ Set.Icc (-T) (0 : ℝ), D.Φ_str t z ∈ W₀ ∧ D.Φ_str t z ∉ S_core) ∧ F (D.Φ_str (-T) z) < a := by
    rintro _ ⟨y, hy, rfl⟩
    have hdn : ‖dropCoord k y‖ ≤ R_out := by
      have h1 : dropCoord k y = projU4 k (dropCoord k y) := by have h := projU4_add_projV4 k (dropCoord k y); rw [hy.1, add_zero] at h; exact h.symm
      rw [h1]; exact hy.2.elim (fun h => h.2) (fun h => h.1.le)
    obtain ⟨T, hT_pos, hT_W₀, hT_Fa⟩ : ∃ T > 0,
        (∀ t ∈ Set.Icc (-T) (0 : ℝ), D.Φ_str t (ψ_ch.symm y) ∈ W₀) ∧ F (D.Φ_str (-T) (ψ_ch.symm y)) < a := by
      by_cases hyQ : Real.tanh (T_big / 2) < y k
      · rw [hψ_Q y (hBbwd_sub hy) hyQ]
        have hev : expScale4 k (-T_big / 2) (dropCoord k y) = Real.exp T_big • dropCoord k y := by
          dsimp [expScale4]; rw [hy.1, smul_zero, add_zero]
          have h1 : projU4 k (dropCoord k y) = dropCoord k y := by have h := projU4_add_projV4 k (dropCoord k y); rwa [hy.1, add_zero] at h
          rw [h1]; congr 1; ring
        have hmb_lt : |mobiusSQ (s_q' / 5) T_big (y k)| < s_q' / 5 := by
          by_cases hge1 : 1 ≤ y k
          · exact (hmobSQ_hi (y k) ⟨hge1, hy.2.elim (fun h => by rw [h.1]; dsimp [L_mod]; linarith only [hδbox_pos, hδbox_le_hi]) (fun h => by have h2 := (abs_le.mp h.2).2; dsimp [L_mod] at h2; linarith only [h2, hδbox_pos, hδbox_le_hi])⟩).trans (by linarith only [hsq'_pos])
          · push Not at hge1
            have hpos : 0 < mobiusSQ (s_q' / 5) T_big (y k) := by
              dsimp [mobiusSQ]; exact mul_pos (by positivity) (div_pos (by linarith only [hge1]) (by linarith only [hyQ, (tanh_ratio_identities T_big).2.1.1]))
            rw [abs_of_pos hpos]; dsimp [mobiusSQ]
            have hrat : (1 - y k) / (1 + y k) < Real.exp (-T_big) := by
              rw [← (tanh_ratio_identities T_big).2.2.2.2]
              have hI := (tanh_ratio_identities T_big).2.1
              rw [div_lt_div_iff₀ (by linarith only [hyQ, hI.1]) (by linarith only [hI.1])]; nlinarith only [hyQ]
            have hm := mul_lt_mul_of_pos_left hrat (show 0 < (s_q' / 5) * Real.exp T_big by positivity)
            rw [mul_assoc (s_q' / 5) (Real.exp T_big) (Real.exp (-T_big)), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hm
            exact hm
        let z_q : Euc5 := insertCoord k (Real.exp T_big • dropCoord k y, mobiusSQ (s_q' / 5) T_big (y k))
        rw [hev]
        have hzq_cb : z_q ∈ Metric.closedBall (0 : Euc5) (3 * r_q / 4) := by
          rw [Metric.mem_closedBall, dist_zero_right]; dsimp [z_q]
          refine (norm_insertCoord_le k _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          have h1 : Real.exp T_big * ‖dropCoord k y‖ ≤ r_q / 8 := (mul_le_mul_of_nonneg_left hdn (Real.exp_pos _).le).trans hRout_rq
          linarith only [h1, hmb_lt, hsq'_lt, hrq]
        have hzq_v : projV4 k (dropCoord k z_q) = 0 := by dsimp [z_q]; rw [dropCoord_insertCoord, map_smul, hy.1, smul_zero]
        have hzq_ne_notγ : z_q ≠ 0 ∧ ¬ (dropCoord k z_q = 0 ∧ 0 < z_q k) := by
          rcases hy.2 with ⟨heq, _⟩ | ⟨heqR, _⟩
          · have hneg : z_q k < 0 := by
              dsimp [z_q]; rw [insertCoord_apply_same, heq]; dsimp [mobiusSQ]
              exact mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos (by linarith only [hδbox_pos]) (by linarith only [hδbox_pos]))
            exact ⟨fun h0 => hneg.ne (by rw [h0]; rfl), fun ⟨_, hp⟩ => by linarith only [hneg, hp]⟩
          · have hne_d : dropCoord k z_q ≠ 0 := by
              dsimp [z_q]; rw [dropCoord_insertCoord]; intro h0
              have h1 : dropCoord k y = 0 := (smul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne'
              rw [h1, map_zero, norm_zero] at heqR; linarith only [heqR, hRout_pos]
            exact ⟨fun h0 => hne_d (by rw [h0, map_zero]), fun ⟨hd, _⟩ => hne_d hd⟩
        exact transit_backward_Ws_q_5d hF hW₀_open hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve hrp hrq hsp'_pos hsp'_lt hsq'_pos hsq'_lt
          hFpq_lt hX_nn hφp_ma hφq_ma hcb_p hcb_q hφp_W₀ hφq_W₀ hφpq_disj hφp_F hφq_F hφp_X hφq_X D B
          hSs_q_transit hU_sp_transit hzq_cb hzq_v hzq_ne_notγ.1 hzq_ne_notγ.2 (by dsimp [z_q]; rw [insertCoord_apply_same]; exact (le_abs_self _).trans hmb_lt.le)
      · push Not at hyQ
        have heqR : ‖projU4 k (dropCoord k y)‖ = R_out := by
          rcases hy.2 with ⟨heq, _⟩ | ⟨hR, _⟩
          · exfalso; rw [heq] at hyQ; have := (tanh_ratio_identities T_big).2.1.2; dsimp [L_mod] at hyQ; linarith only [hyQ, this, hδbox_pos]
          · exact hR
        by_cases hyP : y k < -Real.tanh (T_big / 2)
        · -- Piece P with `v = 0, ‖u‖ = R_out`: flow backward in `φ_p` to `U_sp` → `{F < a}`!
          rw [hψ_P y (hBbwd_sub hy) hyP]
          have hev : expScale4 k (T_big / 2) (dropCoord k y) = Real.exp (-T_big) • dropCoord k y := by
            dsimp [expScale4]; rw [hy.1, smul_zero, add_zero]
            have h1 : projU4 k (dropCoord k y) = dropCoord k y := by have h := projU4_add_projV4 k (dropCoord k y); rwa [hy.1, add_zero] at h
            rw [h1]; congr 1; ring
          rw [hev]
          let u_p : Euc4 := Real.exp (-T_big) • dropCoord k y
          let z_k : ℝ := mobiusSP s_p' T_big (y k)
          have hup_U : projU4 k u_p = u_p := by
            dsimp [u_p]; rw [map_smul]; congr 1; rw [← projU4_add_projV4 k (dropCoord k y), hy.1, add_zero, projU4_projU4]
          have hup_V : projV4 k u_p = 0 := by dsimp [u_p]; rw [map_smul, hy.1, smul_zero]
          have hup_norm : ‖u_p‖ = Real.exp (-T_big) * R_out := by
            dsimp [u_p]; rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
            have h1 : dropCoord k y = projU4 k (dropCoord k y) := by have h := projU4_add_projV4 k (dropCoord k y); rw [hy.1, add_zero] at h; exact h.symm
            rw [h1, heqR]
          have hup_pos : 0 < ‖u_p‖ := by rw [hup_norm]; positivity
          have hup_lt : ‖u_p‖ < 3 * r_p / 4 := by
            rw [hup_norm]
            have h1 : Real.exp (-T_big) ≤ Real.exp T_big := Real.exp_le_exp.mpr (by linarith only [hTbig_pos])
            have h2 := (mul_le_mul_of_nonneg_right h1 hRout_pos.le).trans hRout_rp
            linarith only [h2, hrp]
          have hzk_lt : |z_k| < s_p' := by
            dsimp [z_k]; by_cases hle1 : y k ≤ -1
            · exact (hmobSP_hi (y k) ⟨hy.2.elim (fun h => by rw [h.1]; dsimp [L_mod]; linarith only [hδbox_pos, hδbox_le_hi]) (fun h => by have h1 := (abs_le.mp h.2).1; dsimp [L_mod] at h1; linarith only [h1, hδbox_pos, hδbox_le_hi]), hle1⟩).trans (by linarith only [hsp'_pos])
            · push Not at hle1
              have hpos : 0 < mobiusSP s_p' T_big (y k) := by
                dsimp [mobiusSP]; exact mul_pos (by positivity) (div_pos (by linarith only [hle1]) (by linarith only [hyP, (tanh_ratio_identities T_big).1.2]))
              rw [abs_of_pos hpos]; dsimp [mobiusSP]
              have hrat : (1 + y k) / (1 - y k) < Real.exp (-T_big) := by
                rw [← (tanh_ratio_identities T_big).2.2.1]
                have hI := (tanh_ratio_identities T_big).1
                rw [div_lt_div_iff₀ (by linarith only [hyP, hI.2]) (by linarith only [hI.2])]; nlinarith only [hyP]
              have hm := mul_lt_mul_of_pos_left hrat (show 0 < s_p' * Real.exp T_big by positivity)
              rw [mul_assoc s_p' (Real.exp T_big) (Real.exp (-T_big)), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hm
              exact hm
          let t_u : ℝ := (1 / 2 : ℝ) * Real.log ((3 * r_p / 4) / ‖u_p‖)
          have htu_pos : 0 < t_u := mul_pos (by norm_num) (Real.log_pos ((one_lt_div hup_pos).mpr hup_lt))
          have hexp_tu : Real.exp (2 * t_u) = (3 * r_p / 4) / ‖u_p‖ := by
            rw [show 2 * t_u = Real.log ((3 * r_p / 4) / ‖u_p‖) by dsimp [t_u]; ring, Real.exp_log (div_pos (by positivity) hup_pos)]
          let g_p : ℝ → Euc5 := fun t => insertCoord k (Real.exp (-2 * t) • u_p, Real.exp (2 * t) * z_k)
          have hgp_eq : ∀ t, g_p t = WithLp.toLp 2 fun i : Fin 5 =>
              if i.1 < k.1 then Real.exp (-2 * t) * insertCoord k (u_p, z_k) i else Real.exp (2 * t) * insertCoord k (u_p, z_k) i := fun t => by
            ext i; by_cases hik : i = k
            · subst hik; simp [g_p, insertCoord_apply_same, lt_irrefl]
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
              dsimp [g_p]; rw [insertCoord_apply_succAbove, insertCoord_apply_succAbove]
              by_cases hlt : j.1 < k.1
              · have hj1 : (k.succAbove j).1 < k.1 := by rw [Fin.succAbove_of_castSucc_lt k j (by exact hlt)]; exact hlt
                simp [hj1]
              · have hj1 : ¬ (k.succAbove j).1 < k.1 := by rw [Fin.succAbove_of_le_castSucc k j (by exact not_lt.mp hlt)]; change ¬ (j.1 + 1 < k.1); omega
                have hu0 : u_p j = 0 := by
                  have := congrArg (fun v : Euc4 => v j) hup_V
                  have hp : projV4 k u_p j = u_p j := by rw [projV4_apply, if_neg hlt]
                  rwa [hp] at this
                simp [hj1, hu0]
          have hgp_cb : ∀ t ∈ Set.Icc (-t_u) (0 : ℝ), g_p t ∈ Metric.closedBall (0 : Euc5) (7 * r_p / 8) := fun t ht => by
            rw [Metric.mem_closedBall, dist_zero_right]; dsimp [g_p]
            have hsq' : ‖insertCoord k (Real.exp (-2 * t) • u_p, Real.exp (2 * t) * z_k)‖ ^ 2 =
                (Real.exp (-2 * t) * ‖u_p‖) ^ 2 + (Real.exp (2 * t) * |z_k|) ^ 2 := by
              rw [norm_sq_insertCoord, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, mul_pow, mul_pow, sq_abs]
            have he1 : Real.exp (-2 * t) ≤ (3 * r_p / 4) / ‖u_p‖ := (Real.exp_le_exp.mpr (by linarith only [ht.1])).trans hexp_tu.le
            have h1 : Real.exp (-2 * t) * ‖u_p‖ ≤ 3 * r_p / 4 := (mul_le_mul_of_nonneg_right he1 hup_pos.le).trans (div_mul_cancel₀ _ hup_pos.ne').le
            have h2 : Real.exp (2 * t) * |z_k| ≤ s_p' := (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith only [ht.2])) (abs_nonneg _)).trans (by linarith only [hzk_lt])
            have h1_nn : 0 ≤ Real.exp (-2 * t) * ‖u_p‖ := by positivity
            have h2_nn : 0 ≤ Real.exp (2 * t) * |z_k| := by positivity
            have hsq_le : ‖insertCoord k (Real.exp (-2 * t) • u_p, Real.exp (2 * t) * z_k)‖ ^ 2 ≤ (7 * r_p / 8) ^ 2 := by
              nlinarith only [hsq', h1, h2, h1_nn, h2_nn, hsp'_lt, hsp'_pos, hrp]
            nlinarith only [hsq_le, norm_nonneg (insertCoord k (Real.exp (-2 * t) • u_p, Real.exp (2 * t) * z_k)), hrp]
          have hφp_Xstr : ∀ z ∈ Metric.closedBall (0 : Euc5) r_p, chartVec φ_p D.X_str.toFun z = morseGrad2 k.1 z := fun z hz => by
            have hnotK : φ_p.symm z ∉ D.K_str := fun hk =>
              Set.disjoint_left.mp hφpq_disj ⟨z, hz, rfl⟩
                (Set.image_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [hrq]))) (D.hKstr_ball hk))
            have hEq : chartVec φ_p D.X_str.toFun z = chartVec φ_p X.toFun z := by dsimp only [chartVec]; rw [D.hXstr_out _ hnotK]
            rw [hEq, hφp_X z hz]
          have hΦstr_gp := flow_morseGrad2_chart_5d (a := -t_u) (b := 0) D.hXstrcut_eq D.hΦs0 D.hΦs_add D.hΦs_sm.continuous D.hΦs_curve
            hrp hφp_ma hcb_p hφp_W₀ hφp_Xstr (neg_nonpos.mpr htu_pos.le) le_rfl
            (fun s hs => by rw [← hgp_eq s]; exact Metric.closedBall_subset_closedBall (by linarith only [hrp]) (hgp_cb s hs))
          have hgpu_U : ‖projU4 k (dropCoord k (g_p (-t_u)))‖ = 3 * r_p / 4 := by
            dsimp [g_p]; rw [dropCoord_insertCoord, map_smul, hup_U, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
              show -2 * (-t_u) = 2 * t_u by ring, hexp_tu, div_mul_cancel₀ _ hup_pos.ne']
          have hgpu_V : ‖projV4 k (dropCoord k (g_p (-t_u)))‖ ≤ s_p' := by
            dsimp [g_p]; rw [dropCoord_insertCoord, map_smul, hup_V, smul_zero, norm_zero]; exact hsp'_pos.le
          have hgpu_k : |g_p (-t_u) k| ≤ s_p' := by
            dsimp [g_p]; rw [insertCoord_apply_same, abs_mul, abs_of_pos (Real.exp_pos _)]
            have h1 : Real.exp (2 * (-t_u)) * |z_k| ≤ 1 * s_p' :=
              mul_le_mul (Real.exp_le_one_iff.mpr (by linarith only [htu_pos])) hzk_lt.le (abs_nonneg _) zero_le_one
            linarith only [h1]
          obtain ⟨T_p, hTp_pos, hTp_W₀, hTp_Fa⟩ := hU_sp_transit (g_p (-t_u)) (hgp_cb (-t_u) ⟨le_rfl, by linarith only [htu_pos]⟩) hgpu_U hgpu_V hgpu_k
          have hFp_lt_K : ∀ w ∈ D.K_str, F (φ_p.symm (g_p (-t_u))) < F w := fun w hw => by
            have hK_lo := B.hX₄_F_bounds.2.1 w hw
            rw [hφp_F _ (Metric.closedBall_subset_closedBall (by linarith only [hrp]) (hgp_cb (-t_u) ⟨le_rfl, by linarith only [htu_pos]⟩))]
            have hmq_le : morseQuad k.1 5 (g_p (-t_u)) ≤ r_p ^ 2 := by
              have h1 : morseQuad k.1 5 (g_p (-t_u)) ≤ ‖g_p (-t_u)‖ ^ 2 := by
                rw [morseQuad_eq_sum_ite]; rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_le_sum fun i _ => ?_
                rw [Real.norm_eq_abs, sq_abs]; split_ifs <;> nlinarith only [sq_nonneg (g_p (-t_u) i)]
              have h2 : ‖g_p (-t_u)‖ ≤ 7 * r_p / 8 := by simpa [Metric.mem_closedBall, dist_zero_right] using hgp_cb (-t_u) ⟨le_rfl, by linarith only [htu_pos]⟩
              nlinarith only [h1, h2, norm_nonneg (g_p (-t_u)), hrp]
            have hexp64 : Real.exp (64 / 100 : ℝ) < 2 := by
              have h1 := Real.exp_bound (x := (64 / 100 : ℝ)) (by norm_num) (n := 4) (by norm_num)
              rw [abs_le] at h1; norm_num [Finset.sum_range_succ, Nat.factorial] at h1; linarith only [h1.2]
            have hsq2 : s_q' ^ 2 * Real.exp (64 / 100) < 2 * (r_q / 5) ^ 2 := by nlinarith only [hexp64, hsq'_pos, hsq'_lt]
            nlinarith only [hK_lo, hmq_le, hFpq_lt, hsq2, D.hRcap_rq, D.hRcap_pos, hrq]
          have hΦstr_Tp : ∀ t ∈ Set.Icc (-T_p) (0 : ℝ), D.Φ_str t (φ_p.symm (g_p (-t_u))) = Φ₀ t (φ_p.symm (g_p (-t_u))) :=
            flow_eq_of_avoid_Ioo_5d (fun x hxW hxK => by rw [D.hXstrcut_eq x hxW, D.hXstr_out x hxK, hXcut₀_eq x hxW])
              D.hΦs0 D.hΦs_add hΦ₀_sm.continuous D.hΦs_sm.continuous hΦ₀_curve D.hΦs_curve
              (by linarith only [hTp_pos]) (by linarith only [hTp_pos]) le_rfl (hΦ₀0 _) fun s hs =>
              ⟨hTp_W₀ s ⟨hs.1.le, hs.2.le⟩, fun hk => by
                have hle := flow_mono_F_5d hF hXcut₀_eq hX_nn hΦ₀_curve hs.2.le (fun u hu => hTp_W₀ u ⟨hs.1.le.trans hu.1, hu.2⟩)
                rw [hΦ₀0] at hle; linarith only [hle, hFp_lt_K _ hk]⟩
          have hStep_gp : D.Φ_str (-t_u) (φ_p.symm (insertCoord k (u_p, z_k))) = φ_p.symm (g_p (-t_u)) := by
            have := (hΦstr_gp (-t_u) ⟨le_rfl, by linarith only [htu_pos]⟩).1; rwa [← hgp_eq (-t_u)] at this
          refine ⟨t_u + T_p, add_pos htu_pos hTp_pos, fun t ht => ?_, ?_⟩
          · by_cases c : -t_u ≤ t
            · exact (hΦstr_gp t ⟨c, ht.2⟩).2
            · rw [show t = (t + t_u) + (-t_u) by ring, ← D.hΦs_add, hStep_gp, hΦstr_Tp (t + t_u) ⟨by linarith only [ht.1], by linarith only [c]⟩]
              exact hTp_W₀ (t + t_u) ⟨by linarith only [ht.1], by linarith only [c]⟩
          · rw [show -(t_u + T_p) = (-T_p) + (-t_u) by ring, ← D.hΦs_add, hStep_gp, hΦstr_Tp (-T_p) ⟨le_rfl, by linarith only [hTp_pos]⟩]; exact hTp_Fa
        · -- Middle `[-tanh(T_big/2), tanh(T_big/2)]` with `v = 0, ‖u‖ = R_out`: flow forward inside `ψ_ch` into Piece Q → `transit_backward_Ws_q_5d`!
          push Not at hyP
          have hyIoo : y k ∈ Set.Ioo (-1 : ℝ) 1 := ⟨(tanh_ratio_identities T_big).1.1.trans_le hyP, hyQ.trans_lt (tanh_ratio_identities T_big).2.1.2⟩
          let t_fw : ℝ := max 1 ((1 / 2 : ℝ) * Real.log (((1 - y k) / (1 + y k)) * Real.exp (T_big + 1)))
          have htfw_pos : 0 < t_fw := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
          have hw_bd : ∀ s ∈ Set.Icc (0 : ℝ) t_fw, ‖expScale4 k s (dropCoord k y)‖ ≤ R_out := fun s hs => by
            dsimp [expScale4]; rw [hy.1, smul_zero, add_zero, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, heqR]
            exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith only [hs.1])) hRout_pos.le).trans (by rw [one_mul])
          have hmid := hflow_ψ_mid (dropCoord k y) (y k) 0 t_fw hyIoo le_rfl htfw_pos.le hw_bd
          rw [insertCoord_dropCoord] at hmid
          let y_fw : Euc5 := insertCoord k (expScale4 k t_fw (dropCoord k y), rk (y k) t_fw)
          have hyfw_gt : Real.tanh (T_big / 2) < y_fw k := by
            dsimp [y_fw]; rw [insertCoord_apply_same]
            have hrat_pos : 0 < ((1 - y k) / (1 + y k)) * Real.exp (T_big + 1) :=
              mul_pos (div_pos (by linarith only [hyIoo.2]) (by linarith only [hyIoo.1])) (Real.exp_pos _)
            have he_ge : ((1 - y k) / (1 + y k)) * Real.exp (T_big + 1) ≤ Real.exp (2 * t_fw) :=
              (Real.exp_log hrat_pos).symm.trans_le (Real.exp_le_exp.mpr (by have : (1 / 2 : ℝ) * Real.log _ ≤ t_fw := le_max_right _ _; linarith only [this]))
            have hmul : (1 - y k) * Real.exp (T_big + 1) ≤ (1 + y k) * Real.exp (2 * t_fw) := by
              have h1 := mul_le_mul_of_nonneg_left he_ge (show 0 ≤ 1 + y k by linarith only [hyIoo.1])
              convert h1 using 1; field_simp [(show 1 + y k ≠ 0 by linarith only [hyIoo.1])]
            have hden : 0 < (1 + y k) * Real.exp (2 * t_fw) + (1 - y k) := by nlinarith only [hyIoo.1, hyIoo.2, Real.exp_pos (2 * t_fw)]
            have hth := (tanh_ratio_identities T_big).2.2.2.1
            have hI := (tanh_ratio_identities T_big).2.1
            dsimp [rk, mobiusRK]; rw [lt_div_iff₀ hden]
            have h1 : (1 + Real.tanh (T_big / 2)) / (1 - Real.tanh (T_big / 2)) < Real.exp (T_big + 1) :=
              hth.trans_lt (Real.exp_lt_exp.mpr (by linarith))
            have h2 := (div_lt_iff₀ (show 0 < 1 - Real.tanh (T_big / 2) by linarith only [hI.2])).mp h1
            nlinarith only [h2, hmul, hyIoo.2, hI.2]
          have hyfw_Ioo := (hmid t_fw ⟨htfw_pos.le, le_rfl⟩).2.2
          have hyfw_tgt : y_fw ∈ ψ_ch.target := by
            rw [hψ_tgt]; dsimp [y_fw]; rw [dropCoord_insertCoord, insertCoord_apply_same]
            exact ⟨(hw_bd t_fw ⟨htfw_pos.le, le_rfl⟩).trans_lt (by linarith only [hRout_lt_Rch, hRout_pos]),
              by rw [abs_lt]; exact ⟨by linarith only [hyfw_Ioo.1, hδx_pos], by linarith only [hyfw_Ioo.2, hδx_pos]⟩⟩
          have hyfw_Q : ψ_ch.symm y_fw = D.φ_q'.symm (insertCoord k (Real.exp (T_big - 2 * t_fw) • dropCoord k y, mobiusSQ (s_q' / 5) T_big (y_fw k))) := by
            rw [hψ_Q y_fw hyfw_tgt hyfw_gt]; congr 2; dsimp [y_fw]; rw [dropCoord_insertCoord, expScale4_add]
            dsimp [expScale4]; rw [hy.1, smul_zero, add_zero]
            have h1 : projU4 k (dropCoord k y) = dropCoord k y := by have h := projU4_add_projV4 k (dropCoord k y); rwa [hy.1, add_zero] at h
            rw [h1]; congr 1; congr 1; dsimp [T_big]; ring
          let z_q : Euc5 := insertCoord k (Real.exp (T_big - 2 * t_fw) • dropCoord k y, mobiusSQ (s_q' / 5) T_big (y_fw k))
          have hmb_lt : |mobiusSQ (s_q' / 5) T_big (y_fw k)| < s_q' / 5 := by
            have hyk_lt : y_fw k < 1 := by dsimp [y_fw]; rw [insertCoord_apply_same]; exact hyfw_Ioo.2
            have hpos : 0 < mobiusSQ (s_q' / 5) T_big (y_fw k) := by
              dsimp [mobiusSQ]; exact mul_pos (by positivity) (div_pos (by linarith only [hyk_lt]) (by linarith only [hyfw_gt, (tanh_ratio_identities T_big).2.1.1]))
            rw [abs_of_pos hpos]; dsimp [mobiusSQ]
            have hrat : (1 - y_fw k) / (1 + y_fw k) < Real.exp (-T_big) := by
              rw [← (tanh_ratio_identities T_big).2.2.2.2]
              have hI := (tanh_ratio_identities T_big).2.1
              rw [div_lt_div_iff₀ (by linarith only [hyfw_gt, hI.1]) (by linarith only [hI.1])]; nlinarith only [hyfw_gt]
            have hm := mul_lt_mul_of_pos_left hrat (show 0 < (s_q' / 5) * Real.exp T_big by positivity)
            rw [mul_assoc (s_q' / 5) (Real.exp T_big) (Real.exp (-T_big)), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hm
            exact hm
          have hzq_cb : z_q ∈ Metric.closedBall (0 : Euc5) (3 * r_q / 4) := by
            rw [Metric.mem_closedBall, dist_zero_right]; dsimp [z_q]
            refine (norm_insertCoord_le k _ _).trans ?_
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
            have he1 : Real.exp (T_big - 2 * t_fw) ≤ Real.exp T_big := Real.exp_le_exp.mpr (by linarith only [htfw_pos])
            have h1 : Real.exp (T_big - 2 * t_fw) * ‖dropCoord k y‖ ≤ r_q / 8 :=
              (mul_le_mul he1 hdn (norm_nonneg _) (Real.exp_pos _).le).trans hRout_rq
            linarith only [h1, hmb_lt, hsq'_lt, hrq]
          have hzq_v : projV4 k (dropCoord k z_q) = 0 := by dsimp [z_q]; rw [dropCoord_insertCoord, map_smul, hy.1, smul_zero]
          have hzq_ne_d : dropCoord k z_q ≠ 0 := by
            dsimp [z_q]; rw [dropCoord_insertCoord]; intro h0
            have h1 := (smul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne'
            rw [h1, map_zero, norm_zero] at heqR; linarith only [heqR, hRout_pos]
          obtain ⟨T_b, hTb_pos, hTb_W₀, hTb_Fa⟩ :=
            transit_backward_Ws_q_5d hF hW₀_open hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve hrp hrq hsp'_pos hsp'_lt hsq'_pos hsq'_lt
              hFpq_lt hX_nn hφp_ma hφq_ma hcb_p hcb_q hφp_W₀ hφq_W₀ hφpq_disj hφp_F hφq_F hφp_X hφq_X D B
              hSs_q_transit hU_sp_transit hzq_cb hzq_v (fun h0 => hzq_ne_d (by rw [h0, map_zero])) (fun ⟨hd, _⟩ => hzq_ne_d hd)
              (by dsimp [z_q]; rw [insertCoord_apply_same]; exact (le_abs_self _).trans hmb_lt.le)
          have hStep_fw : D.Φ_str t_fw (ψ_ch.symm y) = D.φ_q'.symm z_q := by
            rw [(hmid t_fw ⟨htfw_pos.le, le_rfl⟩).1]; exact hyfw_Q
          have hFy_gt_a : a < F (ψ_ch.symm y) := by
            have hI : y k ∈ Set.Icc (-(1 + δ_hi)) (1 + δ_hi) := ⟨by linarith only [hyIoo.1, hδhi_pos], by linarith only [hyIoo.2, hδhi_pos]⟩
            have h1 := ((hRout_props (dropCoord k y) hdn).1 (y k) hI).1
            rw [insertCoord_dropCoord] at h1; linarith only [h1, hη_pos]
          have htfw_lt_Tb : t_fw < T_b := by
            by_contra hge; push Not at hge
            have hle2 := flow_mono_F_5d hF D.hXstrcut_eq hXstr_nn D.hΦs_curve (t₁ := 0) (t₂ := t_fw - T_b) (by linarith only [hge])
              (fun s hs => (hmid s ⟨hs.1, by linarith only [hs.2, hTb_pos]⟩).2.1)
            rw [D.hΦs0, show t_fw - T_b = (-T_b) + t_fw by ring, ← D.hΦs_add, hStep_fw] at hle2
            linarith only [hle2, hTb_Fa, hFy_gt_a]
          refine ⟨T_b - t_fw, by linarith only [htfw_lt_Tb], fun t ht => ?_, ?_⟩
          · rw [show t = (t - t_fw) + t_fw by ring, ← D.hΦs_add, hStep_fw]
            exact hTb_W₀ (t - t_fw) ⟨by linarith only [ht.1], by linarith only [ht.2, htfw_pos]⟩
          · rw [show -(T_b - t_fw) = (-T_b) + t_fw by ring, ← D.hΦs_add, hStep_fw]; exact hTb_Fa
    -- Verify `D.Φ_str t (ψ_ch.symm y) ∉ S_core` for ALL `t ∈ [-T, 0]`!
    refine ⟨T, hT_pos, fun t ht => ⟨hT_W₀ t ht, ?_⟩, hT_Fa⟩
    rintro ⟨y_s, ⟨hd0, hk_s⟩, hEq⟩
    have hy_s_eq : y_s = EuclideanSpace.single k (y_s k) := by
      ext i; by_cases hik : i = k
      · subst hik; simp [euc5_single_apply]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
        have := congrArg (fun v : Euc4 => v j) hd0
        simpa [dropCoord_apply_coord, euc5_single_apply, k.succAbove_ne j] using this
    rw [hy_s_eq] at hEq
    by_cases h1 : 1 ≤ y_s k
    · have hFlt := hCbwd_F_lt y hy (y_s k) ⟨h1, (abs_le.mp hk_s).2⟩
      have hmono := flow_mono_F_5d hF D.hXstrcut_eq hXstr_nn D.hΦs_curve ht.2 (fun s hs => hT_W₀ s ⟨ht.1.trans hs.1, hs.2⟩)
      rw [D.hΦs0, ← hEq] at hmono; linarith only [hFlt, hmono]
    · push Not at h1
      have hgeFp := hspine_ge_Fp (y_s k) ⟨by dsimp [L_box] at hk_s; linarith only [(abs_le.mp hk_s).1, hδbox_pos, hδbox_le_hi], h1⟩ (-T - t) (by linarith only [ht.1])
      rw [hEq, D.hΦs_add, sub_add_cancel] at hgeFp; nlinarith only [hgeFp, hT_Fa, hFa_p, hrp]
  exact hCbwd_tr

end Part4EBackwardTransit

end Poincare4DModern.Outer
