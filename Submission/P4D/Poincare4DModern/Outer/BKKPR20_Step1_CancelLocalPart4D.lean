import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_CancelLocalPart4C

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR20 Step 1 — Forward Exit Transit Avoiding Spine (`Part 4D`)

Proves `cancelLocalSetup_cfwd_transit_5d`: every point of `C_fwd` transits forward under `D.Φ_str`
to `{b < F}` inside `W₀` while avoiding the spine `S_core`.
-/

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace Classical

private abbrev Euc4 := Poincare4DModern.DiffTop.Euc 4
private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

section Part4DForwardTransit

set_option maxHeartbeats 600000 in
/-- Every point of `C_fwd` transits forward under `D.Φ_str` to `{b < F}` avoiding `S_core`. -/
lemma cancelLocalSetup_cfwd_transit_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    (I : CancelLocalInput5D M) (S : CancelLocalSetup5D I) :
    ∀ z ∈ S.ψ_ch.symm '' cancelBfwd I.k S.R_out S.δ_box, ∃ T > 0,
      (∀ t ∈ Set.Icc (0 : ℝ) T, S.D.Φ_str t z ∈ I.W₀ ∧ S.D.Φ_str t z ∉ cancelScore I.k S.ψ_ch S.δ_box) ∧
      I.b < I.F (S.D.Φ_str T z) := by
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
  have hCfwd_F_gt : ∀ y ∈ B_fwd, ∀ x ∈ Set.Icc (-L_box) (-1 : ℝ),
      F (ψ_ch.symm (EuclideanSpace.single k x)) < F (ψ_ch.symm y) := by
    intro y hy x hx
    have hFx_le : F (ψ_ch.symm (EuclideanSpace.single k x)) ≤ F p + (mobiusSP s_p' T_big (-L_box)) ^ 2 := by
      have htgt := hsingle_tgt x (by rw [abs_lt]; exact ⟨by dsimp [L_box] at hx; linarith only [hx.1, hδbox_pos, hδbox_le_x], by linarith only [hx.2, hδx_pos]⟩)
      have hlt_xp : x < -Real.tanh (T_big / 2) := hx.2.trans_lt (tanh_ratio_identities T_big).1.1
      rw [hψ_P _ htgt (by simpa [euc5_single_apply] using hlt_xp), hdrop0, hexp0, euc5_single_apply, if_pos rfl]
      have hmb := hmobSP_hi x ⟨by dsimp [L_box] at hx; linarith only [hx.1, hδbox_pos, hδbox_le_hi], hx.2⟩
      have hcb : insertCoord k (0, mobiusSP s_p' T_big x) ∈ Metric.closedBall (0 : Euc5) r_p := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_insertCoord_le k 0 _).trans (by rw [norm_zero, zero_add]; linarith only [hmb, hsp'_lt, hrp])
      rw [hφp_F _ hcb]; rw [morseQuad_eq_sum_ite]
      rw [Finset.sum_eq_single k (fun i _ hik => by rw [insertCoord_apply_ne k hik]; split_ifs <;> simp) (by simp)]
      simp only [lt_irrefl, ↓reduceIte, insertCoord_apply_same]
      have hmono : mobiusSP s_p' T_big (-L_box) ≤ mobiusSP s_p' T_big x := by
        dsimp [mobiusSP]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_div_iff₀ (by dsimp [L_box]; linarith only [hδbox_pos]) (by linarith only [hx.2])]; nlinarith only [hx.1]
      have hnp : mobiusSP s_p' T_big x ≤ 0 := by
        dsimp [mobiusSP]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg (by linarith only [hx.2]) (by linarith only [hx.2]))
      nlinarith only [hmono, hnp]
    have hFy_gt : F p + (mobiusSP s_p' T_big (-L_box)) ^ 2 < F (ψ_ch.symm y) := by
      have hdn : ‖dropCoord k y‖ ≤ R_out := by
        have h1 : dropCoord k y = projV4 k (dropCoord k y) := by have h := projU4_add_projV4 k (dropCoord k y); rw [hy.1, zero_add] at h; exact h.symm
        rw [h1]; exact hy.2.elim (fun h => h.2) (fun h => h.1.le)
      by_cases hyP : y k < -Real.tanh (T_big / 2)
      · rw [hψ_P y (hBfwd_sub hy) hyP]
        have hev : expScale4 k (T_big / 2) (dropCoord k y) = Real.exp T_big • dropCoord k y := by
          dsimp [expScale4]; rw [hy.1, smul_zero, zero_add]
          have h1 : projV4 k (dropCoord k y) = dropCoord k y := by have h := projU4_add_projV4 k (dropCoord k y); rwa [hy.1, zero_add] at h
          rw [h1]; congr 1; ring
        have hmb_lt : |mobiusSP s_p' T_big (y k)| < s_p' := by
          by_cases hle1 : y k ≤ -1
          · exact (hmobSP_hi (y k) ⟨by
              rcases hy.2 with ⟨heq, _⟩ | ⟨_, hle⟩
              · rw [heq]; dsimp [L_mod]; linarith only [hδbox_pos, hδbox_le_hi]
              · dsimp [L_mod] at hle; linarith only [(abs_le.mp hle).1, hδbox_pos, hδbox_le_hi], hle1⟩).trans (by linarith only [hsp'_pos])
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
        have hcb : insertCoord k (expScale4 k (T_big / 2) (dropCoord k y), mobiusSP s_p' T_big (y k)) ∈ Metric.closedBall (0 : Euc5) r_p := by
          rw [hev, Metric.mem_closedBall, dist_zero_right]
          refine (norm_insertCoord_le k _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          have h1 : Real.exp T_big * ‖dropCoord k y‖ ≤ r_p / 8 :=
            (mul_le_mul_of_nonneg_left hdn (Real.exp_pos _).le).trans hRout_rp
          linarith only [h1, hmb_lt, hsp'_lt, hrp]
        rw [hφp_F _ hcb, hev]
        have hmq : morseQuad k.1 5 (insertCoord k (Real.exp T_big • dropCoord k y, mobiusSP s_p' T_big (y k))) =
            Real.exp T_big ^ 2 * ‖dropCoord k y‖ ^ 2 + (mobiusSP s_p' T_big (y k)) ^ 2 := by
          have h1 : morseQuad k.1 5 (insertCoord k (Real.exp T_big • dropCoord k y, mobiusSP s_p' T_big (y k))) =
              ‖insertCoord k (Real.exp T_big • dropCoord k y, mobiusSP s_p' T_big (y k))‖ ^ 2 := by
            rw [morseQuad_eq_sum_ite]; rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Real.norm_eq_abs, sq_abs]
            by_cases hi : i.1 < k.1
            · simp only [hi, ↓reduceIte]
              have hik : i ≠ k := Fin.ne_of_lt hi
              obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
              have hltj : j.1 < k.1 := by
                by_contra hge; push Not at hge
                have : (k.succAbove j).1 = j.1 + 1 := by rw [Fin.succAbove_of_le_castSucc k j (by exact hge)]; rfl
                omega
              have huj := congrArg (fun v : Euc4 => v j) hy.1
              have hproj : projU4 k (dropCoord k y) j = dropCoord k y j := by dsimp [projU4]; exact if_pos hltj
              rw [hproj] at huj; rw [insertCoord_apply_succAbove]; simp [huj]
            · simp [hi]
          rw [h1, norm_sq_insertCoord, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
        rw [hmq]
        rcases hy.2 with ⟨heq, _⟩ | ⟨heqR, _⟩
        · have hlt_m : mobiusSP s_p' T_big (-L_mod) < mobiusSP s_p' T_big (-L_box) := by
            dsimp [mobiusSP]; refine mul_lt_mul_of_pos_left ?_ (by positivity)
            rw [div_lt_div_iff₀ (by dsimp [L_mod]; linarith only [hδbox_pos]) (by dsimp [L_box]; linarith only [hδbox_pos])]
            dsimp [L_mod, L_box]; nlinarith only [hδbox_pos]
          have hnp : mobiusSP s_p' T_big (-L_box) < 0 := by
            dsimp [mobiusSP]; exact mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos (by dsimp [L_box]; linarith only [hδbox_pos]) (by dsimp [L_box]; linarith only [hδbox_pos]))
          rw [heq]; nlinarith only [hlt_m, hnp, sq_nonneg (Real.exp T_big * ‖dropCoord k y‖)]
        · have hdn_eq : ‖dropCoord k y‖ = R_out := by
            have h1 : dropCoord k y = projV4 k (dropCoord k y) := by have h := projU4_add_projV4 k (dropCoord k y); rw [hy.1, zero_add] at h; exact h.symm
            rw [h1, heqR]
          have hlt_m : |mobiusSP s_p' T_big (-L_box)| < Real.exp T_big * R_out / 2 := by
            have hle_m : mobiusSP s_p' T_big (-L_mod) ≤ mobiusSP s_p' T_big (-L_box) := by
              dsimp [mobiusSP]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [div_le_div_iff₀ (by dsimp [L_mod]; linarith only [hδbox_pos]) (by dsimp [L_box]; linarith only [hδbox_pos])]
              dsimp [L_mod, L_box]; nlinarith only [hδbox_pos]
            have hnp : mobiusSP s_p' T_big (-L_box) ≤ 0 := by
              dsimp [mobiusSP]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg (by dsimp [L_box]; linarith only [hδbox_pos]) (by dsimp [L_box]; linarith only [hδbox_pos]))
            have hnp2 : mobiusSP s_p' T_big (-L_mod) ≤ 0 := hle_m.trans hnp
            rw [abs_of_nonpos hnp]
            have hc2 : c_mob ≤ Real.exp T_big * R_out / 2 := hcmob_R
            rw [abs_of_nonpos hnp2] at hmobSP_box; linarith only [hle_m, hmobSP_box, hc2]
          rw [hdn_eq, ← sq_abs (mobiusSP s_p' T_big (-L_box))]
          nlinarith only [hlt_m, abs_nonneg (mobiusSP s_p' T_big (-L_box)), Real.exp_pos T_big, hRout_pos, sq_nonneg (mobiusSP s_p' T_big (y k))]
      · push Not at hyP
        have hI : y k ∈ Set.Icc (-Real.tanh (T_big / 2)) (1 + δ_hi) := ⟨hyP, by
          rcases hy.2 with ⟨heq, _⟩ | ⟨_, hle⟩
          · rw [heq]; dsimp [L_mod]; linarith only [hδbox_pos, hδhi_pos]
          · dsimp [L_mod] at hle; linarith only [(abs_le.mp hle).2, hδbox_pos, hδbox_le_hi]⟩
        have hFgt := (hRout_props (dropCoord k y) hdn).2.1 (y k) hI
        rw [insertCoord_dropCoord] at hFgt
        have hlt_m : |mobiusSP s_p' T_big (-L_box)| < s_p' / 2 := by
          have hle_m : mobiusSP s_p' T_big (-L_mod) ≤ mobiusSP s_p' T_big (-L_box) := by
            dsimp [mobiusSP]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_div_iff₀ (by dsimp [L_mod]; linarith only [hδbox_pos]) (by dsimp [L_box]; linarith only [hδbox_pos])]
            dsimp [L_mod, L_box]; nlinarith only [hδbox_pos]
          have hnp : mobiusSP s_p' T_big (-L_box) ≤ 0 := by
            dsimp [mobiusSP]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg (by dsimp [L_box]; linarith only [hδbox_pos]) (by dsimp [L_box]; linarith only [hδbox_pos]))
          rw [abs_of_nonpos hnp]; rw [abs_of_nonpos (hle_m.trans hnp)] at hmobSP_box
          have hc1 : c_mob ≤ s_p' / 2 := hcmob_sp
          linarith only [hle_m, hmobSP_box, hc1]
        rw [← sq_abs (mobiusSP s_p' T_big (-L_box))]
        nlinarith only [hFgt, hlt_m, abs_nonneg (mobiusSP s_p' T_big (-L_box)), hsp'_pos]
    linarith only [hFx_le, hFy_gt]
  have hCfwd_tr : ∀ z ∈ C_fwd, ∃ T > 0,
      (∀ t ∈ Set.Icc (0 : ℝ) T, D.Φ_str t z ∈ W₀ ∧ D.Φ_str t z ∉ S_core) ∧ b < F (D.Φ_str T z) := by
    rintro _ ⟨y, hy, rfl⟩
    have hdn : ‖dropCoord k y‖ ≤ R_out := by
      have h1 : dropCoord k y = projV4 k (dropCoord k y) := by have h := projU4_add_projV4 k (dropCoord k y); rw [hy.1, zero_add] at h; exact h.symm
      rw [h1]; exact hy.2.elim (fun h => h.2) (fun h => h.1.le)
    -- First obtain `T > 0` with `D.Φ_str ([0, T], ψ_ch.symm y) ⊆ W₀` and `b < F (D.Φ_str T (ψ_ch.symm y))`:
    obtain ⟨T, hT_pos, hT_W₀, hT_Fb⟩ : ∃ T > 0,
        (∀ t ∈ Set.Icc (0 : ℝ) T, D.Φ_str t (ψ_ch.symm y) ∈ W₀) ∧ b < F (D.Φ_str T (ψ_ch.symm y)) := by
      by_cases hyP : y k < -Real.tanh (T_big / 2)
      · rw [hψ_P y (hBfwd_sub hy) hyP]
        have hev : expScale4 k (T_big / 2) (dropCoord k y) = Real.exp T_big • dropCoord k y := by
          dsimp [expScale4]; rw [hy.1, smul_zero, zero_add]
          have h1 : projV4 k (dropCoord k y) = dropCoord k y := by have h := projU4_add_projV4 k (dropCoord k y); rwa [hy.1, zero_add] at h
          rw [h1]; congr 1; ring
        have hmb_lt : |mobiusSP s_p' T_big (y k)| < s_p' := by
          by_cases hle1 : y k ≤ -1
          · exact (hmobSP_hi (y k) ⟨by
              rcases hy.2 with ⟨heq, _⟩ | ⟨_, hle⟩
              · rw [heq]; dsimp [L_mod]; linarith only [hδbox_pos, hδbox_le_hi]
              · dsimp [L_mod] at hle; linarith only [(abs_le.mp hle).1, hδbox_pos, hδbox_le_hi], hle1⟩).trans (by linarith only [hsp'_pos])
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
        let z_p : Euc5 := insertCoord k (Real.exp T_big • dropCoord k y, mobiusSP s_p' T_big (y k))
        rw [hev]
        have hzp_cb : z_p ∈ Metric.closedBall (0 : Euc5) (3 * r_p / 4) := by
          rw [Metric.mem_closedBall, dist_zero_right]; dsimp [z_p]
          refine (norm_insertCoord_le k _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          have h1 : Real.exp T_big * ‖dropCoord k y‖ ≤ r_p / 8 := (mul_le_mul_of_nonneg_left hdn (Real.exp_pos _).le).trans hRout_rp
          linarith only [h1, hmb_lt, hsp'_lt, hrp]
        have hzp_u : projU4 k (dropCoord k z_p) = 0 := by
          dsimp [z_p]; rw [dropCoord_insertCoord, map_smul, hy.1, smul_zero]
        have hzp_ne_notγ : z_p ≠ 0 ∧ ¬ (dropCoord k z_p = 0 ∧ 0 < z_p k) := by
          rcases hy.2 with ⟨heq, _⟩ | ⟨heqR, _⟩
          · have hneg : z_p k < 0 := by
              dsimp [z_p]; rw [insertCoord_apply_same, heq]; dsimp [mobiusSP]
              exact mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos (by linarith only [hδbox_pos]) (by linarith only [hδbox_pos]))
            exact ⟨fun h0 => hneg.ne (by rw [h0]; rfl), fun ⟨_, hp⟩ => by linarith only [hneg, hp]⟩
          · have hne_d : dropCoord k z_p ≠ 0 := by
              dsimp [z_p]; rw [dropCoord_insertCoord]
              intro h0
              have h1 : dropCoord k y = 0 := (smul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne'
              rw [h1, map_zero, norm_zero] at heqR; linarith only [heqR, hRout_pos]
            exact ⟨fun h0 => hne_d (by rw [h0, map_zero]), fun ⟨hd, _⟩ => hne_d hd⟩
        exact transit_forward_Wu_p_5d (a := a) hF hW₀_open hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve hrp hrq hsp'_pos hsp'_lt hsq'_pos hsq'_lt
          hFpq_lt hFq_b hX_nn hX_pos hφp_ma hφq_ma hcb_p hcb_q hφp_W₀ hφq_W₀ hφpq_disj hφp_F hφq_F hφp_X hφq_X D B
          hγ₀'_str hSu_p_transit hU_uq_transit hzp_cb hzp_u hzp_ne_notγ.1 hzp_ne_notγ.2
      · push Not at hyP
        have heqR : ‖projV4 k (dropCoord k y)‖ = R_out := by
          rcases hy.2 with ⟨heq, _⟩ | ⟨hR, _⟩
          · exfalso; rw [heq] at hyP; have := (tanh_ratio_identities T_big).1.1; dsimp [L_mod] at hyP; linarith only [hyP, this, hδbox_pos]
          · exact hR
        by_cases hyQ : Real.tanh (T_big / 2) < y k
        · -- Piece Q with `u = 0, ‖v‖ = R_out`: flow forward in `D.φ_q'` to `U_uq` → `{b < F}`!
          rw [hψ_Q y (hBfwd_sub hy) hyQ]
          have hev : expScale4 k (-T_big / 2) (dropCoord k y) = Real.exp (-T_big) • dropCoord k y := by
            dsimp [expScale4]; rw [hy.1, smul_zero, zero_add]
            have h1 : projV4 k (dropCoord k y) = dropCoord k y := by have h := projU4_add_projV4 k (dropCoord k y); rwa [hy.1, zero_add] at h
            rw [h1]; congr 1; ring
          rw [hev]
          let v_q : Euc4 := Real.exp (-T_big) • dropCoord k y
          let z_k : ℝ := mobiusSQ (s_q' / 5) T_big (y k)
          have hvq_V : projV4 k v_q = v_q := by
            dsimp [v_q]; rw [map_smul]; congr 1; rw [← projU4_add_projV4 k (dropCoord k y), hy.1, zero_add, projV4_projV4]
          have hvq_U : projU4 k v_q = 0 := by dsimp [v_q]; rw [map_smul, hy.1, smul_zero]
          have hvq_norm : ‖v_q‖ = Real.exp (-T_big) * R_out := by
            dsimp [v_q]; rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
            have h1 : dropCoord k y = projV4 k (dropCoord k y) := by have h := projU4_add_projV4 k (dropCoord k y); rw [hy.1, zero_add] at h; exact h.symm
            rw [h1, heqR]
          have hvq_pos : 0 < ‖v_q‖ := by rw [hvq_norm]; positivity
          have hvq_lt : ‖v_q‖ < 3 * r_q / 4 := by
            rw [hvq_norm]
            have h1 : Real.exp (-T_big) ≤ Real.exp T_big := Real.exp_le_exp.mpr (by linarith only [hTbig_pos])
            have h2 := (mul_le_mul_of_nonneg_right h1 hRout_pos.le).trans hRout_rq
            linarith only [h2, hrq]
          have hzk_lt : |z_k| < s_q' / 5 := by
            dsimp [z_k]; by_cases hge1 : 1 ≤ y k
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
          let t_v : ℝ := (1 / 2 : ℝ) * Real.log ((3 * r_q / 4) / ‖v_q‖)
          have htv_pos : 0 < t_v := mul_pos (by norm_num) (Real.log_pos ((one_lt_div hvq_pos).mpr hvq_lt))
          have hexp_tv : Real.exp (2 * t_v) = (3 * r_q / 4) / ‖v_q‖ := by
            rw [show 2 * t_v = Real.log ((3 * r_q / 4) / ‖v_q‖) by dsimp [t_v]; ring, Real.exp_log (div_pos (by positivity) hvq_pos)]
          let g_q : ℝ → Euc5 := fun t => insertCoord k (Real.exp (2 * t) • v_q, Real.exp (-2 * t) * z_k)
          have hgq_eq : ∀ t, g_q t = WithLp.toLp 2 fun i : Fin 5 =>
              if i.1 < k.1 + 1 then Real.exp (-2 * t) * insertCoord k (v_q, z_k) i else Real.exp (2 * t) * insertCoord k (v_q, z_k) i := fun t => by
            ext i; by_cases hik : i = k
            · subst hik; simp [g_q, insertCoord_apply_same, Nat.lt_succ_self]
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
              dsimp [g_q]; rw [insertCoord_apply_succAbove, insertCoord_apply_succAbove]
              by_cases hlt : j.1 < k.1
              · have hj1 : (k.succAbove j).1 < k.1 + 1 := by rw [Fin.succAbove_of_castSucc_lt k j (by exact hlt)]; change j.1 < k.1 + 1; omega
                have hv0 : v_q j = 0 := by
                  have := congrArg (fun u : Euc4 => u j) hvq_U
                  have hp : projU4 k v_q j = v_q j := by rw [projU4_apply, if_pos hlt]
                  rwa [hp] at this
                simp [hj1, hv0]
              · have hj1 : ¬ (k.succAbove j).1 < k.1 + 1 := by rw [Fin.succAbove_of_le_castSucc k j (by exact not_lt.mp hlt)]; change ¬ (j.1 + 1 < k.1 + 1); omega
                simp [hj1]
          have hgq_cb : ∀ t ∈ Set.Icc (0 : ℝ) t_v, g_q t ∈ Metric.closedBall (0 : Euc5) (7 * r_q / 8) := fun t ht => by
            rw [Metric.mem_closedBall, dist_zero_right]; dsimp [g_q]
            refine (norm_insertCoord_le k _ _).trans ?_
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, abs_mul, abs_of_pos (Real.exp_pos _)]
            have he1 : Real.exp (2 * t) ≤ (3 * r_q / 4) / ‖v_q‖ := (Real.exp_le_exp.mpr (by linarith only [ht.2])).trans hexp_tv.le
            have h1 : Real.exp (2 * t) * ‖v_q‖ ≤ 3 * r_q / 4 := (mul_le_mul_of_nonneg_right he1 hvq_pos.le).trans (div_mul_cancel₀ _ hvq_pos.ne').le
            have h2 : Real.exp (-2 * t) * |z_k| ≤ s_q' / 5 := (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith only [ht.1])) (abs_nonneg _)).trans (by linarith only [hzk_lt])
            linarith only [h1, h2, hsq'_lt, hrq]
          have hφq'_W₀ : D.φ_q'.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ W₀ := by rw [D.hφq'_img_cb r_q hrq]; exact hφq_W₀
          have hΦ0_gq := flow_morseGrad2_chart_5d hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm.continuous hΦ₀_curve
            hrq D.hφq'_ma D.hcb_q' hφq'_W₀ D.hφq'_X le_rfl htv_pos.le
            (fun s hs => by rw [← hgq_eq s]; exact Metric.closedBall_subset_closedBall (by linarith only [hrq]) (hgq_cb s hs))
          have hK_zk : ∀ w ∈ D.K_str, ∃ yK ∈ Metric.ball (0 : Euc5) (r_q / 2), w = D.φ_q'.symm yK ∧ s_q' < yK k := by
            intro w hw; rw [D.hKstr_eq] at hw
            have hband : ∀ {R a' b' : ℝ}, 0 < R → R ≤ D.R_cap → -(1 / 4 : ℝ) < a' → b' < 0 →
                w ∈ D.φ_q'.symm '' (γqMap k s_q' '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) R ×ˢ Set.Icc a' b'))) →
                ∃ yK ∈ Metric.ball (0 : Euc5) (r_q / 2), w = D.φ_q'.symm yK ∧ s_q' < yK k := by
              rintro R a' b' hR hRle ha' hb' ⟨yK, ⟨_, ⟨⟨wK, τK⟩, ⟨hwK, hτK⟩, rfl⟩, rfl⟩, rfl⟩
              refine ⟨_, (D.hγq_tgt_of_band hR hRle ha' hb'.le _ ⟨_, ⟨⟨wK, τK⟩, ⟨hwK, hτK⟩, rfl⟩, rfl⟩).1, rfl, ?_⟩
              rw [γqMap_joinLastEuc, insertCoord_apply_same]
              nlinarith only [Real.one_lt_exp_iff.mpr (show 0 < -2 * τK by linarith only [hτK.2, hb']), hsq'_pos]
            rcases hw with ((m1 | m2) | m3) | m4
            · rw [D.hK₁_eq'] at m1; exact hband D.hR₁_pos D.hR₁_lt.le (by norm_num) (by norm_num) m1
            · rw [D.hK₂_eq] at m2; exact hband D.hR₂_pos D.hR₂_lt.le (by norm_num) (by norm_num) m2
            · rw [D.hK₃_eq] at m3; exact hband D.hR₃_pos D.hR₃_lt.le (by norm_num) (by norm_num) m3
            · rw [D.hK₄_eq] at m4; exact hband (mul_pos two_pos D.hreq0_pos) D.hreq0_cap (by norm_num) (by norm_num) m4
          have hΦstr_gq : ∀ t ∈ Set.Icc (0 : ℝ) t_v, D.Φ_str t (D.φ_q'.symm (insertCoord k (v_q, z_k))) = D.φ_q'.symm (g_q t) := fun t ht => by
            have heq := flow_eq_of_avoid_Ioo_5d (a := 0) (b := t_v) (fun x hxW hxK => by rw [D.hXstrcut_eq x hxW, D.hXstr_out x hxK, hXcut₀_eq x hxW])
              D.hΦs0 D.hΦs_add hΦ₀_sm.continuous D.hΦs_sm.continuous hΦ₀_curve D.hΦs_curve
              htv_pos.le le_rfl htv_pos.le (hΦ₀0 _) fun s hs => by
              refine ⟨(hΦ0_gq s ⟨hs.1.le, hs.2.le⟩).2, fun hk => ?_⟩
              rw [(hΦ0_gq s ⟨hs.1.le, hs.2.le⟩).1, ← hgq_eq s] at hk
              obtain ⟨yK, hyK_ball, hzEq, hyK_gt⟩ := hK_zk _ hk
              have hy_eq := D.φ_q'.symm.injOn (D.hcb_q' (Metric.closedBall_subset_closedBall (by linarith only [hrq]) (hgq_cb s ⟨hs.1.le, hs.2.le⟩)))
                (D.hcb_q' (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [hrq]) hyK_ball))) hzEq
              have hkEq : Real.exp (-2 * s) * z_k = yK k := by
                have := congrArg (fun u : Euc5 => u k) hy_eq; rwa [insertCoord_apply_same] at this
              have hle_zk : Real.exp (-2 * s) * z_k ≤ s_q' / 5 := by
                calc Real.exp (-2 * s) * z_k ≤ Real.exp (-2 * s) * |z_k| := mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le
                  _ ≤ 1 * (s_q' / 5) := mul_le_mul (Real.exp_le_one_iff.mpr (by linarith only [hs.1])) hzk_lt.le (abs_nonneg _) zero_le_one
                  _ = s_q' / 5 := one_mul _
              linarith only [hkEq, hyK_gt, hle_zk, hsq'_pos]
            rw [heq t ht, (hΦ0_gq t ht).1, ← hgq_eq t]
          have hgv_V : ‖projV4 k (dropCoord k (g_q t_v))‖ = 3 * r_q / 4 := by
            dsimp [g_q]; rw [dropCoord_insertCoord, map_smul, hvq_V, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hexp_tv, div_mul_cancel₀ _ hvq_pos.ne']
          have hgv_U : ‖projU4 k (dropCoord k (g_q t_v))‖ ≤ D.R_cap := by
            dsimp [g_q]; rw [dropCoord_insertCoord, map_smul, hvq_U, smul_zero, norm_zero]; exact D.hRcap_pos.le
          have hgv_k : |g_q t_v k| ≤ s_q' := by
            dsimp [g_q]; rw [insertCoord_apply_same, abs_mul, abs_of_pos (Real.exp_pos _)]
            have h1 : Real.exp (-2 * t_v) * |z_k| ≤ 1 * (s_q' / 5) :=
              mul_le_mul (Real.exp_le_one_iff.mpr (by linarith only [htv_pos])) hzk_lt.le (abs_nonneg _) zero_le_one
            linarith only [h1, hsq'_pos]
          obtain ⟨T_u, hTu_pos, hTu_W₀, hTu_Fb⟩ := hU_uq_transit (g_q t_v) (hgq_cb t_v ⟨htv_pos.le, le_rfl⟩) hgv_V hgv_U hgv_k
          have hFg_gt_K : ∀ w ∈ D.K_str, F w < F (D.φ_q'.symm (g_q t_v)) := fun w hw => by
            have hK_hi := B.hX₄_F_bounds.2.2 w hw
            rw [D.hφq'_F _ (Metric.closedBall_subset_closedBall (by linarith only [hrq]) (hgq_cb t_v ⟨htv_pos.le, le_rfl⟩))]
            have hmq : (3 * r_q / 4) ^ 2 - s_q' ^ 2 ≤ morseQuad (k.1 + 1) 5 (g_q t_v) := by
              have hsum : morseQuad (k.1 + 1) 5 (g_q t_v) = (3 * r_q / 4) ^ 2 - (g_q t_v k) ^ 2 := by
                have h1 : ‖Real.exp (2 * t_v) • v_q‖ = 3 * r_q / 4 := by
                  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hexp_tv, div_mul_cancel₀ _ hvq_pos.ne']
                have hu0 : ∀ i : Fin 5, i.1 < k.1 → g_q t_v i = 0 := fun i hi => by
                  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Fin.ne_of_lt hi)
                  have hltj : j.1 < k.1 := by
                    by_contra hge; push Not at hge
                    have : (k.succAbove j).1 = j.1 + 1 := by rw [Fin.succAbove_of_le_castSucc k j (by exact hge)]; rfl
                    omega
                  have := congrArg (fun u : Euc4 => u j) hvq_U
                  have hp : projU4 k v_q j = v_q j := by dsimp [projU4]; exact if_pos hltj
                  rw [hp] at this; dsimp [g_q]; rw [insertCoord_apply_succAbove]; simp [this]
                rw [morseQuad_eq_sum_ite]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
                simp only [Nat.lt_succ_self, ↓reduceIte]
                have hrest : ∑ i ∈ Finset.univ.erase k, (if i.1 < k.1 + 1 then -(g_q t_v i) ^ 2 else (g_q t_v i) ^ 2) =
                    ‖Real.exp (2 * t_v) • v_q‖ ^ 2 := by
                  have hnsq : ‖g_q t_v‖ ^ 2 = ‖Real.exp (2 * t_v) • v_q‖ ^ 2 + (g_q t_v k) ^ 2 := by
                    dsimp [g_q]; rw [norm_sq_insertCoord, insertCoord_apply_same]
                  rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hnsq
                  have hEr : ∑ i ∈ Finset.univ.erase k, (if i.1 < k.1 + 1 then -(g_q t_v i) ^ 2 else (g_q t_v i) ^ 2) =
                      ∑ i ∈ Finset.univ.erase k, ‖g_q t_v i‖ ^ 2 := by
                    refine Finset.sum_congr rfl fun i hi => ?_
                    rw [Real.norm_eq_abs, sq_abs]
                    have hne : i ≠ k := (Finset.mem_erase.mp hi).1
                    by_cases hilt : i.1 < k.1 + 1
                    · have hi' : i.1 < k.1 := by have := Fin.val_ne_of_ne hne; omega
                      simp [hilt, hu0 i hi']
                    · simp [hilt]
                  rw [hEr]; rw [Real.norm_eq_abs, sq_abs] at hnsq; linarith only [hnsq]
                rw [hrest, h1]; ring
              have hksq : (g_q t_v k) ^ 2 ≤ s_q' ^ 2 := by rw [← sq_abs (g_q t_v k)]; exact pow_le_pow_left₀ (abs_nonneg _) hgv_k 2
              linarith only [hsum, hksq]
            nlinarith only [hK_hi, hmq, D.hRcap_rq, hsq'_lt, hrq, D.hRcap_pos, hsq'_pos]
          have hΦstr_Tu : ∀ t ∈ Set.Icc (0 : ℝ) T_u, D.Φ_str t (D.φ_q'.symm (g_q t_v)) = Φ₀ t (D.φ_q'.symm (g_q t_v)) :=
            flow_eq_of_avoid_Ioo_5d (fun x hxW hxK => by rw [D.hXstrcut_eq x hxW, D.hXstr_out x hxK, hXcut₀_eq x hxW])
              D.hΦs0 D.hΦs_add hΦ₀_sm.continuous D.hΦs_sm.continuous hΦ₀_curve D.hΦs_curve
              hTu_pos.le le_rfl hTu_pos.le (hΦ₀0 _) fun s hs => ⟨hTu_W₀ s ⟨hs.1.le, hs.2.le⟩, fun hk => by
                have hle := flow_mono_F_5d hF hXcut₀_eq hX_nn hΦ₀_curve hs.1.le (fun u hu => hTu_W₀ u ⟨hu.1, hu.2.trans hs.2.le⟩)
                rw [hΦ₀0] at hle; linarith only [hle, hFg_gt_K _ hk]⟩
          refine ⟨t_v + T_u, add_pos htv_pos hTu_pos, fun t ht => ?_, ?_⟩
          · by_cases c : t ≤ t_v
            · rw [hΦstr_gq t ⟨ht.1, c⟩]; exact hφq'_W₀ ⟨_, Metric.closedBall_subset_closedBall (by linarith only [hrq]) (hgq_cb t ⟨ht.1, c⟩), rfl⟩
            · rw [show t = (t - t_v) + t_v by ring, ← D.hΦs_add, hΦstr_gq t_v ⟨htv_pos.le, le_rfl⟩, hΦstr_Tu (t - t_v) ⟨by linarith only [c], by linarith only [ht.2]⟩]
              exact hTu_W₀ (t - t_v) ⟨by linarith only [c], by linarith only [ht.2]⟩
          · rw [add_comm, ← D.hΦs_add, hΦstr_gq t_v ⟨htv_pos.le, le_rfl⟩, hΦstr_Tu T_u ⟨hTu_pos.le, le_rfl⟩]; exact hTu_Fb
        · -- Middle `[-tanh(T_big/2), tanh(T_big/2)]` with `u = 0, ‖v‖ = R_out`: flow backward inside `ψ_ch` into Piece P → `transit_forward_Wu_p_5d`!
          push Not at hyQ
          have hyIoo : y k ∈ Set.Ioo (-1 : ℝ) 1 := ⟨(tanh_ratio_identities T_big).1.1.trans_le hyP, hyQ.trans_lt (tanh_ratio_identities T_big).2.1.2⟩
          let t_bk : ℝ := max 1 ((1 / 2 : ℝ) * Real.log (((1 + y k) / (1 - y k)) * Real.exp (T_big + 1)))
          have htbk_pos : 0 < t_bk := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
          have hw_bd : ∀ s ∈ Set.Icc (-t_bk) (0 : ℝ), ‖expScale4 k s (dropCoord k y)‖ ≤ R_out := fun s hs => by
            dsimp [expScale4]; rw [hy.1, smul_zero, zero_add, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, heqR]
            exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith only [hs.2])) hRout_pos.le).trans (by rw [one_mul])
          have hmid := hflow_ψ_mid (dropCoord k y) (y k) (-t_bk) 0 hyIoo (by linarith only [htbk_pos]) le_rfl hw_bd
          rw [insertCoord_dropCoord] at hmid
          let y_bk : Euc5 := insertCoord k (expScale4 k (-t_bk) (dropCoord k y), rk (y k) (-t_bk))
          have hybk_lt : y_bk k < -Real.tanh (T_big / 2) := by
            dsimp [y_bk]; rw [insertCoord_apply_same]
            have hrat_pos : 0 < ((1 + y k) / (1 - y k)) * Real.exp (T_big + 1) :=
              mul_pos (div_pos (by linarith only [hyIoo.1]) (by linarith only [hyIoo.2])) (Real.exp_pos _)
            have he_ge : ((1 + y k) / (1 - y k)) * Real.exp (T_big + 1) ≤ Real.exp (2 * t_bk) :=
              (Real.exp_log hrat_pos).symm.trans_le (Real.exp_le_exp.mpr (by have : (1 / 2 : ℝ) * Real.log _ ≤ t_bk := le_max_right _ _; linarith only [this]))
            have hprod : Real.exp (2 * (-t_bk)) * Real.exp (2 * t_bk) = 1 := by rw [← Real.exp_add]; simp
            have hmul : (1 + y k) * Real.exp (2 * (-t_bk)) ≤ (1 - y k) * Real.exp (-(T_big + 1)) := by
              have h1my : 0 ≤ 1 - y k := by linarith only [hyIoo.2]
              have h1 := mul_le_mul_of_nonneg_left he_ge (show 0 ≤ (1 - y k) * Real.exp (2 * (-t_bk)) * Real.exp (-(T_big + 1)) by positivity)
              have h2 : (1 - y k) * Real.exp (2 * (-t_bk)) * Real.exp (-(T_big + 1)) * (((1 + y k) / (1 - y k)) * Real.exp (T_big + 1)) =
                  (1 + y k) * Real.exp (2 * (-t_bk)) := by
                have hexp1 : Real.exp (-(T_big + 1)) * Real.exp (T_big + 1) = 1 := by rw [← Real.exp_add]; simp
                have hne : 1 - y k ≠ 0 := by linarith only [hyIoo.2]
                calc (1 - y k) * Real.exp (2 * (-t_bk)) * Real.exp (-(T_big + 1)) * (((1 + y k) / (1 - y k)) * Real.exp (T_big + 1))
                    = ((1 - y k) * ((1 + y k) / (1 - y k))) * (Real.exp (-(T_big + 1)) * Real.exp (T_big + 1)) * Real.exp (2 * (-t_bk)) := by ring
                  _ = (1 + y k) * 1 * Real.exp (2 * (-t_bk)) := by rw [mul_div_cancel₀ _ hne, hexp1]
                  _ = (1 + y k) * Real.exp (2 * (-t_bk)) := by ring
              have h3 : (1 - y k) * Real.exp (2 * (-t_bk)) * Real.exp (-(T_big + 1)) * Real.exp (2 * t_bk) = (1 - y k) * Real.exp (-(T_big + 1)) := by
                linear_combination (1 - y k) * Real.exp (-(T_big + 1)) * hprod
              linarith only [h1, h2, h3]
            have hden : 0 < (1 + y k) * Real.exp (2 * (-t_bk)) + (1 - y k) := by nlinarith only [hyIoo.1, hyIoo.2, Real.exp_pos (2 * (-t_bk))]
            have hth := (tanh_ratio_identities T_big).2.2.1
            have hI := (tanh_ratio_identities T_big).1
            dsimp [rk, mobiusRK]; rw [div_lt_iff₀ hden]
            have h1 : Real.exp (-(T_big + 1)) < (1 + -Real.tanh (T_big / 2)) / (1 - -Real.tanh (T_big / 2)) :=
              (Real.exp_lt_exp.mpr (by linarith)).trans_eq hth.symm
            have h2 := (lt_div_iff₀ (show 0 < 1 - -Real.tanh (T_big / 2) by linarith only [hI.2])).mp h1
            nlinarith only [h2, hmul, hyIoo.2, hI.2]
          have hybk_Ioo := (hmid (-t_bk) ⟨le_rfl, by linarith only [htbk_pos]⟩).2.2
          have hybk_tgt : y_bk ∈ ψ_ch.target := by
            rw [hψ_tgt]; dsimp [y_bk]; rw [dropCoord_insertCoord, insertCoord_apply_same]
            exact ⟨(hw_bd (-t_bk) ⟨le_rfl, by linarith only [htbk_pos]⟩).trans_lt (by linarith only [hRout_lt_Rch, hRout_pos]),
              by rw [abs_lt]; exact ⟨by linarith only [hybk_Ioo.1, hδx_pos], by linarith only [hybk_Ioo.2, hδx_pos]⟩⟩
          have hybk_P : ψ_ch.symm y_bk = φ_p.symm (insertCoord k (Real.exp (T_big - 2 * t_bk) • dropCoord k y, mobiusSP s_p' T_big (y_bk k))) := by
            rw [hψ_P y_bk hybk_tgt hybk_lt]; congr 2; dsimp [y_bk]; rw [dropCoord_insertCoord, expScale4_add]
            dsimp [expScale4]; rw [hy.1, smul_zero, zero_add]
            have h1 : projV4 k (dropCoord k y) = dropCoord k y := by have h := projU4_add_projV4 k (dropCoord k y); rwa [hy.1, zero_add] at h
            rw [h1]; congr 1; congr 1; dsimp [T_big]; ring
          let z_p : Euc5 := insertCoord k (Real.exp (T_big - 2 * t_bk) • dropCoord k y, mobiusSP s_p' T_big (y_bk k))
          have hmb_lt : |mobiusSP s_p' T_big (y_bk k)| < s_p' := by
            have hyk_gt : -1 < y_bk k := by dsimp [y_bk]; rw [insertCoord_apply_same]; exact hybk_Ioo.1
            have hpos : 0 < mobiusSP s_p' T_big (y_bk k) := by
              dsimp [mobiusSP]; exact mul_pos (by positivity) (div_pos (by linarith only [hyk_gt]) (by linarith only [hybk_lt, (tanh_ratio_identities T_big).1.2]))
            rw [abs_of_pos hpos]; dsimp [mobiusSP]
            have hrat : (1 + y_bk k) / (1 - y_bk k) < Real.exp (-T_big) := by
              rw [← (tanh_ratio_identities T_big).2.2.1]
              have hI := (tanh_ratio_identities T_big).1
              rw [div_lt_div_iff₀ (by linarith only [hybk_lt, hI.2]) (by linarith only [hI.2])]; nlinarith only [hybk_lt]
            have hm := mul_lt_mul_of_pos_left hrat (show 0 < s_p' * Real.exp T_big by positivity)
            rw [mul_assoc s_p' (Real.exp T_big) (Real.exp (-T_big)), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hm
            exact hm
          have hzp_cb : z_p ∈ Metric.closedBall (0 : Euc5) (3 * r_p / 4) := by
            rw [Metric.mem_closedBall, dist_zero_right]; dsimp [z_p]
            refine (norm_insertCoord_le k _ _).trans ?_
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
            have he1 : Real.exp (T_big - 2 * t_bk) ≤ Real.exp T_big := Real.exp_le_exp.mpr (by linarith only [htbk_pos])
            have h1 : Real.exp (T_big - 2 * t_bk) * ‖dropCoord k y‖ ≤ r_p / 8 :=
              (mul_le_mul he1 hdn (norm_nonneg _) (Real.exp_pos _).le).trans hRout_rp
            linarith only [h1, hmb_lt, hsp'_lt, hrp]
          have hzp_u : projU4 k (dropCoord k z_p) = 0 := by dsimp [z_p]; rw [dropCoord_insertCoord, map_smul, hy.1, smul_zero]
          have hzp_ne_d : dropCoord k z_p ≠ 0 := by
            dsimp [z_p]; rw [dropCoord_insertCoord]; intro h0
            have h1 := (smul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne'
            rw [h1, map_zero, norm_zero] at heqR; linarith only [heqR, hRout_pos]
          obtain ⟨T_f, hTf_pos, hTf_W₀, hTf_Fb⟩ :=
            transit_forward_Wu_p_5d (a := a) hF hW₀_open hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve hrp hrq hsp'_pos hsp'_lt hsq'_pos hsq'_lt
              hFpq_lt hFq_b hX_nn hX_pos hφp_ma hφq_ma hcb_p hcb_q hφp_W₀ hφq_W₀ hφpq_disj hφp_F hφq_F hφp_X hφq_X D B
              hγ₀'_str hSu_p_transit hU_uq_transit hzp_cb hzp_u (fun h0 => hzp_ne_d (by rw [h0, map_zero])) (fun ⟨hd, _⟩ => hzp_ne_d hd)
          have hStep_bk : D.Φ_str (-t_bk) (ψ_ch.symm y) = φ_p.symm z_p := by
            rw [(hmid (-t_bk) ⟨le_rfl, by linarith only [htbk_pos]⟩).1]; exact hybk_P
          have hFy_lt_b : F (ψ_ch.symm y) < b := by
            have hI : y k ∈ Set.Icc (-(1 + δ_hi)) (1 + δ_hi) := ⟨by linarith only [hyIoo.1, hδhi_pos], by linarith only [hyIoo.2, hδhi_pos]⟩
            have h2 := ((hRout_props (dropCoord k y) hdn).1 (y k) hI).2
            rw [insertCoord_dropCoord] at h2; linarith only [h2, hη_pos]
          have htbk_lt_Tf : t_bk < T_f := by
            by_contra hge; push Not at hge
            have hle2 := flow_mono_F_5d hF D.hXstrcut_eq hXstr_nn D.hΦs_curve (t₁ := T_f - t_bk) (t₂ := 0) (by linarith only [hge])
              (fun s hs => (hmid s ⟨by linarith only [hs.1, hTf_pos], hs.2⟩).2.1)
            rw [D.hΦs0, show T_f - t_bk = T_f + (-t_bk) by ring, ← D.hΦs_add, hStep_bk] at hle2
            linarith only [hle2, hTf_Fb, hFy_lt_b]
          refine ⟨T_f - t_bk, by linarith only [htbk_lt_Tf], fun t ht => ?_, ?_⟩
          · rw [show t = (t + t_bk) + (-t_bk) by ring, ← D.hΦs_add, hStep_bk]
            exact hTf_W₀ (t + t_bk) ⟨by linarith only [ht.1, htbk_pos], by linarith only [ht.2]⟩
          · rw [show T_f - t_bk = T_f + (-t_bk) by ring, ← D.hΦs_add, hStep_bk]; exact hTf_Fb
    -- Now verify `D.Φ_str t (ψ_ch.symm y) ∉ S_core` for ALL `t ∈ [0, T]`!
    refine ⟨T, hT_pos, fun t ht => ⟨hT_W₀ t ht, ?_⟩, hT_Fb⟩
    rintro ⟨y_s, ⟨hd0, hk_s⟩, hEq⟩
    have hy_s_eq : y_s = EuclideanSpace.single k (y_s k) := by
      ext i; by_cases hik : i = k
      · subst hik; simp [euc5_single_apply]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
        have := congrArg (fun v : Euc4 => v j) hd0
        simpa [dropCoord_apply_coord, euc5_single_apply, k.succAbove_ne j] using this
    rw [hy_s_eq] at hEq
    by_cases h1 : y_s k ≤ -1
    · have hFlt := hCfwd_F_gt y hy (y_s k) ⟨(abs_le.mp hk_s).1, h1⟩
      have hmono := flow_mono_F_5d hF D.hXstrcut_eq hXstr_nn D.hΦs_curve ht.1 (fun s hs => hT_W₀ s ⟨hs.1, hs.2.trans ht.2⟩)
      rw [D.hΦs0, ← hEq] at hmono; linarith only [hFlt, hmono]
    · push Not at h1
      have hleFq := hspine_le_Fq (y_s k) ⟨h1, by dsimp [L_box] at hk_s; linarith only [(abs_le.mp hk_s).2, hδbox_pos, hδbox_le_hi]⟩ (T - t) (by linarith only [ht.2])
      rw [hEq, D.hΦs_add, sub_add_cancel] at hleFq; nlinarith only [hleFq, hT_Fb, hFq_b, hrq]
  -- Exact mirror: EVERY `z ∈ C_bwd` transits backward under `D.Φ_str` to `{F < a}` avoiding `S_core`!
  exact hCfwd_tr

end Part4DForwardTransit

end Poincare4DModern.Outer
