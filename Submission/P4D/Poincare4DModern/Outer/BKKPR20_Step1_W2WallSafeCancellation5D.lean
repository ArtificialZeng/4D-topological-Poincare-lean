import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingCancelLocal5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2WallSafeCancelSetup5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Wall-safe local cancellation

The height may be changed throughout its saturated tube, but the vector field
is changed only near the old joining orbit and the two Morse charts. This
permits barrier preservation even when the transit tube crosses barriers.
-/

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace Classical

private abbrev Euc4 := Poincare4DModern.DiffTop.Euc 4
private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

set_option maxHeartbeats 1600000 in
/-- A local Milnor cancellation with independent compact support for the vector
field, inside an arbitrarily small open neighborhood of the original connector
and its endpoint Morse balls. -/
theorem w2_exists_local_milnor_cancellation_preserving_field_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X X_cut₀ : SmoothVectorField 5 M}
    {W₀ K_cut₀ : Set M} (hW₀_open : IsOpen W₀) (hKcut₀_cpt : IsCompact K_cut₀)
    (hXcut₀_eq : ∀ x ∈ W₀, X_cut₀.toFun x = X.toFun x)
    (hXcut₀_van : ∀ x ∉ K_cut₀, X_cut₀.toFun x = 0)
    {Φ₀ : ℝ → M → M}
    (hΦ₀0 : ∀ x, Φ₀ 0 x = x)
    (hΦ₀_add : ∀ s t x, Φ₀ s (Φ₀ t x) = Φ₀ (s + t) x)
    (hΦ₀_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ₀))
    (hΦ₀_curve : ∀ x, X_cut₀.IsIntegralCurve (fun t => Φ₀ t x) Set.univ)
    {k : Fin 5} {p q : M} {a b r_p r_q s_p s_q T₀ : ℝ}
    (hrp : 0 < r_p) (hrq : 0 < r_q)
    (hsp : 0 < s_p) (hsp_lt : s_p < r_p / 4)
    (hsq : 0 < s_q) (hsq_lt : s_q < r_q / 5)
    (hT₀ : 0 < T₀)
    (hFa_p : a < F p - r_p ^ 2)
    (hFpq_lt : F p + r_p ^ 2 < F q - r_q ^ 2)
    (hFq_b : F q + r_q ^ 2 < b)
    (hX_nn : ∀ x ∈ W₀, 0 ≤ X.lieDeriv F x)
    (hX_pos : ∀ x ∈ W₀, x ≠ p → x ≠ q → 0 < X.lieDeriv F x)
    {φ_p φ_q : OpenPartialHomeomorph M Euc5}
    (hφp_ma : φ_p ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hφq_ma : φ_q ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hcb_p : Metric.closedBall (0 : Euc5) r_p ⊆ φ_p.target)
    (hcb_q : Metric.closedBall (0 : Euc5) r_q ⊆ φ_q.target)
    (hp_zero : φ_p.symm 0 = p) (hq_zero : φ_q.symm 0 = q)
    (hφp_W₀ : φ_p.symm '' Metric.closedBall (0 : Euc5) r_p ⊆ W₀)
    (hφq_W₀ : φ_q.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ W₀)
    (hφpq_disj : Disjoint (φ_p.symm '' Metric.closedBall (0 : Euc5) r_p)
      (φ_q.symm '' Metric.closedBall (0 : Euc5) r_q))
    (hφp_F : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, F (φ_p.symm y) = F p + morseQuad k.1 5 y)
    (hφq_F : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, F (φ_q.symm y) = F q + morseQuad (k.1 + 1) 5 y)
    (hφp_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, chartVec φ_p X.toFun y = morseGrad2 k.1 y)
    (hφq_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, chartVec φ_q X.toFun y = morseGrad2 (k.1 + 1) y)
    (hγ₀_W₀ : ∀ t ∈ Set.Icc (0 : ℝ) T₀, Φ₀ t (φ_p.symm (insertCoord k (0, s_p))) ∈ W₀)
    (hγ₀_end : Φ₀ T₀ (φ_p.symm (insertCoord k (0, s_p))) = φ_q.symm (insertCoord k (0, s_q)))
    (hγ₀_pos : ∀ t ∈ Set.Icc (0 : ℝ) T₀, 0 < X.lieDeriv F (Φ₀ t (φ_p.symm (insertCoord k (0, s_p)))))
    (htrans : ∀ (P : Euc4 → Euc4) (τ : Euc4 → ℝ) (L_P : Euc4 ≃L[ℝ] Euc4) (r_P : ℝ),
      0 < r_P → P 0 = 0 → τ 0 = T₀ → HasFDerivAt P L_P.toContinuousLinearMap 0 →
      (∀ w ∈ Metric.ball (0 : Euc4) r_P,
        Φ₀ (τ w) (φ_p.symm (insertCoord k (w, s_p))) = φ_q.symm (insertCoord k (P w, s_q))) →
      ∀ w : Euc4, projU4 k w = 0 → projV4 k (L_P w) = 0 → w = 0)
    (hSu_p_transit : ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_p / 4),
      projU4 k (dropCoord k y) = 0 → ¬ (dropCoord k y = 0 ∧ 0 < y k) →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ t (φ_p.symm y) ∈ W₀) ∧ b < F (Φ₀ T (φ_p.symm y)))
    (hSu_q_transit : ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q / 4),
      projU4 k (dropCoord k y) = 0 → y k = 0 →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ t (φ_q.symm y) ∈ W₀) ∧ b < F (Φ₀ T (φ_q.symm y)))
    (hSs_q_transit : ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q / 4),
      projV4 k (dropCoord k y) = 0 → ¬ (dropCoord k y = 0 ∧ 0 < y k) →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ t (φ_q.symm y) ∈ W₀) ∧ F (Φ₀ (-T) (φ_q.symm y)) < a)
    (hSs_p_transit : ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_p / 4),
      projV4 k (dropCoord k y) = 0 → y k = 0 →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ t (φ_p.symm y) ∈ W₀) ∧ F (Φ₀ (-T) (φ_p.symm y)) < a)
    (V : Set M) (hV : IsOpen V)
    (hφp_V : φ_p.symm '' Metric.closedBall (0 : Euc5) r_p ⊆ V)
    (hφq_V : φ_q.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ V)
    (hγ₀_V : ∀ t ∈ Set.Icc (0 : ℝ) T₀, Φ₀ t (φ_p.symm (insertCoord k (0, s_p))) ∈ V) :
    ∃ (F_new : M → ℝ) (X_new : SmoothVectorField 5 M) (K_supp : Set M),
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F_new ∧
      IsCompact K_supp ∧
      K_supp ⊆ W₀ ∧
      K_supp ⊆ {x : M | a < F x ∧ F x < b} ∧
      (∀ x ∉ K_supp, F_new x = F x) ∧
      (∀ x ∉ K_supp, X_new.toFun x = X.toFun x) ∧
      (∀ x ∈ W₀, 0 < X_new.lieDeriv F_new x) ∧
      (∀ x ∈ W₀, ¬ IsCriticalPt 5 F_new x) ∧
      (∀ x ∉ K_supp, X_new.lieDeriv F_new x = X.lieDeriv F x) ∧
      (∀ x : M, 0 ≤ X.lieDeriv F x → 0 ≤ X_new.lieDeriv F_new x) ∧
      (∀ x : M, (∀ z : M, 0 < X.lieDeriv F z ↔ ¬ IsCriticalPt 5 F z) →
        (0 < X_new.lieDeriv F_new x ↔ ¬ IsCriticalPt 5 F_new x)) ∧
      (IsMorse 5 F → IsMorse 5 F_new) ∧
      (∃ K_field : Set M, IsCompact K_field ∧ K_field ⊆ V ∧ K_field ⊆ K_supp ∧
        (∀ x ∉ K_field, X_new.toFun x = X.toFun x)) := by
  classical
  let I : CancelLocalInput5D M := ⟨F, hF, X, X_cut₀, W₀, K_cut₀, hW₀_open, hKcut₀_cpt, hXcut₀_eq, hXcut₀_van, Φ₀, hΦ₀0, hΦ₀_add, hΦ₀_sm, hΦ₀_curve, k, p, q, a, b, r_p, r_q, s_p, s_q, T₀, hrp, hrq, hsp, hsp_lt, hsq, hsq_lt, hT₀, hFa_p, hFpq_lt, hFq_b, hX_nn, hX_pos, φ_p, φ_q, hφp_ma, hφq_ma, hcb_p, hcb_q, hp_zero, hq_zero, hφp_W₀, hφq_W₀, hφpq_disj, hφp_F, hφq_F, hφp_X, hφq_X, hγ₀_W₀, hγ₀_end, hγ₀_pos, htrans, hSu_p_transit, hSu_q_transit, hSs_q_transit, hSs_p_transit⟩
  obtain ⟨S, hψ_V⟩ := w2_build_cancelLocalSetup_safe_5d I V hV hφp_V hφq_V hγ₀_V
  have hCfwd_tr := cancelLocalSetup_cfwd_transit_5d I S
  have hCbwd_tr := cancelLocalSetup_cbwd_transit_5d I S
  dsimp only [I] at S hCfwd_tr hCbwd_tr hψ_V
  rcases S with ⟨s_p', s_q', T₀', hsp'_pos, hsq'_pos, hsp'_lt, hsq'_lt, hT₀'_pos, D, B, ψ_ch, R_ch, δ_x, hRch_pos, hδx_pos, hδx_lt, hψ_ma, hψ_tgt, hψ_W₀, hp_ch, hq_ch, hψ_P, hψ_Q, hψ_X, hXstr_nn, hU_uq_transit, hU_sp_transit, η, hη_pos, hba_4η, hFp_gt, hFq_lt, δ_hi, hδhi_pos, hδhi_le, hmobSP_hi, hmobSQ_hi, hγ₀'_str, hspine_le_Fq, hspine_ge_Fp, R_out, hRout_pos, hRout_lt_Rch, hRout_rp, hRout_rq, hRout_props, c_mob, δ_box, hcmob_pos, hcmob_sp, hcmob_sq, hcmob_R, hδbox_pos, hδbox_le_hi, hδbox_le_x, hmobSP_box, hmobSQ_box, hflow_ψ_mid, hBfwd_sub, hBbwd_sub, hBfwd_cpt, hBbwd_cpt, hCfwd_cpt, hCbwd_cpt⟩
  dsimp only at hψ_V hCfwd_tr hCbwd_tr hψ_ma hψ_tgt hψ_W₀ hp_ch hq_ch hψ_P hψ_Q hψ_X hXstr_nn hRout_props hBfwd_sub hBbwd_sub hBfwd_cpt hBbwd_cpt hCfwd_cpt hCbwd_cpt hba_4η hFp_gt hFq_lt
  change FourBandStraightenData F X X_cut₀ W₀ Φ₀ k q r_p r_q s_p' s_q' T₀' φ_p φ_q at D
  let L_mod : ℝ := 1 + 3 * δ_box / 4
  let L_box : ℝ := 1 + 2 * δ_box / 3
  let S_core : Set M := cancelScore k ψ_ch δ_box
  let B_fwd : Set Euc5 := cancelBfwd k R_out δ_box
  let B_bwd : Set Euc5 := cancelBbwd k R_out δ_box
  let C_fwd : Set M := ψ_ch.symm '' B_fwd
  let C_bwd : Set M := ψ_ch.symm '' B_bwd
  -- Step 5: Apply `exists_open_avoiding_spine_of_compact_5d` to `C_fwd` and `C_bwd`, then choose `ρ > 0`!
  obtain ⟨U_fwd, ρ_fwd, hUfwd_open, hCfwd_U, hρfwd_pos, _, hUfwd_tr⟩ :=
    exists_open_avoiding_spine_of_compact_5d hF.continuous hW₀_open hCfwd_cpt D.hΦs_sm.continuous
      hRch_pos hδbox_pos hδbox_le_x hψ_tgt (isOpen_Ioi.preimage hF.continuous) true hCfwd_tr
  obtain ⟨U_bwd, ρ_bwd, hUbwd_open, hCbwd_U, hρbwd_pos, _, hUbwd_tr⟩ :=
    exists_open_avoiding_spine_of_compact_5d hF.continuous hW₀_open hCbwd_cpt D.hΦs_sm.continuous
      hRch_pos hδbox_pos hδbox_le_x hψ_tgt (isOpen_Iio.preimage hF.continuous) false hCbwd_tr
  have hO_fwd_euc : IsOpen (ψ_ch.target ∩ ψ_ch.symm ⁻¹' U_fwd) :=
    ψ_ch.continuousOn_symm.isOpen_inter_preimage ψ_ch.open_target hUfwd_open
  have hO_bwd_euc : IsOpen (ψ_ch.target ∩ ψ_ch.symm ⁻¹' U_bwd) :=
    ψ_ch.continuousOn_symm.isOpen_inter_preimage ψ_ch.open_target hUbwd_open
  obtain ⟨ε_f, hεf_pos, hεf_sub⟩ := hBfwd_cpt.exists_thickening_subset_open hO_fwd_euc
    (fun y hy => ⟨hBfwd_sub hy, hCfwd_U ⟨y, hy, rfl⟩⟩)
  obtain ⟨ε_b, hεb_pos, hεb_sub⟩ := hBbwd_cpt.exists_thickening_subset_open hO_bwd_euc
    (fun y hy => ⟨hBbwd_sub hy, hCbwd_U ⟨y, hy, rfl⟩⟩)
  obtain ⟨ρ, hρ_pos, hρ_lt_Rout, hρ_lt_Rch, hρ_fwd, hρ_bwd, hρ_ef, hρ_eb⟩ :
      ∃ ρ : ℝ, 0 < ρ ∧ 2 * ρ < R_out ∧ 2 * ρ < R_ch ∧ ρ ≤ ρ_fwd ∧ ρ ≤ ρ_bwd ∧ ρ ≤ ε_f / 2 ∧ ρ ≤ ε_b / 2 := by
    let ρ : ℝ := min (min ρ_fwd ρ_bwd) (min (R_out / 4) (min (ε_f / 2) (ε_b / 2)))
    have hρ_pos : 0 < ρ := lt_min (lt_min hρfwd_pos hρbwd_pos) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
    have hρ_lt_Rout : 2 * ρ < R_out := by
      have : ρ ≤ R_out / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith only [this, hRout_pos]
    have hρ_lt_Rch : 2 * ρ < R_ch := by linarith only [hρ_lt_Rout, hRout_lt_Rch, hRout_pos]
    exact ⟨ρ, hρ_pos, hρ_lt_Rout, hρ_lt_Rch,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  -- Step 6: Install `modelCancelVF k δ_box ρ` in `ψ_ch`, build global flow `Φ_cancel`!
  obtain ⟨X_cancel, K_box, hKbox_eq, hKbox_cpt, hKbox_src, hXcancel_out, hψ_Xcancel⟩ :=
    install_modelCancelVF_in_chart_5d hRch_pos hδbox_pos hδbox_le_x hρ_pos hρ_lt_Rch hψ_ma hψ_tgt hψ_X
  let X_diff : SmoothVectorField 5 M := X_cancel.add (X.smul (fun _ => (-1 : ℝ)) contMDiff_const)
  let X_cancel_cut : SmoothVectorField 5 M := X_cut₀.add X_diff
  have hXc_cut_eq : ∀ x ∈ W₀, X_cancel_cut.toFun x = X_cancel.toFun x := fun x hx => by
    change X_cut₀.toFun x + (X_cancel.toFun x + (-1 : ℝ) • X.toFun x) = X_cancel.toFun x
    rw [hXcut₀_eq x hx, neg_one_smul]; abel
  have hXc_cut_van : ∀ x ∉ K_cut₀ ∪ (D.K_str ∪ K_box), X_cancel_cut.toFun x = 0 := fun x hx => by
    have hx1 : x ∉ K_cut₀ := fun h => hx (Or.inl h)
    have hx2 : x ∉ D.K_str := fun h => hx (Or.inr (Or.inl h))
    have hx3 : x ∉ K_box := fun h => hx (Or.inr (Or.inr h))
    change X_cut₀.toFun x + (X_cancel.toFun x + (-1 : ℝ) • X.toFun x) = 0
    rw [hXcut₀_van x hx1, hXcancel_out x hx3, D.hXstr_out x hx2, zero_add, neg_one_smul, add_neg_cancel]
  obtain ⟨Φ_cancel, hΦc0, hΦc_add, _, hΦc_sm, hΦc_curve, _⟩ :=
    SmoothVectorField.exists_global_smooth_flow_compact_support X_cancel_cut
      (hKcut₀_cpt.union (D.hKstr_cpt.union hKbox_cpt)) hXc_cut_van
  -- Step 7: Verify EVERY `x ∈ K_mod := ψ_ch.symm '' B_mod` transits under `Φ_cancel` inside `W₀`!
  let B_mod : Set Euc5 := {y : Euc5 | cancelUSq k y ≤ (5 * ρ / 4) ^ 2 ∧ cancelVSq k y ≤ (5 * ρ / 4) ^ 2 ∧ |y k| ≤ L_mod}
  let K_mod : Set M := ψ_ch.symm '' B_mod
  have hBmod_sub : B_mod ⊆ ψ_ch.target := fun y hy => by
    rw [hψ_tgt]
    have hnsq : ‖dropCoord k y‖ ^ 2 ≤ 2 * (5 * ρ / 4) ^ 2 := by
      have h1 := norm_sq_add_projU4_projV4 k (dropCoord k y)
      have hu : cancelUSq k y = ‖projU4 k (dropCoord k y)‖ ^ 2 := by simpa [insertCoord_dropCoord] using cancelUSq_insertCoord k (dropCoord k y) (y k)
      have hv : cancelVSq k y = ‖projV4 k (dropCoord k y)‖ ^ 2 := by simpa [insertCoord_dropCoord] using cancelVSq_insertCoord k (dropCoord k y) (y k)
      nlinarith only [h1, hu, hv, hy.1, hy.2.1]
    have hdn : ‖dropCoord k y‖ ≤ R_out := by nlinarith only [hnsq, norm_nonneg (dropCoord k y), hρ_pos, hρ_lt_Rout]
    exact ⟨hdn.trans_lt (by linarith only [hRout_lt_Rch, hRout_pos]), hy.2.2.trans_lt (by dsimp [L_mod]; linarith only [hδbox_pos, hδbox_le_x])⟩
  have hBmod_cpt : IsCompact B_mod := by
    have hcl : IsClosed B_mod :=
      (isClosed_le (contDiff_cancelUSq k).continuous continuous_const).inter
        ((isClosed_le (contDiff_cancelVSq k).continuous continuous_const).inter
          (isClosed_le (continuous_abs.comp (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous) continuous_const))
    refine (isCompact_closedBall (0 : Euc5) (R_out + L_mod)).of_isClosed_subset hcl fun y hy => ?_
    rw [Metric.mem_closedBall, dist_zero_right, ← insertCoord_dropCoord k y]
    have hnsq : ‖dropCoord k y‖ ^ 2 ≤ 2 * (5 * ρ / 4) ^ 2 := by
      have h1 := norm_sq_add_projU4_projV4 k (dropCoord k y)
      have hu : cancelUSq k y = ‖projU4 k (dropCoord k y)‖ ^ 2 := by simpa [insertCoord_dropCoord] using cancelUSq_insertCoord k (dropCoord k y) (y k)
      have hv : cancelVSq k y = ‖projV4 k (dropCoord k y)‖ ^ 2 := by simpa [insertCoord_dropCoord] using cancelVSq_insertCoord k (dropCoord k y) (y k)
      nlinarith only [h1, hu, hv, hy.1, hy.2.1]
    have hdn : ‖dropCoord k y‖ ≤ R_out := by nlinarith only [hnsq, norm_nonneg (dropCoord k y), hρ_pos, hρ_lt_Rout]
    exact (norm_insertCoord_le k _ _).trans (by linarith only [hdn, hy.2.2])
  have hKmod_cpt : IsCompact K_mod := hBmod_cpt.image_of_continuousOn (ψ_ch.continuousOn_symm.mono hBmod_sub)
  have hKmod_W₀ : K_mod ⊆ W₀ := fun _ ⟨y, hy, hEq⟩ => hEq ▸ hψ_W₀ (ψ_ch.map_target (hBmod_sub hy))
  have hKbox_int : K_box ⊆ interior K_mod := by
    let B_open : Set Euc5 := {y : Euc5 | cancelUSq k y < (5 * ρ / 4) ^ 2 ∧ cancelVSq k y < (5 * ρ / 4) ^ 2 ∧ |y k| < L_mod}
    have hBo_open : IsOpen B_open :=
      (isOpen_lt (contDiff_cancelUSq k).continuous continuous_const).inter
        ((isOpen_lt (contDiff_cancelVSq k).continuous continuous_const).inter
          (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous) continuous_const))
    have hBo_sub : B_open ⊆ B_mod := fun y hy => ⟨hy.1.le, hy.2.1.le, hy.2.2.le⟩
    have hKopen : IsOpen (ψ_ch.symm '' B_open) := by
      have hEq : ψ_ch.symm '' B_open = ψ_ch.source ∩ ψ_ch ⁻¹' B_open := by
        ext z; constructor
        · rintro ⟨y, hy, rfl⟩
          have hyt := hBmod_sub (hBo_sub hy)
          exact ⟨ψ_ch.map_target hyt, by change ψ_ch (ψ_ch.symm y) ∈ B_open; rwa [ψ_ch.right_inv hyt]⟩
        · rintro ⟨hz, hzb⟩; exact ⟨ψ_ch z, hzb, ψ_ch.left_inv hz⟩
      rw [hEq]; exact ψ_ch.continuousOn.isOpen_inter_preimage ψ_ch.open_source hBo_open
    have hKbox_Bo : K_box ⊆ ψ_ch.symm '' B_open := by
      rw [hKbox_eq]; rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, ⟨by nlinarith only [hy.1, hρ_pos], by nlinarith only [hy.2.1, hρ_pos], by dsimp [L_mod]; linarith only [hy.2.2, hδbox_pos]⟩, rfl⟩
    exact hKbox_Bo.trans (interior_maximal (Set.image_mono hBo_sub) hKopen)
  have hKmod_ht : ∀ x ∈ K_mod, a + 2 * η < F x ∧ F x < b - 2 * η := by
    rintro _ ⟨y, hy, rfl⟩
    have hnsq : ‖dropCoord k y‖ ^ 2 ≤ 2 * (5 * ρ / 4) ^ 2 := by
      have h1 := norm_sq_add_projU4_projV4 k (dropCoord k y)
      have hu : cancelUSq k y = ‖projU4 k (dropCoord k y)‖ ^ 2 := by simpa [insertCoord_dropCoord] using cancelUSq_insertCoord k (dropCoord k y) (y k)
      have hv : cancelVSq k y = ‖projV4 k (dropCoord k y)‖ ^ 2 := by simpa [insertCoord_dropCoord] using cancelVSq_insertCoord k (dropCoord k y) (y k)
      nlinarith only [h1, hu, hv, hy.1, hy.2.1]
    have hdn : ‖dropCoord k y‖ ≤ R_out := by nlinarith only [hnsq, norm_nonneg (dropCoord k y), hρ_pos, hρ_lt_Rout]
    have hI : y k ∈ Set.Icc (-(1 + δ_hi)) (1 + δ_hi) := by
      have := abs_le.mp hy.2.2; dsimp [L_mod] at this
      exact ⟨by linarith only [this.1, hδbox_pos, hδbox_le_hi], by linarith only [this.2, hδbox_pos, hδbox_le_hi]⟩
    have h := (hRout_props (dropCoord k y) hdn).1 (y k) hI
    rwa [insertCoord_dropCoord] at h
  have hlat := modelMorseVF_exit_lateral_5d hXc_cut_eq hΦc0 hΦc_add hΦc_sm.continuous hΦc_curve
    hRch_pos hδbox_pos hδbox_le_x hRout_pos hRout_lt_Rch hρ_pos hρ_lt_Rout hψ_ma hψ_tgt hψ_W₀ hψ_Xcancel
  have hKmod_transit : ∀ x ∈ K_mod, ∃ t_a t_b : ℝ, t_a < 0 ∧ 0 < t_b ∧
      F (Φ_cancel t_a x) < a ∧ b < F (Φ_cancel t_b x) ∧
      ∀ s ∈ Set.Icc t_a t_b, Φ_cancel s x ∈ W₀ := by
    rintro _ ⟨y₀, hy₀, rfl⟩
    obtain ⟨⟨t₁, ht1_nn, ht1_stay, y₁, hy₁_B, hy₁_eq, hy₁_face⟩,
            ⟨t₀, ht0_np, ht0_stay, y_in, hyin_B, hyin_eq, hyin_face⟩⟩ :=
      modelCancelVF_box_mod_exit_5d hXc_cut_eq hΦc0 hΦc_sm.continuous hΦc_curve
        hRch_pos hδbox_pos hδbox_le_x hρ_pos hρ_lt_Rch hψ_ma hψ_tgt hψ_W₀ hψ_Xcancel hy₀
    -- Forward transit from `ψ_ch.symm y₀`:
    obtain ⟨t_f, htf_pos, htf_W₀, htf_Fb⟩ : ∃ t_f > 0, (∀ s ∈ Set.Icc (0 : ℝ) t_f, Φ_cancel s (ψ_ch.symm y₀) ∈ W₀) ∧ b < F (Φ_cancel t_f (ψ_ch.symm y₀)) := by
      -- Reach a point `ψ_ch.symm y_e ∈ U_fwd` at time `t_1e ≥ t₁`!
      obtain ⟨t_1e, ht1e_nn, ht1e_W₀, y_e, hye_U, hye_eq⟩ : ∃ t_1e ≥ 0,
          (∀ s ∈ Set.Icc (0 : ℝ) t_1e, Φ_cancel s (ψ_ch.symm y₁) ∈ W₀) ∧
          ∃ y_e : Euc5, ψ_ch.symm y_e ∈ U_fwd ∧ Φ_cancel t_1e (ψ_ch.symm y₁) = ψ_ch.symm y_e := by
        have hmem_Ufwd : ∀ y_e : Euc5, ‖projU4 k (dropCoord k y_e)‖ ≤ 5 * ρ / 4 →
            ((y_e k = -L_mod ∧ ‖projV4 k (dropCoord k y_e)‖ ≤ R_out) ∨ (‖projV4 k (dropCoord k y_e)‖ = R_out ∧ |y_e k| ≤ L_mod)) →
            ψ_ch.symm y_e ∈ U_fwd := fun y_e hu_e hcond => by
          let y_0 : Euc5 := insertCoord k (projV4 k (dropCoord k y_e), y_e k)
          have hy0_B : y_0 ∈ B_fwd := ⟨by dsimp [y_0]; rw [dropCoord_insertCoord, projU4_projV4], by
            dsimp [y_0]; rw [dropCoord_insertCoord, insertCoord_apply_same, projV4_projV4]; exact hcond⟩
          have hth : y_e ∈ Metric.thickening ε_f B_fwd := by
            rw [Metric.mem_thickening_iff]; refine ⟨y_0, hy0_B, ?_⟩
            rw [dist_eq_norm]
            have hdiff : y_e - y_0 = insertCoord k (projU4 k (dropCoord k y_e), 0) := by
              ext i; by_cases hik : i = k
              · rw [hik]
                change y_e k - insertCoord k (projV4 k (dropCoord k y_e), y_e k) k = insertCoord k (projU4 k (dropCoord k y_e), 0) k
                rw [insertCoord_apply_same, insertCoord_apply_same, sub_self]
              · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
                change y_e (k.succAbove j) - insertCoord k (projV4 k (dropCoord k y_e), y_e k) (k.succAbove j) =
                  insertCoord k (projU4 k (dropCoord k y_e), 0) (k.succAbove j)
                rw [insertCoord_apply_succAbove, insertCoord_apply_succAbove]
                have hadd := congrArg (fun v : Euc4 => v j) (projU4_add_projV4 k (dropCoord k y_e))
                change projU4 k (dropCoord k y_e) j + projV4 k (dropCoord k y_e) j = y_e (k.succAbove j) at hadd
                linarith only [hadd]
            rw [hdiff]
            have h1 : ‖insertCoord k (projU4 k (dropCoord k y_e), 0)‖ ≤ 5 * ρ / 4 :=
              (norm_insertCoord_le k _ 0).trans (by rw [abs_zero, add_zero]; exact hu_e)
            have h2 : ρ ≤ ε_f / 2 := hρ_ef
            linarith only [h1, h2, hεf_pos, hρ_pos]
          exact (hεf_sub hth).2
        rcases hy₁_face with hv_eq | hk_eq
        · obtain ⟨t_e, hte_nn, hte_W₀, y_e, _, hye_eq, hu_e, hcond⟩ := hlat.1 y₁ hy₁_B.1 hv_eq hy₁_B.2.2
          exact ⟨t_e, hte_nn, hte_W₀, y_e, hmem_Ufwd y_e hu_e hcond, hye_eq⟩
        · have hu1 : ‖projU4 k (dropCoord k y₁)‖ ≤ 5 * ρ / 4 := by
            have h1 : cancelUSq k y₁ = ‖projU4 k (dropCoord k y₁)‖ ^ 2 := by simpa [insertCoord_dropCoord] using cancelUSq_insertCoord k (dropCoord k y₁) (y₁ k)
            nlinarith only [h1, hy₁_B.1, norm_nonneg (projU4 k (dropCoord k y₁)), hρ_pos]
          have hv1 : ‖projV4 k (dropCoord k y₁)‖ ≤ R_out := by
            have h1 : cancelVSq k y₁ = ‖projV4 k (dropCoord k y₁)‖ ^ 2 := by simpa [insertCoord_dropCoord] using cancelVSq_insertCoord k (dropCoord k y₁) (y₁ k)
            nlinarith only [h1, hy₁_B.2.1, norm_nonneg (projV4 k (dropCoord k y₁)), hρ_pos, hρ_lt_Rout]
          exact ⟨0, le_rfl, fun s hs => by have : s = 0 := le_antisymm hs.2 hs.1; subst this; rw [hΦc0]; exact hψ_W₀ (ψ_ch.map_target (hBmod_sub hy₁_B)),
            y₁, hmem_Ufwd y₁ hu1 (Or.inl ⟨hk_eq, hv1⟩), hΦc0 _⟩
      obtain ⟨T_u, hTu_pos, hTu_stay, hTu_Fb⟩ := hUfwd_tr ρ hρ_pos hρ_fwd (ψ_ch.symm y_e) hye_U
      have hΦc_eq_str : ∀ s ∈ Set.Icc (0 : ℝ) T_u, Φ_cancel s (ψ_ch.symm y_e) = D.Φ_str s (ψ_ch.symm y_e) :=
        flow_eq_of_avoid_Ioo_5d (fun x hxW hxK => by rw [hXc_cut_eq x hxW, hXcancel_out x hxK, D.hXstrcut_eq x hxW])
          hΦc0 hΦc_add D.hΦs_sm.continuous hΦc_sm.continuous D.hΦs_curve hΦc_curve
          hTu_pos.le le_rfl hTu_pos.le (D.hΦs0 _) fun s hs => by
          have h := hTu_stay s ⟨hs.1.le, hs.2.le⟩
          exact ⟨h.1, by rw [hKbox_eq]; exact h.2⟩
      refine ⟨t₁ + t_1e + T_u, by linarith only [ht1_nn, ht1e_nn, hTu_pos], fun s hs => ?_, ?_⟩
      · by_cases c1 : s ≤ t₁
        · exact hKmod_W₀ (ht1_stay s ⟨hs.1, c1⟩)
        · by_cases c2 : s ≤ t₁ + t_1e
          · rw [show s = (s - t₁) + t₁ by ring, ← hΦc_add, hy₁_eq]; exact ht1e_W₀ (s - t₁) ⟨by linarith only [c1], by linarith only [c2]⟩
          · rw [show s = (s - (t₁ + t_1e)) + (t_1e + t₁) by ring, ← hΦc_add, ← hΦc_add, hy₁_eq, hye_eq,
              hΦc_eq_str (s - (t₁ + t_1e)) ⟨by linarith only [c2], by linarith only [hs.2]⟩]
            exact (hTu_stay (s - (t₁ + t_1e)) ⟨by linarith only [c2], by linarith only [hs.2]⟩).1
      · rw [show t₁ + t_1e + T_u = T_u + (t_1e + t₁) by ring, ← hΦc_add, ← hΦc_add, hy₁_eq, hye_eq,
          hΦc_eq_str T_u ⟨hTu_pos.le, le_rfl⟩]
        exact hTu_Fb
    -- Backward transit from `ψ_ch.symm y₀`:
    obtain ⟨t_b, htb_pos, htb_W₀, htb_Fa⟩ : ∃ t_b > 0, (∀ s ∈ Set.Icc (-t_b) (0 : ℝ), Φ_cancel s (ψ_ch.symm y₀) ∈ W₀) ∧ F (Φ_cancel (-t_b) (ψ_ch.symm y₀)) < a := by
      obtain ⟨t_0e, ht0e_np, ht0e_W₀, y_e, hye_U, hye_eq⟩ : ∃ t_0e ≤ 0,
          (∀ s ∈ Set.Icc t_0e (0 : ℝ), Φ_cancel s (ψ_ch.symm y_in) ∈ W₀) ∧
          ∃ y_e : Euc5, ψ_ch.symm y_e ∈ U_bwd ∧ Φ_cancel t_0e (ψ_ch.symm y_in) = ψ_ch.symm y_e := by
        have hmem_Ubwd : ∀ y_e : Euc5, ‖projV4 k (dropCoord k y_e)‖ ≤ 5 * ρ / 4 →
            ((y_e k = L_mod ∧ ‖projU4 k (dropCoord k y_e)‖ ≤ R_out) ∨ (‖projU4 k (dropCoord k y_e)‖ = R_out ∧ |y_e k| ≤ L_mod)) →
            ψ_ch.symm y_e ∈ U_bwd := fun y_e hv_e hcond => by
          let y_0 : Euc5 := insertCoord k (projU4 k (dropCoord k y_e), y_e k)
          have hy0_B : y_0 ∈ B_bwd := ⟨by dsimp [y_0]; rw [dropCoord_insertCoord, projV4_projU4], by
            dsimp [y_0]; rw [dropCoord_insertCoord, insertCoord_apply_same, projU4_projU4]; exact hcond⟩
          have hth : y_e ∈ Metric.thickening ε_b B_bwd := by
            rw [Metric.mem_thickening_iff]; refine ⟨y_0, hy0_B, ?_⟩
            rw [dist_eq_norm]
            have hdiff : y_e - y_0 = insertCoord k (projV4 k (dropCoord k y_e), 0) := by
              ext i; by_cases hik : i = k
              · rw [hik]
                change y_e k - insertCoord k (projU4 k (dropCoord k y_e), y_e k) k = insertCoord k (projV4 k (dropCoord k y_e), 0) k
                rw [insertCoord_apply_same, insertCoord_apply_same, sub_self]
              · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
                change y_e (k.succAbove j) - insertCoord k (projU4 k (dropCoord k y_e), y_e k) (k.succAbove j) =
                  insertCoord k (projV4 k (dropCoord k y_e), 0) (k.succAbove j)
                rw [insertCoord_apply_succAbove, insertCoord_apply_succAbove]
                have hadd := congrArg (fun v : Euc4 => v j) (projU4_add_projV4 k (dropCoord k y_e))
                change projU4 k (dropCoord k y_e) j + projV4 k (dropCoord k y_e) j = y_e (k.succAbove j) at hadd
                linarith only [hadd]
            rw [hdiff]
            have h1 : ‖insertCoord k (projV4 k (dropCoord k y_e), 0)‖ ≤ 5 * ρ / 4 :=
              (norm_insertCoord_le k _ 0).trans (by rw [abs_zero, add_zero]; exact hv_e)
            have h2 : ρ ≤ ε_b / 2 := hρ_eb
            linarith only [h1, h2, hεb_pos, hρ_pos]
          exact (hεb_sub hth).2
        rcases hyin_face with hu_eq | hk_eq
        · obtain ⟨t_e, hte_np, hte_W₀, y_e, _, hye_eq, hv_e, hcond⟩ := hlat.2 y_in hu_eq hyin_B.2.1 hyin_B.2.2
          exact ⟨t_e, hte_np, hte_W₀, y_e, hmem_Ubwd y_e hv_e hcond, hye_eq⟩
        · have hv1 : ‖projV4 k (dropCoord k y_in)‖ ≤ 5 * ρ / 4 := by
            have h1 : cancelVSq k y_in = ‖projV4 k (dropCoord k y_in)‖ ^ 2 := by simpa [insertCoord_dropCoord] using cancelVSq_insertCoord k (dropCoord k y_in) (y_in k)
            nlinarith only [h1, hyin_B.2.1, norm_nonneg (projV4 k (dropCoord k y_in)), hρ_pos]
          have hu1 : ‖projU4 k (dropCoord k y_in)‖ ≤ R_out := by
            have h1 : cancelUSq k y_in = ‖projU4 k (dropCoord k y_in)‖ ^ 2 := by simpa [insertCoord_dropCoord] using cancelUSq_insertCoord k (dropCoord k y_in) (y_in k)
            nlinarith only [h1, hyin_B.1, norm_nonneg (projU4 k (dropCoord k y_in)), hρ_pos, hρ_lt_Rout]
          exact ⟨0, le_rfl, fun s hs => by have : s = 0 := le_antisymm hs.2 hs.1; subst this; rw [hΦc0]; exact hψ_W₀ (ψ_ch.map_target (hBmod_sub hyin_B)),
            y_in, hmem_Ubwd y_in hv1 (Or.inl ⟨hk_eq, hu1⟩), hΦc0 _⟩
      obtain ⟨T_u, hTu_pos, hTu_stay, hTu_Fa⟩ := hUbwd_tr ρ hρ_pos hρ_bwd (ψ_ch.symm y_e) hye_U
      have hΦc_eq_str : ∀ s ∈ Set.Icc (-T_u) (0 : ℝ), Φ_cancel s (ψ_ch.symm y_e) = D.Φ_str s (ψ_ch.symm y_e) :=
        flow_eq_of_avoid_Ioo_5d (fun x hxW hxK => by rw [hXc_cut_eq x hxW, hXcancel_out x hxK, D.hXstrcut_eq x hxW])
          hΦc0 hΦc_add D.hΦs_sm.continuous hΦc_sm.continuous D.hΦs_curve hΦc_curve
          (by linarith only [hTu_pos]) (by linarith only [hTu_pos]) le_rfl (D.hΦs0 _) fun s hs => by
          have h := hTu_stay s ⟨hs.1.le, hs.2.le⟩
          exact ⟨h.1, by rw [hKbox_eq]; exact h.2⟩
      refine ⟨-t₀ + (-t_0e) + T_u, by linarith only [ht0_np, ht0e_np, hTu_pos], fun s hs => ?_, ?_⟩
      · by_cases c1 : t₀ ≤ s
        · exact hKmod_W₀ (ht0_stay s ⟨c1, hs.2⟩)
        · by_cases c2 : t₀ + t_0e ≤ s
          · rw [show s = (s - t₀) + t₀ by ring, ← hΦc_add, hyin_eq]; exact ht0e_W₀ (s - t₀) ⟨by linarith only [c2], by linarith only [c1]⟩
          · rw [show s = (s - (t₀ + t_0e)) + (t_0e + t₀) by ring, ← hΦc_add, ← hΦc_add, hyin_eq, hye_eq,
              hΦc_eq_str (s - (t₀ + t_0e)) ⟨by linarith only [hs.1], by linarith only [c2]⟩]
            exact (hTu_stay (s - (t₀ + t_0e)) ⟨by linarith only [hs.1], by linarith only [c2]⟩).1
      · rw [show -(-t₀ + -t_0e + T_u) = (-T_u) + (t_0e + t₀) by ring, ← hΦc_add, ← hΦc_add, hyin_eq, hye_eq,
          hΦc_eq_str (-T_u) ⟨le_rfl, by linarith only [hTu_pos]⟩]
        exact hTu_Fa
    refine ⟨-t_b, t_f, by linarith only [htb_pos], htf_pos, htb_Fa, htf_Fb, fun s hs => ?_⟩
    rcases le_total s 0 with hle | hge
    · exact htb_W₀ s ⟨hs.1, hle⟩
    · exact htf_W₀ s ⟨hge, hs.2⟩
  -- Step 8: Reconstruct zero-free cobordism height `F_new` via `exists_cancel_height_from_transiting_5d`!
  have hXcancel_pos : ∀ x ∈ W₀, x ∉ K_box → 0 < X_cancel.lieDeriv F x := by
    intro x hxW hxnot
    have hlie_eq : X_cancel.lieDeriv F x = D.X_str.lieDeriv F x := by
      let e := chartAt Euc5 x
      have he_ma := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) x
      have hsrc := mem_chart_source Euc5 x
      rw [lieDeriv_chart_src X_cancel hF he_ma hsrc, lieDeriv_chart_src D.X_str hF he_ma hsrc]
      congr 1; dsimp only [chartVec]; rw [e.left_inv hsrc, hXcancel_out x hxnot]
    rw [hlie_eq]
    have hnep : x ≠ p := fun hp => hxnot (by
      subst hp; rw [hKbox_eq]; refine ⟨EuclideanSpace.single k (-1 : ℝ), ⟨?_, ?_, ?_⟩, hp_ch⟩
      · have : cancelUSq k (EuclideanSpace.single k (-1 : ℝ)) = 0 := by
          unfold cancelUSq; refine Finset.sum_eq_zero fun i hi => ?_
          have hlt : i.1 < k.1 := (Finset.mem_filter.mp hi).2
          simp [euc5_single_apply, Fin.ne_of_lt hlt]
        rw [this]; positivity
      · have : cancelVSq k (EuclideanSpace.single k (-1 : ℝ)) = 0 := by
          unfold cancelVSq; refine Finset.sum_eq_zero fun i hi => ?_
          have hgt : k.1 < i.1 := (Finset.mem_filter.mp hi).2
          simp [euc5_single_apply, (Fin.ne_of_lt hgt).symm]
        rw [this]; positivity
      · simp only [euc5_single_apply, ↓reduceIte, abs_neg, abs_one]; linarith only [hδbox_pos])
    have hneq : x ≠ q := fun hq => hxnot (by
      subst hq; rw [hKbox_eq]; refine ⟨EuclideanSpace.single k (1 : ℝ), ⟨?_, ?_, ?_⟩, hq_ch⟩
      · have : cancelUSq k (EuclideanSpace.single k (1 : ℝ)) = 0 := by
          unfold cancelUSq; refine Finset.sum_eq_zero fun i hi => ?_
          have hlt : i.1 < k.1 := (Finset.mem_filter.mp hi).2
          simp [euc5_single_apply, Fin.ne_of_lt hlt]
        rw [this]; positivity
      · have : cancelVSq k (EuclideanSpace.single k (1 : ℝ)) = 0 := by
          unfold cancelVSq; refine Finset.sum_eq_zero fun i hi => ?_
          have hgt : k.1 < i.1 := (Finset.mem_filter.mp hi).2
          simp [euc5_single_apply, (Fin.ne_of_lt hgt).symm]
        rw [this]; positivity
      · simp only [euc5_single_apply, ↓reduceIte, abs_one]; linarith only [hδbox_pos])
    exact D.hXstr_pos x (hX_pos x hxW hnep hneq)
  obtain ⟨F_new, K_sat, hFnew_sm, hKsat_cpt, hKsat_W₀, hKsat_ht, hFnew_out, hFnew_pos⟩ :=
    exists_cancel_height_from_transiting_5d hF hη_pos hba_4η hW₀_open hKbox_cpt hKmod_cpt
      hKbox_int hKmod_W₀ hKmod_ht hXc_cut_eq hXcancel_pos hΦc0 hΦc_sm.continuous hΦc_curve hKmod_transit
  let K_supp : Set M := K_sat ∪ D.K_str ∪ K_box
  have hKsupp_cpt : IsCompact K_supp := (hKsat_cpt.union D.hKstr_cpt).union hKbox_cpt
  have hKstr_W₀ : D.K_str ⊆ W₀ := D.hKstr_ball.trans (Set.image_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [hrq]))) |>.trans hφq_W₀)
  have hKsupp_W₀ : K_supp ⊆ W₀ := Set.union_subset (Set.union_subset hKsat_W₀ hKstr_W₀) (hKbox_src.trans hψ_W₀)
  have hKsupp_ab : K_supp ⊆ {x : M | a < F x ∧ F x < b} := by
    rintro x ((hx | hx) | hx)
    · have h := hKsat_ht hx; exact ⟨by linarith only [h.1, hη_pos], by linarith only [h.2, hη_pos]⟩
    · rcases D.hKstr_ball hx with ⟨y, hy, rfl⟩
      have hcb : y ∈ Metric.closedBall (0 : Euc5) r_q := Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [hrq]) hy)
      simp only [Set.mem_setOf_eq]
      rw [hφq_F y hcb]
      have hbn : ‖y‖ < r_q / 2 := by rwa [Metric.mem_ball, dist_zero_right] at hy
      have hmq_abs : |morseQuad (k.1 + 1) 5 y| ≤ ‖y‖ ^ 2 := by
        rw [morseQuad_eq_sum_ite]; rw [EuclideanSpace.norm_sq_eq]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [Real.norm_eq_abs, sq_abs]; split_ifs <;> simp [abs_sq]
      have hmq_lt : |morseQuad (k.1 + 1) 5 y| < r_q ^ 2 := by nlinarith only [hmq_abs, hbn, norm_nonneg y, hrq]
      rw [abs_lt] at hmq_lt
      exact ⟨by nlinarith only [hmq_lt.1, hFpq_lt, hFa_p, hrp], by linarith only [hmq_lt.2, hFq_b]⟩
    · have h := hKmod_ht x (interior_subset (hKbox_int hx))
      exact ⟨by linarith only [h.1, hη_pos], by linarith only [h.2, hη_pos]⟩
  have hFnew_out' : ∀ x ∉ K_supp, F_new x = F x := fun x hx => hFnew_out x fun h => hx (Or.inl (Or.inl h))
  have hXnew_out' : ∀ x ∉ K_supp, X_cancel.toFun x = X.toFun x := fun x hx => by
    rw [hXcancel_out x (fun h => hx (Or.inr h)), D.hXstr_out x (fun h => hx (Or.inl (Or.inr h)))]
  have hlie_out : ∀ x ∉ K_supp, X_cancel.lieDeriv F_new x = X.lieDeriv F x := fun x hx => by
    let e := chartAt Euc5 x
    have he_ma := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) x
    have hsrc := mem_chart_source Euc5 x
    rw [lieDeriv_chart_src X_cancel hFnew_sm he_ma hsrc, lieDeriv_chart_src X hF he_ma hsrc]
    have hO : IsOpen (e.target ∩ e.symm ⁻¹' K_suppᶜ) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target hKsupp_cpt.isClosed.isOpen_compl
    have hev : (F_new ∘ e.symm) =ᶠ[𝓝 (e x)] (F ∘ e.symm) :=
      Filter.eventually_of_mem (hO.mem_nhds ⟨e.map_source hsrc, by change e.symm (e x) ∉ K_supp; rw [e.left_inv hsrc]; exact hx⟩)
        fun y hy => hFnew_out' (e.symm y) hy.2
    rw [hev.fderiv_eq]; congr 1; dsimp only [chartVec]; rw [e.left_inv hsrc, hXnew_out' x hx]
  have hnot_crit_W₀ : ∀ x ∈ W₀, ¬ IsCriticalPt 5 F_new x := fun x hx hcrit => by
    have hpos := hFnew_pos x hx
    unfold SmoothVectorField.lieDeriv mfderivReal at hpos
    rw [show mfderiv (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) F_new x = 0 from hcrit] at hpos
    simp at hpos
  refine ⟨F_new, X_cancel, K_supp, hFnew_sm, hKsupp_cpt, hKsupp_W₀, hKsupp_ab,
    hFnew_out', hXnew_out', hFnew_pos, hnot_crit_W₀, hlie_out, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxK : x ∈ K_supp
    · exact (hFnew_pos x (hKsupp_W₀ hxK)).le
    · rw [hlie_out x hxK]; exact hx
  · intro x hiff
    by_cases hxW : x ∈ W₀
    · exact ⟨fun _ => hnot_crit_W₀ x hxW, fun _ => hFnew_pos x hxW⟩
    · have hxK : x ∉ K_supp := fun h => hxW (hKsupp_W₀ h)
      have hev : F_new =ᶠ[𝓝 x] F :=
        Filter.eventually_of_mem (hKsupp_cpt.isClosed.isOpen_compl.mem_nhds hxK) fun z hz => hFnew_out' z hz
      have hcrit_iff : IsCriticalPt 5 F_new x ↔ IsCriticalPt 5 F x := isCriticalPt_congr_of_eventuallyEq hev
      rw [hlie_out x hxK, hcrit_iff]; exact hiff x
  · intro hMorse x _ hcrit
    have hxW : x ∉ W₀ := fun h => hnot_crit_W₀ x h hcrit
    have hxK : x ∉ K_supp := fun h => hxW (hKsupp_W₀ h)
    have hev : F_new =ᶠ[𝓝 x] F :=
      Filter.eventually_of_mem (hKsupp_cpt.isClosed.isOpen_compl.mem_nhds hxK) fun z hz => hFnew_out' z hz
    exact (isNondegenerateCrit_congr_of_eventuallyEq hev).mpr
      (hMorse x (Set.mem_univ x) ((isCriticalPt_congr_of_eventuallyEq hev).mp hcrit))
  · refine ⟨D.K_str ∪ K_box, D.hKstr_cpt.union hKbox_cpt,
      Set.union_subset (D.hKstr_ball.trans (Set.image_mono ?_ |>.trans hφq_V))
        (hKbox_src.trans hψ_V), ?_, ?_⟩
    · exact Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [hrq]))
    · change D.K_str ∪ K_box ⊆ K_sat ∪ D.K_str ∪ K_box
      exact Set.union_subset (fun x hx => Or.inl (Or.inr hx)) (fun x hx => Or.inr hx)
    · intro x hx
      rw [hXcancel_out x (fun h => hx (Or.inr h)), D.hXstr_out x (fun h => hx (Or.inl h))]


end Poincare4DModern.Outer
