import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_CancelLocalPart4D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_CancelLocalPart4E

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR20 Step 1 — Local & Simultaneous 5D Milnor Handle Cancellation (`Part 4B`)

Exports the complete local and simultaneous Milnor `(k, k + 1)` handle cancellation theorems on any
smooth 5-manifold `M` for ALL indices `k : Fin 5` (including `k = 0`), building on:
- `BKKPR20_Step1_CancelLocalPart123`: Time-dependent ODE flows, positive-scale reparametrization,
  and 4-band straightening trace theorems (`trace_backward_Ws_q_5d`, `trace_forward_Kstr_to_tau0_5d`).
- `BKKPR20_Step1_CancelLocalPart4A` & `BKKPR20_Step1_CancelLocalPart4B`: Local model chart
  installation, transiting lemmas, spine disjointness, and connecting-section shrinking.
- This module: `exists_local_milnor_cancellation_5d`, `exists_local_milnor_cancellation_rotated_5d`,
  and `exists_simultaneous_milnor_cancellation_5d`.
-/

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace Classical

private abbrev Euc4 := Poincare4DModern.DiffTop.Euc 4
private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

section Part4LocalMilnorCancel

set_option maxHeartbeats 1200000 in
/-- **Local 5D Milnor First Cancellation Theorem (`exists_local_milnor_cancellation_5d`)**:
Given a `(k, k + 1)` Morse pair `(p, q)` (`k : Fin 5`, ALL indices `0..4`) in an open isolating
region `W₀`, connected by a unique transverse `Φ₀`-orbit `γ₀` leaving `p` along `+e_k` and entering
`q` along `+e_k`, with all non-connecting spheres `S^u(p) \ γ₀`, `S^u(q)` transiting forward to
`{b < F}` and `S^s(q) \ γ₀`, `S^s(p)` transiting backward to `{F < a}` inside `W₀`, produces globally
`C^∞` `(F_new, X_new)` agreeing with `(F, X)` outside a compact `K_supp ⊆ W₀ ∩ {a < F < b}` such
that `0 < X_new.lieDeriv F_new` (hence ZERO critical points!) on ALL of `W₀`! -/
theorem exists_local_milnor_cancellation_5d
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
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ t (φ_p.symm y) ∈ W₀) ∧ F (Φ₀ (-T) (φ_p.symm y)) < a) :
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
      (IsMorse 5 F → IsMorse 5 F_new) := by
  classical
  let I : CancelLocalInput5D M := ⟨F, hF, X, X_cut₀, W₀, K_cut₀, hW₀_open, hKcut₀_cpt, hXcut₀_eq, hXcut₀_van, Φ₀, hΦ₀0, hΦ₀_add, hΦ₀_sm, hΦ₀_curve, k, p, q, a, b, r_p, r_q, s_p, s_q, T₀, hrp, hrq, hsp, hsp_lt, hsq, hsq_lt, hT₀, hFa_p, hFpq_lt, hFq_b, hX_nn, hX_pos, φ_p, φ_q, hφp_ma, hφq_ma, hcb_p, hcb_q, hp_zero, hq_zero, hφp_W₀, hφq_W₀, hφpq_disj, hφp_F, hφq_F, hφp_X, hφq_X, hγ₀_W₀, hγ₀_end, hγ₀_pos, htrans, hSu_p_transit, hSu_q_transit, hSs_q_transit, hSs_p_transit⟩
  obtain ⟨S⟩ := build_cancelLocalSetup_5d I
  have hCfwd_tr := cancelLocalSetup_cfwd_transit_5d I S
  have hCbwd_tr := cancelLocalSetup_cbwd_transit_5d I S
  dsimp only [I] at S hCfwd_tr hCbwd_tr
  rcases S with ⟨s_p', s_q', T₀', hsp'_pos, hsq'_pos, hsp'_lt, hsq'_lt, hT₀'_pos, D, B, ψ_ch, R_ch, δ_x, hRch_pos, hδx_pos, hδx_lt, hψ_ma, hψ_tgt, hψ_W₀, hp_ch, hq_ch, hψ_P, hψ_Q, hψ_X, hXstr_nn, hU_uq_transit, hU_sp_transit, η, hη_pos, hba_4η, hFp_gt, hFq_lt, δ_hi, hδhi_pos, hδhi_le, hmobSP_hi, hmobSQ_hi, hγ₀'_str, hspine_le_Fq, hspine_ge_Fp, R_out, hRout_pos, hRout_lt_Rch, hRout_rp, hRout_rq, hRout_props, c_mob, δ_box, hcmob_pos, hcmob_sp, hcmob_sq, hcmob_R, hδbox_pos, hδbox_le_hi, hδbox_le_x, hmobSP_box, hmobSQ_box, hflow_ψ_mid, hBfwd_sub, hBbwd_sub, hBfwd_cpt, hBbwd_cpt, hCfwd_cpt, hCbwd_cpt⟩
  dsimp only at hCfwd_tr hCbwd_tr hψ_ma hψ_tgt hψ_W₀ hp_ch hq_ch hψ_P hψ_Q hψ_X hXstr_nn hRout_props hBfwd_sub hBbwd_sub hBfwd_cpt hBbwd_cpt hCfwd_cpt hCbwd_cpt hba_4η hFp_gt hFq_lt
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
    hFnew_out', hXnew_out', hFnew_pos, hnot_crit_W₀, hlie_out, ?_, ?_, ?_⟩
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

/-- **Rotated Local 5D Milnor Cancellation (`exists_local_milnor_cancellation_rotated_5d`)**:
Convenience wrapper around `exists_local_milnor_cancellation_5d` when the unique connecting orbit
`γ₀` leaves `p` along an arbitrary unit unstable direction `v_p` (`∀ i < k, v_p i = 0`) and enters
`q` along an arbitrary unit stable direction `v_q` (`∀ i > k, v_q i = 0`). Rotates `φ_p` and `φ_q`
via the Householder reflections `orthoAlignRay5 k v_p` and `orthoAlignRay5 k v_q` without modifying `X`! -/
theorem exists_local_milnor_cancellation_rotated_5d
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
    {v_p v_q : Euc5} (hvp_norm : ‖v_p‖ = 1) (hvq_norm : ‖v_q‖ = 1)
    (hvp_block : ∀ i : Fin 5, i.1 < k.1 → v_p i = 0)
    (hvq_block : ∀ i : Fin 5, k.1 < i.1 → v_q i = 0)
    (hγ₀_W₀ : ∀ t ∈ Set.Icc (0 : ℝ) T₀, Φ₀ t (φ_p.symm (s_p • v_p)) ∈ W₀)
    (hγ₀_end : Φ₀ T₀ (φ_p.symm (s_p • v_p)) = φ_q.symm (s_q • v_q))
    (hγ₀_pos : ∀ t ∈ Set.Icc (0 : ℝ) T₀, 0 < X.lieDeriv F (Φ₀ t (φ_p.symm (s_p • v_p))))
    (htrans : ∀ (P : Euc4 → Euc4) (τ : Euc4 → ℝ) (L_P : Euc4 ≃L[ℝ] Euc4) (r_P : ℝ),
      0 < r_P → P 0 = 0 → τ 0 = T₀ → HasFDerivAt P L_P.toContinuousLinearMap 0 →
      (∀ w ∈ Metric.ball (0 : Euc4) r_P,
        Φ₀ (τ w) (φ_p.symm ((orthoAlignRay5 k v_p).symm (insertCoord k (w, s_p)))) =
          φ_q.symm ((orthoAlignRay5 k v_q).symm (insertCoord k (P w, s_q)))) →
      ∀ w : Euc4, projU4 k w = 0 → projV4 k (L_P w) = 0 → w = 0)
    (hSu_p_transit : ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_p / 4),
      (∀ i : Fin 5, i.1 < k.1 → y i = 0) → y ≠ (3 * r_p / 4) • v_p →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ t (φ_p.symm y) ∈ W₀) ∧ b < F (Φ₀ T (φ_p.symm y)))
    (hSu_q_transit : ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q / 4),
      (∀ i : Fin 5, i.1 < k.1 + 1 → y i = 0) →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ t (φ_q.symm y) ∈ W₀) ∧ b < F (Φ₀ T (φ_q.symm y)))
    (hSs_q_transit : ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q / 4),
      (∀ i : Fin 5, k.1 < i.1 → y i = 0) → y ≠ (3 * r_q / 4) • v_q →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ t (φ_q.symm y) ∈ W₀) ∧ F (Φ₀ (-T) (φ_q.symm y)) < a)
    (hSs_p_transit : ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_p / 4),
      (∀ i : Fin 5, k.1 ≤ i.1 → y i = 0) →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ t (φ_p.symm y) ∈ W₀) ∧ F (Φ₀ (-T) (φ_p.symm y)) < a) :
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
      (IsMorse 5 F → IsMorse 5 F_new) := by
  let O_p := orthoAlignRay5 k v_p
  let O_q := orthoAlignRay5 k v_q
  obtain ⟨hOp_norm, hOp_vp, hOp_mq, hOp_mg⟩ := orthoAlignRay5_props k true hvp_norm (by simpa using hvp_block)
  obtain ⟨hOq_norm, hOq_vq, hOq_mq, hOq_mg⟩ := orthoAlignRay5_props k false hvq_norm (by simpa using hvq_block)
  change ∀ y : Euc5, morseQuad k.1 5 (O_p y) = morseQuad k.1 5 y at hOp_mq
  change ∀ y : Euc5, morseGrad2 k.1 (O_p y) = O_p (morseGrad2 k.1 y) at hOp_mg
  change ∀ y : Euc5, morseQuad (k.1 + 1) 5 (O_q y) = morseQuad (k.1 + 1) 5 y at hOq_mq
  change ∀ y : Euc5, morseGrad2 (k.1 + 1) (O_q y) = O_q (morseGrad2 (k.1 + 1) y) at hOq_mg
  have hOp_snorm : ∀ y, ‖O_p.symm y‖ = ‖y‖ := fun y => by rw [← hOp_norm (O_p.symm y), O_p.apply_symm_apply]
  have hOq_snorm : ∀ y, ‖O_q.symm y‖ = ‖y‖ := fun y => by rw [← hOq_norm (O_q.symm y), O_q.apply_symm_apply]
  let φ_p' := φ_p.trans O_p.toHomeomorph.toOpenPartialHomeomorph
  let φ_q' := φ_q.trans O_q.toHomeomorph.toOpenPartialHomeomorph
  obtain ⟨hφp'_ma, _, hφp'_tgt, _, hφp'_symm, hφp'_cv⟩ := compose_chart_cle_5d φ_p hφp_ma O_p
  obtain ⟨hφq'_ma, _, hφq'_tgt, _, hφq'_symm, hφq'_cv⟩ := compose_chart_cle_5d φ_q hφq_ma O_q
  have hcb_p' : Metric.closedBall (0 : Euc5) r_p ⊆ φ_p'.target := fun y hy => by
    rw [hφp'_tgt]; refine ⟨O_p.symm y, hcb_p ?_, O_p.apply_symm_apply y⟩
    rw [Metric.mem_closedBall, dist_zero_right, hOp_snorm]; rwa [Metric.mem_closedBall, dist_zero_right] at hy
  have hcb_q' : Metric.closedBall (0 : Euc5) r_q ⊆ φ_q'.target := fun y hy => by
    rw [hφq'_tgt]; refine ⟨O_q.symm y, hcb_q ?_, O_q.apply_symm_apply y⟩
    rw [Metric.mem_closedBall, dist_zero_right, hOq_snorm]; rwa [Metric.mem_closedBall, dist_zero_right] at hy
  have hφp'_img : φ_p'.symm '' Metric.closedBall (0 : Euc5) r_p = φ_p.symm '' Metric.closedBall (0 : Euc5) r_p := by
    ext z; constructor
    · rintro ⟨y, hy, rfl⟩; rw [hφp'_symm]
      exact ⟨O_p.symm y, by rw [Metric.mem_closedBall, dist_zero_right, hOp_snorm]; rwa [Metric.mem_closedBall, dist_zero_right] at hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨O_p y, by rw [Metric.mem_closedBall, dist_zero_right, hOp_norm]; rwa [Metric.mem_closedBall, dist_zero_right] at hy, ?_⟩
      rw [hφp'_symm, O_p.symm_apply_apply]
  have hφq'_img : φ_q'.symm '' Metric.closedBall (0 : Euc5) r_q = φ_q.symm '' Metric.closedBall (0 : Euc5) r_q := by
    ext z; constructor
    · rintro ⟨y, hy, rfl⟩; rw [hφq'_symm]
      exact ⟨O_q.symm y, by rw [Metric.mem_closedBall, dist_zero_right, hOq_snorm]; rwa [Metric.mem_closedBall, dist_zero_right] at hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨O_q y, by rw [Metric.mem_closedBall, dist_zero_right, hOq_norm]; rwa [Metric.mem_closedBall, dist_zero_right] at hy, ?_⟩
      rw [hφq'_symm, O_q.symm_apply_apply]
  have hOp_symm_ek : O_p.symm (EuclideanSpace.single k (1 : ℝ)) = v_p := by rw [← hOp_vp, O_p.symm_apply_apply]
  have hOq_symm_ek : O_q.symm (EuclideanSpace.single k (1 : ℝ)) = v_q := by rw [← hOq_vq, O_q.symm_apply_apply]
  have hins_sp : insertCoord k (0, s_p) = s_p • EuclideanSpace.single k (1 : ℝ) := by
    ext i
    by_cases hik : i = k
    · subst hik; simp [insertCoord_apply_same, euc5_single_apply]
    · simp [insertCoord_apply_ne k hik, euc5_single_apply, hik]
  have hins_sq : insertCoord k (0, s_q) = s_q • EuclideanSpace.single k (1 : ℝ) := by
    ext i
    by_cases hik : i = k
    · subst hik; simp [insertCoord_apply_same, euc5_single_apply]
    · simp [insertCoord_apply_ne k hik, euc5_single_apply, hik]
  have hγp_eq : φ_p'.symm (insertCoord k (0, s_p)) = φ_p.symm (s_p • v_p) := by
    rw [hφp'_symm, hins_sp, map_smul, hOp_symm_ek]
  have hγq_eq : φ_q'.symm (insertCoord k (0, s_q)) = φ_q.symm (s_q • v_q) := by
    rw [hφq'_symm, hins_sq, map_smul, hOq_symm_ek]
  -- Helper: `O_p` preserves `{∀ i < k, y i = 0}` and `O_q` preserves `{∀ i > k, y i = 0}` (via `morseGrad2` eigenspace!)
  have hOp_fix_lt : ∀ y : Euc5, (∀ i : Fin 5, i.1 < k.1 → y i = 0) → ∀ i : Fin 5, i.1 < k.1 → O_p.symm y i = 0 := by
    intro y hy i hi
    have h1 := hOp_mg (O_p.symm y)
    rw [O_p.apply_symm_apply] at h1
    have h2 : O_p (morseGrad2 k.1 (O_p.symm y)) = morseGrad2 k.1 y := h1.symm
    have h3 : morseGrad2 k.1 (O_p.symm y) = O_p.symm (morseGrad2 k.1 y) := by
      rw [← h2, O_p.symm_apply_apply]
    have hmg_y : morseGrad2 k.1 y = (2 : ℝ) • y := by
      ext j; dsimp [morseGrad2, morseGradVec]
      by_cases hj : j.1 < k.1
      · simp [hj, hy j hj]
      · simp [hj]
    rw [hmg_y, map_smul] at h3
    have hi_eq := congrArg (fun u : Euc5 => u i) h3
    dsimp [morseGrad2, morseGradVec] at hi_eq; simp only [hi, ↓reduceIte] at hi_eq
    linarith only [hi_eq]
  have hOp_fix_ge : ∀ y : Euc5, (∀ i : Fin 5, k.1 ≤ i.1 → y i = 0) → ∀ i : Fin 5, k.1 ≤ i.1 → O_p.symm y i = 0 := by
    intro y hy i hi
    have h1 := hOp_mg (O_p.symm y)
    rw [O_p.apply_symm_apply] at h1
    have h3 : morseGrad2 k.1 (O_p.symm y) = O_p.symm (morseGrad2 k.1 y) := by rw [h1, O_p.symm_apply_apply]
    have hmg_y : morseGrad2 k.1 y = (-2 : ℝ) • y := by
      ext j; dsimp [morseGrad2, morseGradVec]
      by_cases hj : j.1 < k.1
      · simp [hj]
      · simp [hj, hy j (not_lt.mp hj)]
    rw [hmg_y, map_smul] at h3
    have hi_eq := congrArg (fun u : Euc5 => u i) h3
    dsimp [morseGrad2, morseGradVec] at hi_eq; simp only [not_lt.mpr hi, ↓reduceIte] at hi_eq
    linarith only [hi_eq]
  have hOq_fix_gt : ∀ y : Euc5, (∀ i : Fin 5, k.1 < i.1 → y i = 0) → ∀ i : Fin 5, k.1 < i.1 → O_q.symm y i = 0 := by
    intro y hy i hi
    have h1 := hOq_mg (O_q.symm y)
    rw [O_q.apply_symm_apply] at h1
    have h3 : morseGrad2 (k.1 + 1) (O_q.symm y) = O_q.symm (morseGrad2 (k.1 + 1) y) := by rw [h1, O_q.symm_apply_apply]
    have hmg_y : morseGrad2 (k.1 + 1) y = (-2 : ℝ) • y := by
      ext j; dsimp [morseGrad2, morseGradVec]
      by_cases hj : j.1 < k.1 + 1
      · simp [hj]
      · simp [hj, hy j (by omega)]
    rw [hmg_y, map_smul] at h3
    have hi_eq := congrArg (fun u : Euc5 => u i) h3
    dsimp [morseGrad2, morseGradVec] at hi_eq; simp only [show ¬ (i.1 < k.1 + 1) by omega, ↓reduceIte] at hi_eq
    linarith only [hi_eq]
  have hOq_fix_le : ∀ y : Euc5, (∀ i : Fin 5, i.1 < k.1 + 1 → y i = 0) → ∀ i : Fin 5, i.1 < k.1 + 1 → O_q.symm y i = 0 := by
    intro y hy i hi
    have h1 := hOq_mg (O_q.symm y)
    rw [O_q.apply_symm_apply] at h1
    have h3 : morseGrad2 (k.1 + 1) (O_q.symm y) = O_q.symm (morseGrad2 (k.1 + 1) y) := by rw [h1, O_q.symm_apply_apply]
    have hmg_y : morseGrad2 (k.1 + 1) y = (2 : ℝ) • y := by
      ext j; dsimp [morseGrad2, morseGradVec]
      by_cases hj : j.1 < k.1 + 1
      · simp [hj, hy j hj]
      · simp [hj]
    rw [hmg_y, map_smul] at h3
    have hi_eq := congrArg (fun u : Euc5 => u i) h3
    dsimp [morseGrad2, morseGradVec] at hi_eq; simp only [hi, ↓reduceIte] at hi_eq
    linarith only [hi_eq]
  exact exists_local_milnor_cancellation_5d hF hW₀_open hKcut₀_cpt hXcut₀_eq hXcut₀_van
    hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve hrp hrq hsp hsp_lt hsq hsq_lt hT₀ hFa_p hFpq_lt hFq_b hX_nn hX_pos
    hφp'_ma hφq'_ma hcb_p' hcb_q' (by rw [hφp'_symm, map_zero, hp_zero]) (by rw [hφq'_symm, map_zero, hq_zero])
    (hφp'_img ▸ hφp_W₀) (hφq'_img ▸ hφq_W₀) (by rw [hφp'_img, hφq'_img]; exact hφpq_disj)
    (fun y hy => by rw [hφp'_symm, hφp_F (O_p.symm y) (by rw [Metric.mem_closedBall, dist_zero_right, hOp_snorm]; rwa [Metric.mem_closedBall, dist_zero_right] at hy), ← hOp_mq (O_p.symm y), O_p.apply_symm_apply])
    (fun y hy => by rw [hφq'_symm, hφq_F (O_q.symm y) (by rw [Metric.mem_closedBall, dist_zero_right, hOq_snorm]; rwa [Metric.mem_closedBall, dist_zero_right] at hy), ← hOq_mq (O_q.symm y), O_q.apply_symm_apply])
    (fun y hy => by
      have hcb1 : O_p.symm y ∈ Metric.closedBall (0 : Euc5) r_p := by rw [Metric.mem_closedBall, dist_zero_right, hOp_snorm]; rwa [Metric.mem_closedBall, dist_zero_right] at hy
      rw [hφp'_cv X y (hcb_p' hy), hφp_X _ hcb1, ← hOp_mg, O_p.apply_symm_apply])
    (fun y hy => by
      have hcb1 : O_q.symm y ∈ Metric.closedBall (0 : Euc5) r_q := by rw [Metric.mem_closedBall, dist_zero_right, hOq_snorm]; rwa [Metric.mem_closedBall, dist_zero_right] at hy
      rw [hφq'_cv X y (hcb_q' hy), hφq_X _ hcb1, ← hOq_mg, O_q.apply_symm_apply])
    (by rw [hγp_eq]; exact hγ₀_W₀) (by rw [hγp_eq, hγq_eq]; exact hγ₀_end) (by rw [hγp_eq]; exact hγ₀_pos)
    (fun P τ L_P r_P hrP hP0 hτ0 hPfd hPhit => htrans P τ L_P r_P hrP hP0 hτ0 hPfd fun w hw => by
      simpa [hφp'_symm, hφq'_symm] using hPhit w hw)
    (fun y hy hu hnot => by
      rw [hφp'_symm]
      refine hSu_p_transit (O_p.symm y) (by rw [Metric.mem_sphere, dist_zero_right, hOp_snorm]; rwa [Metric.mem_sphere, dist_zero_right] at hy)
        (hOp_fix_lt y fun i hi => by
          have := congrArg (fun w : Euc4 => w ⟨i.1, by omega⟩) hu
          have hp : projU4 k (dropCoord k y) ⟨i.1, by omega⟩ = y i := by
            rw [projU4_apply]; simp only [hi, ↓reduceIte]; rw [dropCoord_apply_coord]
            exact congrArg (fun idx : Fin 5 => y idx) (by
              rw [Fin.succAbove_of_castSucc_lt k ⟨i.1, by omega⟩ (by exact hi)]
              exact Fin.ext rfl)
          rwa [hp] at this)
        fun hEq => hnot ?_
      have hyEq : y = (3 * r_p / 4) • EuclideanSpace.single k (1 : ℝ) := by
        have := congrArg O_p hEq; rw [O_p.apply_symm_apply, map_smul, hOp_vp] at this; exact this
      rw [hyEq]; exact ⟨by ext j; simp [dropCoord_apply_coord, euc5_single_apply, k.succAbove_ne j], by simp [euc5_single_apply]; positivity⟩)
    (fun y hy hu hk => by
      rw [hφq'_symm]
      refine hSu_q_transit (O_q.symm y) (by rw [Metric.mem_sphere, dist_zero_right, hOq_snorm]; rwa [Metric.mem_sphere, dist_zero_right] at hy)
        (hOq_fix_le y fun i hi => by
          by_cases hik : i = k
          · exact hik ▸ hk
          · have hilt : i.1 < k.1 := by have := Fin.val_ne_of_ne hik; omega
            have := congrArg (fun w : Euc4 => w ⟨i.1, by omega⟩) hu
            have hp : projU4 k (dropCoord k y) ⟨i.1, by omega⟩ = y i := by
              rw [projU4_apply]; simp only [hilt, ↓reduceIte]; rw [dropCoord_apply_coord]
              exact congrArg (fun idx : Fin 5 => y idx) (by
                rw [Fin.succAbove_of_castSucc_lt k ⟨i.1, by omega⟩ (by exact hilt)]
                exact Fin.ext rfl)
            rwa [hp] at this))
    (fun y hy hv hnot => by
      rw [hφq'_symm]
      refine hSs_q_transit (O_q.symm y) (by rw [Metric.mem_sphere, dist_zero_right, hOq_snorm]; rwa [Metric.mem_sphere, dist_zero_right] at hy)
        (hOq_fix_gt y fun i hi => by
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Fin.ne_of_lt hi).symm
          have hge : k.1 ≤ j.1 := by
            by_contra hlt; push Not at hlt
            have : (k.succAbove j).1 = j.1 := by rw [Fin.succAbove_of_castSucc_lt k j (by exact hlt)]; rfl
            omega
          have := congrArg (fun w : Euc4 => w j) hv
          have hp : projV4 k (dropCoord k y) j = y (k.succAbove j) := by rw [projV4_apply, if_neg (not_lt.mpr hge)]; rfl
          rwa [hp] at this)
        fun hEq => hnot ?_
      have hyEq : y = (3 * r_q / 4) • EuclideanSpace.single k (1 : ℝ) := by
        have := congrArg O_q hEq; rw [O_q.apply_symm_apply, map_smul, hOq_vq] at this; exact this
      rw [hyEq]; exact ⟨by ext j; simp [dropCoord_apply_coord, euc5_single_apply, k.succAbove_ne j], by simp [euc5_single_apply]; positivity⟩)
    (fun y hy hv hk => by
      rw [hφp'_symm]
      refine hSs_p_transit (O_p.symm y) (by rw [Metric.mem_sphere, dist_zero_right, hOp_snorm]; rwa [Metric.mem_sphere, dist_zero_right] at hy)
        (hOp_fix_ge y fun i hi => by
          by_cases hik : i = k
          · exact hik ▸ hk
          · have higt : k.1 < i.1 := by have := Fin.val_ne_of_ne hik; omega
            obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
            have hge : k.1 ≤ j.1 := by
              by_contra hlt; push Not at hlt
              have : (k.succAbove j).1 = j.1 := by rw [Fin.succAbove_of_castSucc_lt k j (by exact hlt)]; rfl
              omega
            have := congrArg (fun w : Euc4 => w j) hv
            have hp : projV4 k (dropCoord k y) j = y (k.succAbove j) := by rw [projV4_apply, if_neg (not_lt.mpr hge)]; rfl
            rwa [hp] at this))

end Part4LocalMilnorCancel

/-! ## Part 5 — Simultaneous Locally Finite 5D Milnor Cancellation (`exists_simultaneous_milnor_cancellation_5d`) -/

section Part5SimultaneousMilnorCancel

/-- **Simultaneous Locally Finite 5D Milnor Cancellation (`exists_simultaneous_milnor_cancellation_5d`)**:
Given ANY pairwise-disjoint locally finite family of open isolating neighborhoods `W₀ i` (`i : ι`)
each containing a transverse `(k i, k i + 1)` Morse pair `(p i, q i)` satisfying the hypotheses of
`exists_local_milnor_cancellation_5d`, simultaneously cancels ALL pairs across `ι`, returning globally
`C^∞` `(F_new, X_new)` agreeing with `(F, X)` outside `⋃ i, K_supp i` (`K_supp i ⊆ W₀ i ∩ {a i < F < b i}`),
with `0 < X_new.lieDeriv F_new` and `¬ IsCriticalPt 5 F_new` on ALL of `⋃ i, W₀ i`! -/
theorem exists_simultaneous_milnor_cancellation_5d
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X : SmoothVectorField 5 M}
    (hX_nn : ∀ x : M, 0 ≤ X.lieDeriv F x)
    (hX_pos_global : ∀ x : M, 0 < X.lieDeriv F x ↔ ¬ IsCriticalPt 5 F x)
    (W₀ K_cut₀ : ι → Set M) (hW₀_open : ∀ i, IsOpen (W₀ i)) (hKcut₀_cpt : ∀ i, IsCompact (K_cut₀ i))
    (hW₀_pw : Pairwise (Disjoint on W₀))
    (hW₀_lf : LocallyFinite W₀)
    (X_cut₀ : ι → SmoothVectorField 5 M)
    (hXcut₀_eq : ∀ i, ∀ x ∈ W₀ i, (X_cut₀ i).toFun x = X.toFun x)
    (hXcut₀_van : ∀ i, ∀ x ∉ K_cut₀ i, (X_cut₀ i).toFun x = 0)
    (Φ₀ : ι → ℝ → M → M)
    (hΦ₀0 : ∀ i x, Φ₀ i 0 x = x)
    (hΦ₀_add : ∀ i s t x, Φ₀ i s (Φ₀ i t x) = Φ₀ i (s + t) x)
    (hΦ₀_sm : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry (Φ₀ i)))
    (hΦ₀_curve : ∀ i x, (X_cut₀ i).IsIntegralCurve (fun t => Φ₀ i t x) Set.univ)
    (k : ι → Fin 5) (p q : ι → M) (a b r_p r_q s_p s_q T₀ : ι → ℝ)
    (hrp : ∀ i, 0 < r_p i) (hrq : ∀ i, 0 < r_q i)
    (hsp : ∀ i, 0 < s_p i) (hsp_lt : ∀ i, s_p i < r_p i / 4)
    (hsq : ∀ i, 0 < s_q i) (hsq_lt : ∀ i, s_q i < r_q i / 5)
    (hT₀ : ∀ i, 0 < T₀ i)
    (hFa_p : ∀ i, a i < F (p i) - (r_p i) ^ 2)
    (hFpq_lt : ∀ i, F (p i) + (r_p i) ^ 2 < F (q i) - (r_q i) ^ 2)
    (hFq_b : ∀ i, F (q i) + (r_q i) ^ 2 < b i)
    (hX_pos_loc : ∀ i, ∀ x ∈ W₀ i, x ≠ p i → x ≠ q i → 0 < X.lieDeriv F x)
    (φ_p φ_q : ι → OpenPartialHomeomorph M Euc5)
    (hφp_ma : ∀ i, φ_p i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hφq_ma : ∀ i, φ_q i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hcb_p : ∀ i, Metric.closedBall (0 : Euc5) (r_p i) ⊆ (φ_p i).target)
    (hcb_q : ∀ i, Metric.closedBall (0 : Euc5) (r_q i) ⊆ (φ_q i).target)
    (hp_zero : ∀ i, (φ_p i).symm 0 = p i) (hq_zero : ∀ i, (φ_q i).symm 0 = q i)
    (hφp_W₀ : ∀ i, (φ_p i).symm '' Metric.closedBall (0 : Euc5) (r_p i) ⊆ W₀ i)
    (hφq_W₀ : ∀ i, (φ_q i).symm '' Metric.closedBall (0 : Euc5) (r_q i) ⊆ W₀ i)
    (hφpq_disj : ∀ i, Disjoint ((φ_p i).symm '' Metric.closedBall (0 : Euc5) (r_p i))
      ((φ_q i).symm '' Metric.closedBall (0 : Euc5) (r_q i)))
    (hφp_F : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_p i), F ((φ_p i).symm y) = F (p i) + morseQuad (k i).1 5 y)
    (hφq_F : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_q i), F ((φ_q i).symm y) = F (q i) + morseQuad ((k i).1 + 1) 5 y)
    (hφp_X : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_p i), chartVec (φ_p i) X.toFun y = morseGrad2 (k i).1 y)
    (hφq_X : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_q i), chartVec (φ_q i) X.toFun y = morseGrad2 ((k i).1 + 1) y)
    (hγ₀_W₀ : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) (T₀ i), Φ₀ i t ((φ_p i).symm (insertCoord (k i) (0, s_p i))) ∈ W₀ i)
    (hγ₀_end : ∀ i, Φ₀ i (T₀ i) ((φ_p i).symm (insertCoord (k i) (0, s_p i))) = (φ_q i).symm (insertCoord (k i) (0, s_q i)))
    (hγ₀_pos : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) (T₀ i), 0 < X.lieDeriv F (Φ₀ i t ((φ_p i).symm (insertCoord (k i) (0, s_p i)))))
    (htrans : ∀ i, ∀ (P : Euc4 → Euc4) (τ : Euc4 → ℝ) (L_P : Euc4 ≃L[ℝ] Euc4) (r_P : ℝ),
      0 < r_P → P 0 = 0 → τ 0 = T₀ i → HasFDerivAt P L_P.toContinuousLinearMap 0 →
      (∀ w ∈ Metric.ball (0 : Euc4) r_P,
        Φ₀ i (τ w) ((φ_p i).symm (insertCoord (k i) (w, s_p i))) = (φ_q i).symm (insertCoord (k i) (P w, s_q i))) →
      ∀ w : Euc4, projU4 (k i) w = 0 → projV4 (k i) (L_P w) = 0 → w = 0)
    (hSu_p_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_p i / 4),
      projU4 (k i) (dropCoord (k i) y) = 0 → ¬ (dropCoord (k i) y = 0 ∧ 0 < y (k i)) →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ i t ((φ_p i).symm y) ∈ W₀ i) ∧ b i < F (Φ₀ i T ((φ_p i).symm y)))
    (hSu_q_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q i / 4),
      projU4 (k i) (dropCoord (k i) y) = 0 → y (k i) = 0 →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ i t ((φ_q i).symm y) ∈ W₀ i) ∧ b i < F (Φ₀ i T ((φ_q i).symm y)))
    (hSs_q_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q i / 4),
      projV4 (k i) (dropCoord (k i) y) = 0 → ¬ (dropCoord (k i) y = 0 ∧ 0 < y (k i)) →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ i t ((φ_q i).symm y) ∈ W₀ i) ∧ F (Φ₀ i (-T) ((φ_q i).symm y)) < a i)
    (hSs_p_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_p i / 4),
      projV4 (k i) (dropCoord (k i) y) = 0 → y (k i) = 0 →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ i t ((φ_p i).symm y) ∈ W₀ i) ∧ F (Φ₀ i (-T) ((φ_p i).symm y)) < a i) :
    ∃ (F_new : M → ℝ) (X_new : SmoothVectorField 5 M) (K_supp : ι → Set M),
      (∀ i, IsCompact (K_supp i) ∧ K_supp i ⊆ W₀ i ∧ K_supp i ⊆ {x : M | a i < F x ∧ F x < b i}) ∧
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F_new ∧
      (∀ x, (∀ i, x ∉ K_supp i) → F_new x = F x) ∧
      (∀ x, (∀ i, x ∉ K_supp i) → X_new.toFun x = X.toFun x) ∧
      (∀ i, ∀ x ∈ W₀ i, 0 < X_new.lieDeriv F_new x) ∧
      (∀ i, ∀ x ∈ W₀ i, ¬ IsCriticalPt 5 F_new x) ∧
      (∀ x : M, 0 ≤ X_new.lieDeriv F_new x) ∧
      (∀ x : M, 0 < X_new.lieDeriv F_new x ↔ ¬ IsCriticalPt 5 F_new x) ∧
      (IsMorse 5 F → IsMorse 5 F_new) := by
  classical
  have hloc := fun i : ι => exists_local_milnor_cancellation_5d hF (hW₀_open i) (hKcut₀_cpt i)
    (hXcut₀_eq i) (hXcut₀_van i) (hΦ₀0 i) (hΦ₀_add i) (hΦ₀_sm i) (hΦ₀_curve i)
    (hrp i) (hrq i) (hsp i) (hsp_lt i) (hsq i) (hsq_lt i) (hT₀ i)
    (hFa_p i) (hFpq_lt i) (hFq_b i) (fun x _ => hX_nn x) (hX_pos_loc i)
    (hφp_ma i) (hφq_ma i) (hcb_p i) (hcb_q i) (hp_zero i) (hq_zero i)
    (hφp_W₀ i) (hφq_W₀ i) (hφpq_disj i) (hφp_F i) (hφq_F i) (hφp_X i) (hφq_X i)
    (hγ₀_W₀ i) (hγ₀_end i) (hγ₀_pos i) (htrans i)
    (hSu_p_transit i) (hSu_q_transit i) (hSs_q_transit i) (hSs_p_transit i)
  choose Fi Xi K_supp hspec using hloc
  have hFi_sm : ∀ i, ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (Fi i) := fun i => (hspec i).1
  have hK_cpt : ∀ i, IsCompact (K_supp i) := fun i => (hspec i).2.1
  have hK_W : ∀ i, K_supp i ⊆ W₀ i := fun i => (hspec i).2.2.1
  have hK_ab : ∀ i, K_supp i ⊆ {x : M | a i < F x ∧ F x < b i} := fun i => (hspec i).2.2.2.1
  have hFi_out : ∀ i, ∀ x ∉ K_supp i, Fi i x = F x := fun i => (hspec i).2.2.2.2.1
  have hXi_out : ∀ i, ∀ x ∉ K_supp i, (Xi i).toFun x = X.toFun x := fun i => (hspec i).2.2.2.2.2.1
  have hFi_pos : ∀ i, ∀ x ∈ W₀ i, 0 < (Xi i).lieDeriv (Fi i) x := fun i => (hspec i).2.2.2.2.2.2.1
  have hFi_nc : ∀ i, ∀ x ∈ W₀ i, ¬ IsCriticalPt 5 (Fi i) x := fun i => (hspec i).2.2.2.2.2.2.2.1
  have hXi_nn : ∀ i x, 0 ≤ (Xi i).lieDeriv (Fi i) x := fun i x => (hspec i).2.2.2.2.2.2.2.2.2.1 x (hX_nn x)
  have hXi_pos : ∀ i x, 0 < (Xi i).lieDeriv (Fi i) x ↔ ¬ IsCriticalPt 5 (Fi i) x := fun i x =>
    (hspec i).2.2.2.2.2.2.2.2.2.2.1 x hX_pos_global
  have hFi_morse : ∀ i, IsMorse 5 F → IsMorse 5 (Fi i) := fun i => (hspec i).2.2.2.2.2.2.2.2.2.2.2
  have hK_lf : LocallyFinite K_supp := hW₀_lf.subset hK_W
  have hK_closed : IsClosed (⋃ i, K_supp i) := hK_lf.isClosed_iUnion fun i => (hK_cpt i).isClosed
  let F_new : M → ℝ := fun x => if h : ∃ i, x ∈ W₀ i then Fi h.choose x else F x
  let X_raw : ∀ x : M, TangentSpace (𝓘(ℝ, Euc5)) x := fun x => if h : ∃ i, x ∈ W₀ i then (Xi h.choose).toFun x else X.toFun x
  have hF_W : ∀ i, ∀ x ∈ W₀ i, F_new x = Fi i x := fun i x hx => by
    dsimp [F_new]; have hex : ∃ j, x ∈ W₀ j := ⟨i, hx⟩; rw [dif_pos hex]
    have hij : hex.choose = i := by by_contra hne; exact Set.disjoint_left.mp (hW₀_pw hne) hex.choose_spec hx
    rw [hij]
  have hX_W : ∀ i, ∀ x ∈ W₀ i, X_raw x = (Xi i).toFun x := fun i x hx => by
    dsimp [X_raw]; have hex : ∃ j, x ∈ W₀ j := ⟨i, hx⟩; rw [dif_pos hex]
    have hij : hex.choose = i := by by_contra hne; exact Set.disjoint_left.mp (hW₀_pw hne) hex.choose_spec hx
    rw [hij]
  have hF_out : ∀ x, (∀ i, x ∉ K_supp i) → F_new x = F x := fun x hx => by
    dsimp [F_new]
    split_ifs with h
    · exact hFi_out h.choose x (hx h.choose)
    · rfl
  have hX_out : ∀ x, (∀ i, x ∉ K_supp i) → X_raw x = X.toFun x := fun x hx => by
    dsimp [X_raw]
    split_ifs with h
    · exact hXi_out h.choose x (hx h.choose)
    · rfl
  have hF_ev_W : ∀ i, ∀ x ∈ W₀ i, F_new =ᶠ[𝓝 x] Fi i := fun i x hx =>
    Filter.eventually_of_mem ((hW₀_open i).mem_nhds hx) fun z hz => hF_W i z hz
  have hF_ev_out : ∀ x, (∀ i, x ∉ K_supp i) → F_new =ᶠ[𝓝 x] F := fun x hx =>
    Filter.eventually_of_mem (hK_closed.isOpen_compl.mem_nhds (by simpa using hx)) fun z hz => hF_out z (by simpa using hz)
  have hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F_new := fun x => by
    by_cases hex : ∃ i, x ∈ W₀ i
    · rcases hex with ⟨i, hxW⟩; exact (hFi_sm i x).congr_of_eventuallyEq (hF_ev_W i x hxW)
    · exact (hF x).congr_of_eventuallyEq (hF_ev_out x fun i hi => hex ⟨i, hK_W i hi⟩)
  have hX_chart : ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M, ContDiffOn ℝ ∞ (chartVec e X_raw) e.target := by
    intro e he y hy; refine ContDiffAt.contDiffWithinAt ?_
    let x := e.symm y
    by_cases hex : ∃ i, x ∈ W₀ i
    · rcases hex with ⟨i, hxW⟩
      have hopen : IsOpen (e.target ∩ e.symm ⁻¹' W₀ i) := e.continuousOn_symm.isOpen_inter_preimage e.open_target (hW₀_open i)
      refine (((Xi i).smooth_chartVec e he).contDiffAt (e.open_target.mem_nhds hy)).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds ⟨hy, hxW⟩] with z hz
      dsimp only [chartVec]; rw [hX_W i (e.symm z) hz.2]
    · have hxK : ∀ i, x ∉ K_supp i := fun i hi => hex ⟨i, hK_W i hi⟩
      have hopen : IsOpen (e.target ∩ e.symm ⁻¹' (⋃ i, K_supp i)ᶜ) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target hK_closed.isOpen_compl
      refine ((X.smooth_chartVec e he).contDiffAt (e.open_target.mem_nhds hy)).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds ⟨hy, by simpa using hxK⟩] with z hz
      dsimp only [chartVec]; rw [hX_out (e.symm z) (by simpa using hz.2)]
  let X_new : SmoothVectorField 5 M := ⟨X_raw, hX_chart⟩
  refine ⟨F_new, X_new, K_supp, fun i => ⟨hK_cpt i, hK_W i, hK_ab i⟩, hF_sm, hF_out, hX_out, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x hx
    have hlie : X_new.lieDeriv F_new x = (Xi i).lieDeriv (Fi i) x := by
      unfold SmoothVectorField.lieDeriv; change mfderivReal 5 F_new x (X_raw x) = mfderivReal 5 (Fi i) x ((Xi i).toFun x)
      rw [hX_W i x hx, mfderivReal_congr_of_eventuallyEq (hF_ev_W i x hx)]
    rw [hlie]; exact hFi_pos i x hx
  · intro i x hx
    rw [isCriticalPt_congr_of_eventuallyEq (hF_ev_W i x hx)]; exact hFi_nc i x hx
  · intro x
    by_cases hex : ∃ i, x ∈ W₀ i
    · rcases hex with ⟨i, hxW⟩
      have hlie : X_new.lieDeriv F_new x = (Xi i).lieDeriv (Fi i) x := by
        unfold SmoothVectorField.lieDeriv; change mfderivReal 5 F_new x (X_raw x) = mfderivReal 5 (Fi i) x ((Xi i).toFun x)
        rw [hX_W i x hxW, mfderivReal_congr_of_eventuallyEq (hF_ev_W i x hxW)]
      rw [hlie]; exact hXi_nn i x
    · have hxK : ∀ i, x ∉ K_supp i := fun i hi => hex ⟨i, hK_W i hi⟩
      have hlie : X_new.lieDeriv F_new x = X.lieDeriv F x := by
        unfold SmoothVectorField.lieDeriv; change mfderivReal 5 F_new x (X_raw x) = mfderivReal 5 F x (X.toFun x)
        rw [hX_out x hxK, mfderivReal_congr_of_eventuallyEq (hF_ev_out x hxK)]
      rw [hlie]; exact hX_nn x
  · intro x
    by_cases hex : ∃ i, x ∈ W₀ i
    · rcases hex with ⟨i, hxW⟩
      have hev := hF_ev_W i x hxW
      have hlie : X_new.lieDeriv F_new x = (Xi i).lieDeriv (Fi i) x := by
        unfold SmoothVectorField.lieDeriv; change mfderivReal 5 F_new x (X_raw x) = mfderivReal 5 (Fi i) x ((Xi i).toFun x)
        rw [hX_W i x hxW, mfderivReal_congr_of_eventuallyEq hev]
      rw [hlie, isCriticalPt_congr_of_eventuallyEq hev]; exact hXi_pos i x
    · have hxK : ∀ i, x ∉ K_supp i := fun i hi => hex ⟨i, hK_W i hi⟩
      have hev := hF_ev_out x hxK
      have hlie : X_new.lieDeriv F_new x = X.lieDeriv F x := by
        unfold SmoothVectorField.lieDeriv; change mfderivReal 5 F_new x (X_raw x) = mfderivReal 5 F x (X.toFun x)
        rw [hX_out x hxK, mfderivReal_congr_of_eventuallyEq hev]
      rw [hlie, isCriticalPt_congr_of_eventuallyEq hev]; exact hX_pos_global x
  · intro hFM x _ hxCrit
    by_cases hex : ∃ i, x ∈ W₀ i
    · rcases hex with ⟨i, hxW⟩
      have hev := hF_ev_W i x hxW
      exact (isNondegenerateCrit_congr_of_eventuallyEq hev).mpr
        (hFi_morse i hFM x (Set.mem_univ x) ((isCriticalPt_congr_of_eventuallyEq hev).mp hxCrit))
    · have hxK : ∀ i, x ∉ K_supp i := fun i hi => hex ⟨i, hK_W i hi⟩
      have hev := hF_ev_out x hxK
      exact (isNondegenerateCrit_congr_of_eventuallyEq hev).mpr
        (hFM x (Set.mem_univ x) ((isCriticalPt_congr_of_eventuallyEq hev).mp hxCrit))

end Part5SimultaneousMilnorCancel

end Poincare4DModern.Outer
