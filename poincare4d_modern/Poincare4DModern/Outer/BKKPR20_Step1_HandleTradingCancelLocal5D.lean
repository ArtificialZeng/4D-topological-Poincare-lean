import Poincare4DModern.Outer.BKKPR20_Step1_CancelLocalPart4B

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
  -- Step 1: Compactness thickening of `S^u(q)` and `S^s(p)` to get `ε_uq, ε_sp > 0`!
  obtain ⟨ε_uq, hεuq_pos, hεuq_tr⟩ : ∃ ε_uq > 0,
      ∀ y ∈ Metric.closedBall (0 : Euc5) (7 * r_q / 8),
        ‖projV4 k (dropCoord k y)‖ = 3 * r_q / 4 →
        ‖projU4 k (dropCoord k y)‖ ≤ ε_uq → |y k| ≤ ε_uq →
        ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ t (φ_q.symm y) ∈ W₀) ∧ b < F (Φ₀ T (φ_q.symm y)) := by
    let S_uq : Set Euc5 := {y : Euc5 | ‖y‖ = 3 * r_q / 4 ∧ projU4 k (dropCoord k y) = 0 ∧ y k = 0}
    have hSuq_cpt : IsCompact S_uq := by
      have hcl : IsClosed S_uq :=
        (isClosed_eq continuous_norm continuous_const).inter
          ((isClosed_eq ((projU4 k).continuous.comp (dropCoord k).continuous) continuous_const).inter
            (isClosed_eq (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous continuous_const))
      exact (isCompact_closedBall (0 : Euc5) (3 * r_q / 4)).of_isClosed_subset hcl fun y hy => by
        rw [Metric.mem_closedBall, dist_zero_right, hy.1]
    have hloc : ∀ y ∈ S_uq, ∃ (V : Set Euc5) (T : ℝ), IsOpen V ∧ y ∈ V ∧ 0 < T ∧
        V ⊆ Metric.ball (0 : Euc5) r_q ∧
        ∀ z ∈ V, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ t (φ_q.symm z) ∈ W₀) ∧ b < F (Φ₀ T (φ_q.symm z)) := by
      intro y hy
      obtain ⟨T, hT_pos, hT_W₀, hT_Fb⟩ := hSu_q_transit y (by rw [Metric.mem_sphere, dist_zero_right]; exact hy.1) hy.2.1 hy.2.2
      have hO_prod : IsOpen ((Function.uncurry Φ₀) ⁻¹' W₀) := hW₀_open.preimage hΦ₀_sm.continuous
      obtain ⟨U_t, U₁, _, hU₁_open, hI_Ut, hy₁, hU₁_sub⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton hO_prod
        (by rintro ⟨t, w⟩ ⟨ht, hw⟩; rw [Set.mem_singleton_iff] at hw; subst hw; exact hT_W₀ t ht)
      have hOb : IsOpen {w : M | b < F (Φ₀ T w)} :=
        isOpen_Ioi.preimage (hF.continuous.comp (hΦ₀_sm.continuous.comp (continuous_const.prodMk continuous_id)))
      let U₂ : Set M := U₁ ∩ {w | b < F (Φ₀ T w)}
      have hO_euc : IsOpen (Metric.ball (0 : Euc5) r_q ∩ φ_q.symm ⁻¹' U₂) :=
        (φ_q.continuousOn_symm.mono (Metric.ball_subset_closedBall.trans hcb_q)).isOpen_inter_preimage
          Metric.isOpen_ball (hU₁_open.inter hOb)
      refine ⟨Metric.ball (0 : Euc5) r_q ∩ φ_q.symm ⁻¹' U₂, T, hO_euc,
        ⟨by rw [Metric.mem_ball, dist_zero_right, hy.1]; linarith only [hrq], hy₁ rfl, hT_Fb⟩,
        hT_pos, Set.inter_subset_left, fun z hz => ⟨fun t ht => hU₁_sub (Set.mk_mem_prod (hI_Ut ht) hz.2.1), hz.2.2⟩⟩
    choose V_y T_y hVy_open hy_Vy hTy_pos _ hVy_prop using fun y : S_uq => hloc y.1 y.2
    obtain ⟨S, hS_cov⟩ := hSuq_cpt.elim_finite_subcover (fun y : S_uq => V_y y) hVy_open
      fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hy_Vy ⟨z, hz⟩⟩
    obtain ⟨ε, hε_pos, hε_sub⟩ := hSuq_cpt.exists_thickening_subset_open (isOpen_biUnion fun y _ => hVy_open y) hS_cov
    refine ⟨ε / 3, by positivity, fun y _ hv hu hk => ?_⟩
    let y₀ : Euc5 := insertCoord k (projV4 k (dropCoord k y), 0)
    have hy₀_S : y₀ ∈ S_uq := by
      refine ⟨?_, ?_, insertCoord_apply_same k _ 0⟩
      · have hsq' : ‖y₀‖ ^ 2 = ‖projV4 k (dropCoord k y)‖ ^ 2 := by
          dsimp [y₀]; rw [norm_sq_insertCoord, zero_pow (by norm_num), add_zero]
        rw [hv] at hsq'; nlinarith only [hsq', norm_nonneg y₀, hrq]
      · dsimp [y₀]; rw [dropCoord_insertCoord, projU4_projV4]
    have hy_th : y ∈ Metric.thickening ε S_uq := by
      rw [Metric.mem_thickening_iff]; refine ⟨y₀, hy₀_S, ?_⟩
      rw [dist_eq_norm]
      have hdiff : y - y₀ = insertCoord k (projU4 k (dropCoord k y), y k) := by
        ext i; by_cases hik : i = k
        · subst hik
          change y k - insertCoord k (projV4 k (dropCoord k y), 0) k = insertCoord k (projU4 k (dropCoord k y), y k) k
          rw [insertCoord_apply_same, insertCoord_apply_same, sub_zero]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
          change y (k.succAbove j) - insertCoord k (projV4 k (dropCoord k y), 0) (k.succAbove j) =
            insertCoord k (projU4 k (dropCoord k y), y k) (k.succAbove j)
          rw [insertCoord_apply_succAbove, insertCoord_apply_succAbove]
          have hadd := congrArg (fun v : Euc4 => v j) (projU4_add_projV4 k (dropCoord k y))
          change projU4 k (dropCoord k y) j + projV4 k (dropCoord k y) j = y (k.succAbove j) at hadd
          linarith only [hadd]
      rw [hdiff]; exact (norm_insertCoord_le k _ _).trans_lt (by linarith only [hu, hk, hε_pos])
    obtain ⟨y₁, _, hyV⟩ := Set.mem_iUnion₂.mp (hε_sub hy_th)
    exact ⟨T_y y₁, hTy_pos y₁, hVy_prop y₁ y hyV⟩
  obtain ⟨ε_sp, hεsp_pos, hεsp_tr⟩ : ∃ ε_sp > 0,
      ∀ y ∈ Metric.closedBall (0 : Euc5) (7 * r_p / 8),
        ‖projU4 k (dropCoord k y)‖ = 3 * r_p / 4 →
        ‖projV4 k (dropCoord k y)‖ ≤ ε_sp → |y k| ≤ ε_sp →
        ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ t (φ_p.symm y) ∈ W₀) ∧ F (Φ₀ (-T) (φ_p.symm y)) < a := by
    let S_sp : Set Euc5 := {y : Euc5 | ‖y‖ = 3 * r_p / 4 ∧ projV4 k (dropCoord k y) = 0 ∧ y k = 0}
    have hSsp_cpt : IsCompact S_sp := by
      have hcl : IsClosed S_sp :=
        (isClosed_eq continuous_norm continuous_const).inter
          ((isClosed_eq ((projV4 k).continuous.comp (dropCoord k).continuous) continuous_const).inter
            (isClosed_eq (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous continuous_const))
      exact (isCompact_closedBall (0 : Euc5) (3 * r_p / 4)).of_isClosed_subset hcl fun y hy => by
        rw [Metric.mem_closedBall, dist_zero_right, hy.1]
    have hloc : ∀ y ∈ S_sp, ∃ (V : Set Euc5) (T : ℝ), IsOpen V ∧ y ∈ V ∧ 0 < T ∧
        V ⊆ Metric.ball (0 : Euc5) r_p ∧
        ∀ z ∈ V, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ t (φ_p.symm z) ∈ W₀) ∧ F (Φ₀ (-T) (φ_p.symm z)) < a := by
      intro y hy
      obtain ⟨T, hT_pos, hT_W₀, hT_Fa⟩ := hSs_p_transit y (by rw [Metric.mem_sphere, dist_zero_right]; exact hy.1) hy.2.1 hy.2.2
      have hO_prod : IsOpen ((Function.uncurry Φ₀) ⁻¹' W₀) := hW₀_open.preimage hΦ₀_sm.continuous
      obtain ⟨U_t, U₁, _, hU₁_open, hI_Ut, hy₁, hU₁_sub⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton hO_prod
        (by rintro ⟨t, w⟩ ⟨ht, hw⟩; rw [Set.mem_singleton_iff] at hw; subst hw; exact hT_W₀ t ht)
      have hOa : IsOpen {w : M | F (Φ₀ (-T) w) < a} :=
        isOpen_Iio.preimage (hF.continuous.comp (hΦ₀_sm.continuous.comp (continuous_const.prodMk continuous_id)))
      let U₂ : Set M := U₁ ∩ {w | F (Φ₀ (-T) w) < a}
      have hO_euc : IsOpen (Metric.ball (0 : Euc5) r_p ∩ φ_p.symm ⁻¹' U₂) :=
        (φ_p.continuousOn_symm.mono (Metric.ball_subset_closedBall.trans hcb_p)).isOpen_inter_preimage
          Metric.isOpen_ball (hU₁_open.inter hOa)
      refine ⟨Metric.ball (0 : Euc5) r_p ∩ φ_p.symm ⁻¹' U₂, T, hO_euc,
        ⟨by rw [Metric.mem_ball, dist_zero_right, hy.1]; linarith only [hrp], hy₁ rfl, hT_Fa⟩,
        hT_pos, Set.inter_subset_left, fun z hz => ⟨fun t ht => hU₁_sub (Set.mk_mem_prod (hI_Ut ht) hz.2.1), hz.2.2⟩⟩
    choose V_y T_y hVy_open hy_Vy hTy_pos _ hVy_prop using fun y : S_sp => hloc y.1 y.2
    obtain ⟨S, hS_cov⟩ := hSsp_cpt.elim_finite_subcover (fun y : S_sp => V_y y) hVy_open
      fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hy_Vy ⟨z, hz⟩⟩
    obtain ⟨ε, hε_pos, hε_sub⟩ := hSsp_cpt.exists_thickening_subset_open (isOpen_biUnion fun y _ => hVy_open y) hS_cov
    refine ⟨ε / 3, by positivity, fun y _ hu hv hk => ?_⟩
    let y₀ : Euc5 := insertCoord k (projU4 k (dropCoord k y), 0)
    have hy₀_S : y₀ ∈ S_sp := by
      refine ⟨?_, ?_, insertCoord_apply_same k _ 0⟩
      · have hsq' : ‖y₀‖ ^ 2 = ‖projU4 k (dropCoord k y)‖ ^ 2 := by
          dsimp [y₀]; rw [norm_sq_insertCoord, zero_pow (by norm_num), add_zero]
        rw [hu] at hsq'; nlinarith only [hsq', norm_nonneg y₀, hrp]
      · dsimp [y₀]; rw [dropCoord_insertCoord, projV4_projU4]
    have hy_th : y ∈ Metric.thickening ε S_sp := by
      rw [Metric.mem_thickening_iff]; refine ⟨y₀, hy₀_S, ?_⟩
      rw [dist_eq_norm]
      have hdiff : y - y₀ = insertCoord k (projV4 k (dropCoord k y), y k) := by
        ext i; by_cases hik : i = k
        · subst hik
          change y k - insertCoord k (projU4 k (dropCoord k y), 0) k = insertCoord k (projV4 k (dropCoord k y), y k) k
          rw [insertCoord_apply_same, insertCoord_apply_same, sub_zero]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
          change y (k.succAbove j) - insertCoord k (projU4 k (dropCoord k y), 0) (k.succAbove j) =
            insertCoord k (projV4 k (dropCoord k y), y k) (k.succAbove j)
          rw [insertCoord_apply_succAbove, insertCoord_apply_succAbove]
          have hadd := congrArg (fun v : Euc4 => v j) (projU4_add_projV4 k (dropCoord k y))
          change projU4 k (dropCoord k y) j + projV4 k (dropCoord k y) j = y (k.succAbove j) at hadd
          linarith only [hadd]
      rw [hdiff]; exact (norm_insertCoord_le k _ _).trans_lt (by linarith only [hv, hk, hε_pos])
    obtain ⟨y₁, _, hyV⟩ := Set.mem_iUnion₂.mp (hε_sub hy_th)
    exact ⟨T_y y₁, hTy_pos y₁, hVy_prop y₁ y hyV⟩
  -- Step 2: Shrink `(s_p, s_q) ↦ (s_p', s_q')` inside `(ε_sp / 2, ε_uq / 2)` and build `(D, B)` + Möbius chart `ψ_ch`!
  let s_p' : ℝ := min s_p (ε_sp / 2)
  let s_q' : ℝ := min s_q (ε_uq / 2)
  have hsp'_pos : 0 < s_p' := lt_min hsp (half_pos hεsp_pos)
  have hsq'_pos : 0 < s_q' := lt_min hsq (half_pos hεuq_pos)
  have hsp'_lt : s_p' < r_p / 4 := (min_le_left _ _).trans_lt hsp_lt
  have hsq'_lt : s_q' < r_q / 5 := (min_le_left _ _).trans_lt hsq_lt
  obtain ⟨T₀', hT₀'_pos, hγ₀'_W₀, hγ₀'_end, hγ₀'_pos, htrans'⟩ :=
    shrink_connect_sections_5d hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve hrp hrq
      hsp hsp_lt hsp'_pos (min_le_left _ _) hsq hsq_lt hsq'_pos (min_le_left _ _) hT₀
      hX_pos hφp_ma hφq_ma hcb_p hcb_q hp_zero hq_zero hφp_W₀ hφq_W₀ hφpq_disj hφp_X hφq_X
      hγ₀_W₀ hγ₀_end hγ₀_pos htrans
  obtain ⟨⟨D, B⟩⟩ := build_four_band_data_5d hF hW₀_open hKcut₀_cpt hXcut₀_eq hXcut₀_van
    hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve hrp hrq hsp'_pos hsp'_lt hsq'_pos hsq'_lt hT₀'_pos
    hφp_ma hφq_ma hcb_p hcb_q hφp_W₀ hφq_W₀ hφpq_disj hφq_F hφp_X hφq_X hγ₀'_W₀ hγ₀'_end hγ₀'_pos htrans'
  obtain ⟨ψ_ch, R_ch, δ_x, hRch_pos, hδx_pos, hδx_lt, hψ_ma, hψ_tgt, hψ_W₀, hp_ch, hq_ch, hψ_P, hψ_Q, hψ_X⟩ :=
    exists_mobius_cancel_chart_of_fourBand_5d hF hW₀_open hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve
      hrp hrq hsp'_pos hsp'_lt hsq'_pos hsq'_lt hφp_ma hφq_ma hcb_p hcb_q hp_zero hq_zero
      hφp_W₀ hφq_W₀ hφpq_disj hφp_F hφp_X hφq_X hFpq_lt hγ₀'_pos D
  let T_big : ℝ := D.T_base + D.t_in
  have hTbig_pos : 0 < T_big := add_pos D.hTbase_pos D.htin_pos
  have hXstr_nn : ∀ x ∈ W₀, 0 ≤ D.X_str.lieDeriv F x := fun x hxW => by
    rcases eq_or_lt_of_le (hX_nn x hxW) with h0 | hpos
    · rw [D.hXstr_zero x h0.symm]
    · exact (D.hXstr_pos x hpos).le
  -- Transfer `hεuq_tr` across `signFlip5` to `D.φ_q'`:
  have hU_uq_transit : ∀ y ∈ Metric.closedBall (0 : Euc5) (7 * r_q / 8),
      ‖projV4 k (dropCoord k y)‖ = 3 * r_q / 4 →
      ‖projU4 k (dropCoord k y)‖ ≤ D.R_cap → |y k| ≤ s_q' →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ t (D.φ_q'.symm y) ∈ W₀) ∧ b < F (Φ₀ T (D.φ_q'.symm y)) := by
    intro y hy hv hu hk
    let y' : Euc5 := (signFlip5 k D.su D.sv).symm y
    have hy'_norm : ‖y'‖ = ‖y‖ := by
      have hsq' : ‖y'‖ ^ 2 = ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [y']
        change ‖if i.1 = 0 ∧ D.su ∧ 0 < k.1 then -y i else if i.1 = 4 ∧ D.sv ∧ k.1 < 4 then -y i else y i‖ ^ 2 = ‖y i‖ ^ 2
        split_ifs <;> simp
      nlinarith only [hsq', norm_nonneg y', norm_nonneg y]
    have hy'_abs : ∀ i : Fin 5, ‖y' i‖ = ‖y i‖ := fun i => by
      change ‖if i.1 = 0 ∧ D.su ∧ 0 < k.1 then -y i else if i.1 = 4 ∧ D.sv ∧ k.1 < 4 then -y i else y i‖ = ‖y i‖
      split_ifs <;> simp
    have hy'_V : ‖projV4 k (dropCoord k y')‖ = 3 * r_q / 4 := by
      have hsq' : ‖projV4 k (dropCoord k y')‖ ^ 2 = ‖projV4 k (dropCoord k y)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [projV4_apply, projV4_apply]
        by_cases hlt : j.1 < k.1
        · simp [hlt]
        · simp only [hlt, ↓reduceIte, dropCoord_apply_coord, hy'_abs]
      rw [hv] at hsq'; nlinarith only [hsq', norm_nonneg (projV4 k (dropCoord k y')), hrq]
    have hy'_U : ‖projU4 k (dropCoord k y')‖ ≤ ε_uq := by
      have hsq' : ‖projU4 k (dropCoord k y')‖ ^ 2 = ‖projU4 k (dropCoord k y)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [projU4_apply, projU4_apply]
        by_cases hlt : j.1 < k.1
        · simp only [hlt, ↓reduceIte, dropCoord_apply_coord, hy'_abs]
        · simp [hlt]
      have hEq : ‖projU4 k (dropCoord k y')‖ = ‖projU4 k (dropCoord k y)‖ := by
        nlinarith only [hsq', norm_nonneg (projU4 k (dropCoord k y')), norm_nonneg (projU4 k (dropCoord k y))]
      rw [hEq]
      have h1 : s_q' ≤ ε_uq / 2 := min_le_right _ _
      linarith only [hu, B.hRcap_bounds.1, h1, hεuq_pos]
    have hy'_k : |y' k| ≤ ε_uq := by
      have hEq : y' k = y k := by
        have h1 : ¬ (k.1 = 0 ∧ D.su ∧ 0 < k.1) := fun h => by omega
        have h2 : ¬ (k.1 = 4 ∧ D.sv ∧ k.1 < 4) := fun h => by omega
        change (if k.1 = 0 ∧ D.su ∧ 0 < k.1 then -y k else if k.1 = 4 ∧ D.sv ∧ k.1 < 4 then -y k else y k) = y k
        simp only [h1, h2, ↓reduceIte]
      rw [hEq]; have h1 : s_q' ≤ ε_uq / 2 := min_le_right _ _; linarith only [hk, h1, hεuq_pos]
    rw [D.hφq'_symm]
    exact hεuq_tr y' (by rw [Metric.mem_closedBall, dist_zero_right, hy'_norm]; rwa [Metric.mem_closedBall, dist_zero_right] at hy) hy'_V hy'_U hy'_k
  have hU_sp_transit : ∀ y ∈ Metric.closedBall (0 : Euc5) (7 * r_p / 8),
      ‖projU4 k (dropCoord k y)‖ = 3 * r_p / 4 →
      ‖projV4 k (dropCoord k y)‖ ≤ s_p' → |y k| ≤ s_p' →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ t (φ_p.symm y) ∈ W₀) ∧ F (Φ₀ (-T) (φ_p.symm y)) < a := fun y hy hu hv hk =>
    hεsp_tr y hy hu (hv.trans ((min_le_right _ _).trans (by linarith only [hεsp_pos])))
      (hk.trans ((min_le_right _ _).trans (by linarith only [hεsp_pos])))
  -- Step 3: Choose `η`, then `δ_hi ≤ δ_x / 2`, then `R_out`, then `δ_box ≤ δ_hi`!
  let η : ℝ := min (r_p ^ 2 / 4) (r_q ^ 2 / 4)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hba_4η : 4 * η < b - a := by
    have h1 : η ≤ r_p ^ 2 / 4 := min_le_left _ _
    have h2 : η ≤ r_q ^ 2 / 4 := min_le_right _ _
    nlinarith only [h1, h2, hFa_p, hFpq_lt, hFq_b, hrp, hrq]
  have hFp_gt : a + 2 * η < F p := by have : η ≤ r_p ^ 2 / 4 := min_le_left _ _; nlinarith only [this, hFa_p, hrp]
  have hFq_lt : F q < b - 2 * η := by have : η ≤ r_q ^ 2 / 4 := min_le_right _ _; nlinarith only [this, hFq_b, hrq]
  -- Pick `δ_hi ∈ (0, δ_x / 2]` so `|mobiusSP (-(1+δ_hi))| < s_p' / 2` and `|mobiusSQ (1+δ_hi)| < s_q' / 10`!
  let δ_hi : ℝ := min (δ_x / 2) (min (Real.exp (-T_big) / 4) (Real.exp (-T_big) / 20))
  have hδhi_pos : 0 < δ_hi := lt_min (half_pos hδx_pos) (lt_min (by positivity) (by positivity))
  have hδhi_le : δ_hi ≤ δ_x / 2 := min_le_left _ _
  have hmobSP_hi : ∀ x ∈ Set.Icc (-(1 + δ_hi)) (-1 : ℝ), |mobiusSP s_p' T_big x| < s_p' / 2 := fun x hx => by
    have hnp : mobiusSP s_p' T_big x ≤ 0 := by
      dsimp [mobiusSP]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg (by linarith only [hx.2]) (by linarith only [hx.2]))
    rw [abs_of_nonpos hnp]; dsimp [mobiusSP]
    have h1 : -(1 + x) ≤ δ_hi := by linarith only [hx.1]
    have h2 : (2 : ℝ) ≤ 1 - x := by linarith only [hx.2]
    have h3 : (-(1 + x)) / (1 - x) ≤ δ_hi / 2 := by rw [div_le_div_iff₀ (by linarith only [h2]) (by norm_num)]; nlinarith only [h1, h2, hδhi_pos]
    have h4 : δ_hi ≤ Real.exp (-T_big) / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have h5 : Real.exp T_big * (δ_hi / 2) ≤ 1 / 8 := by
      have hprod : Real.exp T_big * Real.exp (-T_big) = 1 := by rw [← Real.exp_add]; simp
      calc Real.exp T_big * (δ_hi / 2) ≤ Real.exp T_big * (Real.exp (-T_big) / 8) := mul_le_mul_of_nonneg_left (by linarith only [h4]) (Real.exp_pos _).le
        _ = 1 / 8 := by linarith only [hprod]
    have h6 : -(s_p' * Real.exp T_big * ((1 + x) / (1 - x))) = s_p' * (Real.exp T_big * ((-(1 + x)) / (1 - x))) := by ring
    rw [h6]
    have h7 : Real.exp T_big * ((-(1 + x)) / (1 - x)) ≤ 1 / 8 :=
      (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans h5
    nlinarith only [h7, hsp'_pos]
  have hmobSQ_hi : ∀ x ∈ Set.Icc (1 : ℝ) (1 + δ_hi), |mobiusSQ (s_q' / 5) T_big x| < s_q' / 10 := fun x hx => by
    have hnp : mobiusSQ (s_q' / 5) T_big x ≤ 0 := by
      dsimp [mobiusSQ]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg (by linarith only [hx.1]) (by linarith only [hx.1]))
    rw [abs_of_nonpos hnp]; dsimp [mobiusSQ]
    have h1 : x - 1 ≤ δ_hi := by linarith only [hx.2]
    have h2 : (2 : ℝ) ≤ 1 + x := by linarith only [hx.1]
    have h3 : (x - 1) / (1 + x) ≤ δ_hi / 2 := by rw [div_le_div_iff₀ (by linarith only [h2]) (by norm_num)]; nlinarith only [h1, h2, hδhi_pos]
    have h4 : δ_hi ≤ Real.exp (-T_big) / 20 := (min_le_right _ _).trans (min_le_right _ _)
    have h5 : Real.exp T_big * (δ_hi / 2) ≤ 1 / 40 := by
      have hprod : Real.exp T_big * Real.exp (-T_big) = 1 := by rw [← Real.exp_add]; simp
      calc Real.exp T_big * (δ_hi / 2) ≤ Real.exp T_big * (Real.exp (-T_big) / 40) := mul_le_mul_of_nonneg_left (by linarith only [h4]) (Real.exp_pos _).le
        _ = 1 / 40 := by linarith only [hprod]
    have h6 : -(s_q' / 5 * Real.exp T_big * ((1 - x) / (1 + x))) = (s_q' / 5) * (Real.exp T_big * ((x - 1) / (1 + x))) := by ring
    rw [h6]
    have h7 : Real.exp T_big * ((x - 1) / (1 + x)) ≤ 1 / 40 :=
      (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans h5
    nlinarith only [h7, hsq'_pos]
  -- Check `spine_disjoint_of_transit_5d` at `δ_hi` (which ALSO gives spine `F` bounds on `[-(1+δ_hi), 1+δ_hi]`!)
  obtain ⟨hγ₀'_str, hspine_le_Fq, hspine_ge_Fp, hspine_ge_sp, hspine_le_sq⟩ :=
    spine_disjoint_of_transit_5d hF hXcut₀_eq hX_nn hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve
      hrp hrq hsp'_pos hsp'_lt hsq'_pos hsq'_lt hRch_pos hδhi_pos (by linarith only [hδhi_le, hδx_pos]) hδx_lt
      hφp_ma hcb_p hφp_W₀ hφq_W₀ hφpq_disj hφp_F hφp_X D hψ_ma hψ_tgt hψ_W₀ hψ_P hψ_Q hψ_X
      ((hmobSP_hi _ ⟨by linarith only [hδhi_pos], by linarith only [hδhi_pos]⟩).trans (by linarith only [hsp'_lt, hrp]))
      ((hmobSQ_hi _ ⟨by linarith only [hδhi_pos], by linarith only [hδhi_pos]⟩).trans (by linarith only [hsq'_lt, hrq]))
  have hdrop0 : ∀ x : ℝ, dropCoord k (EuclideanSpace.single k x) = 0 := fun x => by
    ext j; rw [dropCoord_apply_coord, euc5_single_apply, if_neg (k.succAbove_ne j)]; rfl
  have hexp0 : ∀ s : ℝ, expScale4 k s 0 = 0 := fun s => by simp [expScale4]
  have hsingle_tgt : ∀ x : ℝ, |x| < 1 + δ_x → EuclideanSpace.single k x ∈ ψ_ch.target := fun x hx => by
    rw [hψ_tgt]; simp only [Set.mem_setOf_eq, hdrop0, norm_zero]; exact ⟨hRch_pos, by simpa [euc5_single_apply] using hx⟩
  -- Check spine `F` bounds on `[-(1 + δ_hi), 1 + δ_hi]` to extract `R_out > 0` by compactness!
  have hspine_ht : ∀ x ∈ Set.Icc (-(1 + δ_hi)) (1 + δ_hi),
      a + 2 * η < F (ψ_ch.symm (EuclideanSpace.single k x)) ∧
      F (ψ_ch.symm (EuclideanSpace.single k x)) < b - 2 * η := by
    intro x hx
    by_cases h1 : x ≤ -1
    · have htgt := hsingle_tgt x (by rw [abs_lt]; exact ⟨by linarith only [hx.1, hδhi_le, hδx_pos], by linarith only [h1, hδx_pos]⟩)
      have hlt_xp : x < -Real.tanh (T_big / 2) := h1.trans_lt (tanh_ratio_identities T_big).1.1
      rw [hψ_P _ htgt (by simpa [euc5_single_apply] using hlt_xp), hdrop0, hexp0, euc5_single_apply, if_pos rfl]
      have hmb := hmobSP_hi x ⟨hx.1, h1⟩
      have hcb : insertCoord k (0, mobiusSP s_p' T_big x) ∈ Metric.closedBall (0 : Euc5) r_p := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_insertCoord_le k 0 _).trans (by rw [norm_zero, zero_add]; linarith only [hmb, hsp'_lt, hrp])
      rw [hφp_F _ hcb]; rw [morseQuad_eq_sum_ite]
      rw [Finset.sum_eq_single k (fun i _ hik => by rw [insertCoord_apply_ne k hik]; split_ifs <;> simp) (by simp)]
      simp only [lt_irrefl, ↓reduceIte, insertCoord_apply_same]
      have hsq_lt' : (mobiusSP s_p' T_big x) ^ 2 < r_p ^ 2 := by
        rw [← sq_abs (mobiusSP s_p' T_big x)]
        have : |mobiusSP s_p' T_big x| < r_p := by linarith only [hmb, hsp'_lt, hrp]
        nlinarith only [this, abs_nonneg (mobiusSP s_p' T_big x), hrp]
      exact ⟨by nlinarith only [hFp_gt, sq_nonneg (mobiusSP s_p' T_big x)], by nlinarith only [hsq_lt', hFpq_lt, hFq_lt, hrq]⟩
    · push Not at h1
      by_cases h2 : x < 1
      · have hle := hspine_le_Fq x ⟨h1, by linarith only [h2, hδhi_pos]⟩ 0 le_rfl
        have hge := hspine_ge_Fp x ⟨by linarith only [h1, hδhi_pos], h2⟩ 0 le_rfl
        rw [D.hΦs0] at hle hge
        exact ⟨by linarith only [hFp_gt, hge], by linarith only [hle, hFq_lt]⟩
      · push Not at h2
        have htgt := hsingle_tgt x (by rw [abs_lt]; exact ⟨by linarith only [h2, hδx_pos], by linarith only [hx.2, hδhi_le, hδx_pos]⟩)
        have hgt_xq : Real.tanh (T_big / 2) < x := (tanh_ratio_identities T_big).2.1.2.trans_le h2
        rw [hψ_Q _ htgt (by simpa [euc5_single_apply] using hgt_xq), hdrop0, hexp0, euc5_single_apply, if_pos rfl]
        have hmb := hmobSQ_hi x ⟨h2, hx.2⟩
        have hcb : insertCoord k (0, mobiusSQ (s_q' / 5) T_big x) ∈ Metric.closedBall (0 : Euc5) r_q := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (norm_insertCoord_le k 0 _).trans (by rw [norm_zero, zero_add]; linarith only [hmb, hsq'_lt, hrq])
        rw [D.hφq'_F _ hcb]; rw [morseQuad_eq_sum_ite]
        rw [Finset.sum_eq_single k (fun i _ hik => by rw [insertCoord_apply_ne k hik]; split_ifs <;> simp) (by simp)]
        simp only [Nat.lt_succ_self, ↓reduceIte, insertCoord_apply_same]
        have hsq_lt' : (mobiusSQ (s_q' / 5) T_big x) ^ 2 < r_q ^ 2 := by
          rw [← sq_abs (mobiusSQ (s_q' / 5) T_big x)]
          have : |mobiusSQ (s_q' / 5) T_big x| < r_q := by linarith only [hmb, hsq'_lt, hrq]
          nlinarith only [this, abs_nonneg (mobiusSQ (s_q' / 5) T_big x), hrq]
        exact ⟨by nlinarith only [hsq_lt', hFpq_lt, hFp_gt, hrp], by nlinarith only [hFq_lt, sq_nonneg (mobiusSQ (s_q' / 5) T_big x)]⟩
  have hspine_hi_p : ∀ x ∈ Set.Icc (-Real.tanh (T_big / 2)) (1 + δ_hi),
      F p + s_p' ^ 2 / 2 < F (ψ_ch.symm (EuclideanSpace.single k x)) := by
    intro x hx
    by_cases h1 : x < 1
    · have := hspine_ge_sp x ⟨hx.1, h1⟩; nlinarith only [this, hsp'_pos]
    · push Not at h1
      have htgt := hsingle_tgt x (by rw [abs_lt]; exact ⟨by linarith only [h1, hδx_pos], by linarith only [hx.2, hδhi_le, hδx_pos]⟩)
      have hgt_xq : Real.tanh (T_big / 2) < x := (tanh_ratio_identities T_big).2.1.2.trans_le h1
      rw [hψ_Q _ htgt (by simpa [euc5_single_apply] using hgt_xq), hdrop0, hexp0, euc5_single_apply, if_pos rfl]
      have hmb := hmobSQ_hi x ⟨h1, hx.2⟩
      have hcb : insertCoord k (0, mobiusSQ (s_q' / 5) T_big x) ∈ Metric.closedBall (0 : Euc5) r_q := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_insertCoord_le k 0 _).trans (by rw [norm_zero, zero_add]; linarith only [hmb, hsq'_lt, hrq])
      rw [D.hφq'_F _ hcb]; rw [morseQuad_eq_sum_ite]
      rw [Finset.sum_eq_single k (fun i _ hik => by rw [insertCoord_apply_ne k hik]; split_ifs <;> simp) (by simp)]
      simp only [Nat.lt_succ_self, ↓reduceIte, insertCoord_apply_same]
      have hsq_lt' : (mobiusSQ (s_q' / 5) T_big x) ^ 2 < r_q ^ 2 := by
        rw [← sq_abs (mobiusSQ (s_q' / 5) T_big x)]
        have : |mobiusSQ (s_q' / 5) T_big x| < r_q := by linarith only [hmb, hsq'_lt, hrq]
        nlinarith only [this, abs_nonneg (mobiusSQ (s_q' / 5) T_big x), hrq]
      nlinarith only [hsq_lt', hFpq_lt, hsp'_pos, hsp'_lt, hrp]
  have hspine_lo_q : ∀ x ∈ Set.Icc (-(1 + δ_hi)) (Real.tanh (T_big / 2)),
      F (ψ_ch.symm (EuclideanSpace.single k x)) < F q - (s_q' / 5) ^ 2 / 2 := by
    intro x hx
    by_cases h1 : -1 < x
    · have := hspine_le_sq x ⟨h1, hx.2⟩; nlinarith only [this, hsq'_pos]
    · push Not at h1
      have htgt := hsingle_tgt x (by rw [abs_lt]; exact ⟨by linarith only [hx.1, hδhi_le, hδx_pos], by linarith only [h1, hδx_pos]⟩)
      have hlt_xp : x < -Real.tanh (T_big / 2) := h1.trans_lt (tanh_ratio_identities T_big).1.1
      rw [hψ_P _ htgt (by simpa [euc5_single_apply] using hlt_xp), hdrop0, hexp0, euc5_single_apply, if_pos rfl]
      have hmb := hmobSP_hi x ⟨hx.1, h1⟩
      have hcb : insertCoord k (0, mobiusSP s_p' T_big x) ∈ Metric.closedBall (0 : Euc5) r_p := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_insertCoord_le k 0 _).trans (by rw [norm_zero, zero_add]; linarith only [hmb, hsp'_lt, hrp])
      rw [hφp_F _ hcb]; rw [morseQuad_eq_sum_ite]
      rw [Finset.sum_eq_single k (fun i _ hik => by rw [insertCoord_apply_ne k hik]; split_ifs <;> simp) (by simp)]
      simp only [lt_irrefl, ↓reduceIte, insertCoord_apply_same]
      have hsq_lt' : (mobiusSP s_p' T_big x) ^ 2 < r_p ^ 2 := by
        rw [← sq_abs (mobiusSP s_p' T_big x)]
        have : |mobiusSP s_p' T_big x| < r_p := by linarith only [hmb, hsp'_lt, hrp]
        nlinarith only [this, abs_nonneg (mobiusSP s_p' T_big x), hrp]
      nlinarith only [hsq_lt', hFpq_lt, hsq'_pos, hsq'_lt, hrq]
  -- Extract `R_out > 0` by `metric_tube_Icc_zero` on `Euc4 × ℝ`!
  have hFψ_cont : ContinuousOn (fun p : Euc4 × ℝ => F (ψ_ch.symm (insertCoord k p)))
      (Metric.ball (0 : Euc4) R_ch ×ˢ Set.Ioo (-(1 + δ_x)) (1 + δ_x)) := by
    refine (hF.continuous.comp_continuousOn (ψ_ch.continuousOn_symm.comp (insertCoord k).continuous.continuousOn ?_))
    rintro ⟨w, x⟩ ⟨hw, hx⟩; rw [hψ_tgt]; simp only [Set.mem_setOf_eq, dropCoord_insertCoord, insertCoord_apply_same]
    exact ⟨by rwa [Metric.mem_ball, dist_zero_right] at hw, abs_lt.mpr hx⟩
  have hFψ_at : ∀ x ∈ Set.Icc (-(1 + δ_hi)) (1 + δ_hi), ContinuousAt (fun p : Euc4 × ℝ => F (ψ_ch.symm (insertCoord k p))) (0, x) := fun x hx =>
    hFψ_cont.continuousAt ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds
      ⟨Metric.mem_ball_self hRch_pos, by linarith only [hx.1, hδhi_le, hδx_pos], by linarith only [hx.2, hδhi_le, hδx_pos]⟩)
  have h0_ins : ∀ x : ℝ, insertCoord k (0, x) = EuclideanSpace.single k x := fun x => by
    ext i; by_cases hik : i = k
    · subst hik; simp [insertCoord_apply_same, euc5_single_apply]
    · simp [insertCoord_apply_ne k hik, euc5_single_apply, hik]
  have htube_ht_lo : ∀ᶠ w in 𝓝 (0 : Euc4), ∀ x ∈ Set.Icc (-(1 + δ_hi)) (1 + δ_hi), a + 2 * η < F (ψ_ch.symm (insertCoord k (w, x))) :=
    (metric_tube_Icc_zero (f := fun p : Euc4 × ℝ => -(F (ψ_ch.symm (insertCoord k p))))
      (x₀ := (0 : Euc4)) (a := -(1 + δ_hi)) (b := 1 + δ_hi) (c := -(a + 2 * η))
      (fun x hx => (hFψ_at x hx).neg) (fun x hx => by rw [h0_ins]; linarith only [(hspine_ht x hx).1])).mono
      fun w hw x hx => by linarith only [hw x hx]
  have htube_ht_hi : ∀ᶠ w in 𝓝 (0 : Euc4), ∀ x ∈ Set.Icc (-(1 + δ_hi)) (1 + δ_hi), F (ψ_ch.symm (insertCoord k (w, x))) < b - 2 * η :=
    metric_tube_Icc_zero (f := fun p : Euc4 × ℝ => F (ψ_ch.symm (insertCoord k p)))
      (x₀ := (0 : Euc4)) (a := -(1 + δ_hi)) (b := 1 + δ_hi) (c := b - 2 * η)
      hFψ_at (fun x hx => by rw [h0_ins]; exact (hspine_ht x hx).2)
  have htube_p : ∀ᶠ w in 𝓝 (0 : Euc4), ∀ x ∈ Set.Icc (-Real.tanh (T_big / 2)) (1 + δ_hi),
      F p + s_p' ^ 2 / 2 < F (ψ_ch.symm (insertCoord k (w, x))) :=
    (metric_tube_Icc_zero (f := fun p : Euc4 × ℝ => -(F (ψ_ch.symm (insertCoord k p))))
      (x₀ := (0 : Euc4)) (a := -Real.tanh (T_big / 2)) (b := 1 + δ_hi) (c := -(F p + s_p' ^ 2 / 2))
      (fun x hx => (hFψ_at x ⟨by linarith only [hx.1, (tanh_ratio_identities T_big).1.1, hδhi_pos], hx.2⟩).neg)
      (fun x hx => by rw [h0_ins]; linarith only [hspine_hi_p x hx])).mono
      fun w hw x hx => by linarith only [hw x hx]
  have htube_q : ∀ᶠ w in 𝓝 (0 : Euc4), ∀ x ∈ Set.Icc (-(1 + δ_hi)) (Real.tanh (T_big / 2)),
      F (ψ_ch.symm (insertCoord k (w, x))) < F q - (s_q' / 5) ^ 2 / 2 :=
    metric_tube_Icc_zero (f := fun p : Euc4 × ℝ => F (ψ_ch.symm (insertCoord k p)))
      (x₀ := (0 : Euc4)) (a := -(1 + δ_hi)) (b := Real.tanh (T_big / 2)) (c := F q - (s_q' / 5) ^ 2 / 2)
      (fun x hx => hFψ_at x ⟨hx.1, by linarith only [hx.2, (tanh_ratio_identities T_big).2.1.2, hδhi_pos]⟩)
      (fun x hx => by rw [h0_ins]; exact hspine_lo_q x hx)
  obtain ⟨r_tube, hrtube_pos, hrtube_sub⟩ := Metric.eventually_nhds_iff.mp
    (htube_ht_lo.and (htube_ht_hi.and (htube_p.and htube_q)))
  let R_out : ℝ := min (r_tube / 2) (min (R_ch / 4) (min (Real.exp (-T_big) * r_p / 8) (Real.exp (-T_big) * r_q / 8)))
  have hRout_pos : 0 < R_out := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hRout_lt_Rch : 2 * R_out < R_ch := by
    have : R_out ≤ R_ch / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith only [this, hRch_pos]
  have hRout_rp : Real.exp T_big * R_out ≤ r_p / 8 := by
    have h1 : R_out ≤ Real.exp (-T_big) * r_p / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hprod : Real.exp T_big * Real.exp (-T_big) = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp T_big * R_out ≤ Real.exp T_big * (Real.exp (-T_big) * r_p / 8) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = (Real.exp T_big * Real.exp (-T_big)) * (r_p / 8) := by ring
      _ = r_p / 8 := by rw [hprod, one_mul]
  have hRout_rq : Real.exp T_big * R_out ≤ r_q / 8 := by
    have h1 : R_out ≤ Real.exp (-T_big) * r_q / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hprod : Real.exp T_big * Real.exp (-T_big) = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp T_big * R_out ≤ Real.exp T_big * (Real.exp (-T_big) * r_q / 8) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = (Real.exp T_big * Real.exp (-T_big)) * (r_q / 8) := by ring
      _ = r_q / 8 := by rw [hprod, one_mul]
  have hRout_props : ∀ w : Euc4, ‖w‖ ≤ R_out →
      (∀ x ∈ Set.Icc (-(1 + δ_hi)) (1 + δ_hi), a + 2 * η < F (ψ_ch.symm (insertCoord k (w, x))) ∧ F (ψ_ch.symm (insertCoord k (w, x))) < b - 2 * η) ∧
      (∀ x ∈ Set.Icc (-Real.tanh (T_big / 2)) (1 + δ_hi), F p + s_p' ^ 2 / 2 < F (ψ_ch.symm (insertCoord k (w, x)))) ∧
      (∀ x ∈ Set.Icc (-(1 + δ_hi)) (Real.tanh (T_big / 2)), F (ψ_ch.symm (insertCoord k (w, x))) < F q - (s_q' / 5) ^ 2 / 2) := fun w hw => by
    have hlt : dist w 0 < r_tube := by rw [dist_zero_right]; have : R_out ≤ r_tube / 2 := min_le_left _ _; linarith only [hw, this, hrtube_pos]
    obtain ⟨h1, h2, h3, h4⟩ := hrtube_sub hlt
    exact ⟨fun x hx => ⟨h1 x hx, h2 x hx⟩, h3, h4⟩
  -- Now choose `δ_box ∈ (0, δ_hi]` TINY so `|mobiusSP (-(1+3δ/4))| < min (s_p'/2) (e^{T_big} R_out / 2)`
  -- and `|mobiusSQ (1+3δ/4)| < min (s_q'/10) (e^{T_big} R_out / 2)`!
  let c_mob : ℝ := min (min (s_p' / 2) (s_q' / 10)) (Real.exp T_big * R_out / 2)
  have hcmob_pos : 0 < c_mob := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  let δ_box : ℝ := min δ_hi (min (c_mob / (s_p' * Real.exp T_big)) (c_mob / ((s_q' / 5) * Real.exp T_big)))
  have hδbox_pos : 0 < δ_box := lt_min hδhi_pos (lt_min (div_pos hcmob_pos (by positivity)) (div_pos hcmob_pos (by positivity)))
  have hδbox_le_hi : δ_box ≤ δ_hi := min_le_left _ _
  have hδbox_le_x : δ_box ≤ δ_x := hδbox_le_hi.trans (by linarith only [hδhi_le, hδx_pos])
  have hmobSP_box : |mobiusSP s_p' T_big (-(1 + 3 * δ_box / 4))| < c_mob := by
    have hnp : mobiusSP s_p' T_big (-(1 + 3 * δ_box / 4)) ≤ 0 := by
      dsimp [mobiusSP]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg (by linarith only [hδbox_pos]) (by linarith only [hδbox_pos]))
    rw [abs_of_nonpos hnp]; dsimp [mobiusSP]
    have h1 : -(s_p' * Real.exp T_big * ((1 + -(1 + 3 * δ_box / 4)) / (1 - -(1 + 3 * δ_box / 4)))) =
        (s_p' * Real.exp T_big) * ((3 * δ_box / 4) / (2 + 3 * δ_box / 4)) := by ring
    rw [h1]
    have h2 : (3 * δ_box / 4) / (2 + 3 * δ_box / 4) < δ_box / 2 := by
      rw [div_lt_div_iff₀ (by linarith only [hδbox_pos]) (by norm_num)]; nlinarith only [hδbox_pos]
    have h3 : δ_box ≤ c_mob / (s_p' * Real.exp T_big) := (min_le_right _ _).trans (min_le_left _ _)
    have h4 : (s_p' * Real.exp T_big) * (δ_box / 2) ≤ c_mob / 2 := by
      have hm := mul_le_mul_of_nonneg_left h3 (show 0 ≤ s_p' * Real.exp T_big by positivity)
      rw [mul_div_cancel₀ _ (by positivity)] at hm; linarith only [hm]
    have h5 := mul_lt_mul_of_pos_left h2 (show 0 < s_p' * Real.exp T_big by positivity)
    linarith only [h5, h4, hcmob_pos]
  have hmobSQ_box : |mobiusSQ (s_q' / 5) T_big (1 + 3 * δ_box / 4)| < c_mob := by
    have hnp : mobiusSQ (s_q' / 5) T_big (1 + 3 * δ_box / 4) ≤ 0 := by
      dsimp [mobiusSQ]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg (by linarith only [hδbox_pos]) (by linarith only [hδbox_pos]))
    rw [abs_of_nonpos hnp]; dsimp [mobiusSQ]
    have h1 : -(s_q' / 5 * Real.exp T_big * ((1 - (1 + 3 * δ_box / 4)) / (1 + (1 + 3 * δ_box / 4)))) =
        ((s_q' / 5) * Real.exp T_big) * ((3 * δ_box / 4) / (2 + 3 * δ_box / 4)) := by ring
    rw [h1]
    have h2 : (3 * δ_box / 4) / (2 + 3 * δ_box / 4) < δ_box / 2 := by
      rw [div_lt_div_iff₀ (by linarith only [hδbox_pos]) (by norm_num)]; nlinarith only [hδbox_pos]
    have h3 : δ_box ≤ c_mob / ((s_q' / 5) * Real.exp T_big) := (min_le_right _ _).trans (min_le_right _ _)
    have h4 : ((s_q' / 5) * Real.exp T_big) * (δ_box / 2) ≤ c_mob / 2 := by
      have hm := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (s_q' / 5) * Real.exp T_big by positivity)
      rw [mul_div_cancel₀ _ (by positivity)] at hm; linarith only [hm]
    have h5 := mul_lt_mul_of_pos_left h2 (show 0 < (s_q' / 5) * Real.exp T_big by positivity)
    linarith only [h5, h4, hcmob_pos]
  -- Helper: `D.Φ_str` along `modelMorseVF k` inside `ψ_ch` on `(-1, 1)` when `‖expScale4 k s w‖ ≤ R_out`!
  let rk : ℝ → ℝ → ℝ := fun x₀ t =>
    ((1 + x₀) * Real.exp (2 * t) - (1 - x₀)) / ((1 + x₀) * Real.exp (2 * t) + (1 - x₀))
  have hflow_ψ_mid : ∀ (w : Euc4) (x₀ a_t b_t : ℝ), x₀ ∈ Set.Ioo (-1 : ℝ) 1 → a_t ≤ 0 → 0 ≤ b_t →
      (∀ s ∈ Set.Icc a_t b_t, ‖expScale4 k s w‖ ≤ R_out) →
      ∀ t ∈ Set.Icc a_t b_t,
        D.Φ_str t (ψ_ch.symm (insertCoord k (w, x₀))) = ψ_ch.symm (insertCoord k (expScale4 k t w, rk x₀ t)) ∧
        D.Φ_str t (ψ_ch.symm (insertCoord k (w, x₀))) ∈ W₀ ∧ rk x₀ t ∈ Set.Ioo (-1 : ℝ) 1 := by
    intro w x₀ a_t b_t hx₀ ha hb hw_bd
    have hden_pos : ∀ s : ℝ, 0 < (1 + x₀) * Real.exp (2 * s) + (1 - x₀) := fun s => by
      nlinarith only [hx₀.1, hx₀.2, Real.exp_pos (2 * s)]
    have hrk_Ioo : ∀ s : ℝ, rk x₀ s ∈ Set.Ioo (-1 : ℝ) 1 := fun s => by
      have hd := hden_pos s; dsimp [rk]; rw [Set.mem_Ioo, lt_div_iff₀ hd, div_lt_iff₀ hd]
      exact ⟨by nlinarith only [hx₀.1, Real.exp_pos (2 * s)], by nlinarith only [hx₀.2]⟩
    let γ : ℝ → Euc5 := fun s => insertCoord k (expScale4 k s w, rk x₀ s)
    have hγ0 : γ 0 = insertCoord k (w, x₀) := by
      dsimp [γ, rk]; rw [expScale4_zero, mul_zero, Real.exp_zero, mul_one]; congr 1; congr 1; ring
    have hγ_tgt : ∀ s ∈ Set.Icc a_t b_t, γ s ∈ ψ_ch.target := fun s hs => by
      rw [hψ_tgt]; dsimp [γ]; rw [dropCoord_insertCoord, insertCoord_apply_same]
      exact ⟨(hw_bd s hs).trans_lt (by linarith only [hRout_lt_Rch, hRout_pos]),
        by rw [abs_lt]; exact ⟨by linarith only [(hrk_Ioo s).1, hδx_pos], by linarith only [(hrk_Ioo s).2, hδx_pos]⟩⟩
    have hγ_d : ∀ s : ℝ, HasDerivAt γ (modelMorseVF k (γ s)) s := fun s => by
      have hw_d : HasDerivAt (fun u => expScale4 k u w)
          ((-2 : ℝ) • projU4 k (expScale4 k s w) + (2 : ℝ) • projV4 k (expScale4 k s w)) s := by
        have hu : HasDerivAt (fun u => Real.exp (-2 * u) • projU4 k w) ((-2 * Real.exp (-2 * s)) • projU4 k w) s := by
          have h1 := (((hasDerivAt_id s).const_mul (-2)).exp).smul_const (projU4 k w)
          exact h1.congr_deriv (by dsimp only [id]; congr 1; ring)
        have hv : HasDerivAt (fun u => Real.exp (2 * u) • projV4 k w) ((2 * Real.exp (2 * s)) • projV4 k w) s := by
          have h1 := (((hasDerivAt_id s).const_mul 2).exp).smul_const (projV4 k w)
          exact h1.congr_deriv (by dsimp only [id]; congr 1; ring)
        have hsum : HasDerivAt (fun u => expScale4 k u w)
            ((-2 * Real.exp (-2 * s)) • projU4 k w + (2 * Real.exp (2 * s)) • projV4 k w) s := hu.add hv
        refine hsum.congr_deriv ?_
        dsimp [expScale4]; rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul,
          projU4_projU4, projU4_projV4, projV4_projU4, projV4_projV4, smul_zero, smul_zero, add_zero, zero_add, smul_smul, smul_smul]
      have he : HasDerivAt (fun u => (1 + x₀) * Real.exp (2 * u)) (2 * (1 + x₀) * Real.exp (2 * s)) s := by
        have h1 := (((hasDerivAt_id s).const_mul 2).exp).const_mul (1 + x₀)
        exact h1.congr_deriv (by dsimp only [id]; ring)
      have hd1 : HasDerivAt (rk x₀) (1 - (rk x₀ s) ^ 2) s := by
        have hd := (he.sub_const (1 - x₀)).div (he.add_const (1 - x₀)) (hden_pos s).ne'
        exact hd.congr_deriv (by dsimp [rk]; field_simp [(hden_pos s).ne']; ring)
      have hcomp := (insertCoord k).hasFDerivAt.comp_hasDerivAt s (hw_d.prodMk hd1)
      refine hcomp.congr_deriv ?_
      ext i
      by_cases hik : i = k
      · subst hik; simp [γ, modelMorseVF, insertCoord_apply_same, lt_irrefl]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
        dsimp [γ, modelMorseVF]; rw [insertCoord_apply_succAbove, insertCoord_apply_succAbove]
        by_cases hlt : j.1 < k.1
        · have hj1 : (k.succAbove j).1 < k.1 := by rw [Fin.succAbove_of_castSucc_lt k j (by exact hlt)]; exact hlt
          simp [hj1, projU4, projV4, hlt, not_le.mpr hlt]
        · have hj1 : ¬ (k.succAbove j).1 < k.1 := by rw [Fin.succAbove_of_le_castSucc k j (by exact not_lt.mp hlt)]; change ¬ (j.1 + 1 < k.1); omega
          simp [hj1, k.succAbove_ne j, projU4, projV4, hlt, not_lt.mp hlt]
    have hc_cont : ContinuousOn (fun s => ψ_ch.symm (γ s)) (Set.Icc a_t b_t) :=
      ψ_ch.continuousOn_symm.comp (fun s _ => (hγ_d s).continuousAt.continuousWithinAt) hγ_tgt
    have hc_ic : D.X_str_cut.IsIntegralCurve (fun s => ψ_ch.symm (γ s)) (Set.Ioo a_t b_t) := by
      refine ⟨hc_cont.mono Set.Ioo_subset_Icc_self, fun s hs e he hmem => ?_⟩
      have hsI : s ∈ Set.Icc a_t b_t := ⟨hs.1.le, hs.2.le⟩
      have hψ_cd := contMDiffOn_symm_of_mem_maximalAtlas hψ_ma
      have he_cd := contMDiffOn_of_mem_maximalAtlas he
      have htrans_cd : ContDiffAt ℝ ∞ (e ∘ ψ_ch.symm) (γ s) :=
        ((he_cd.contMDiffAt (e.open_source.mem_nhds hmem)).comp (γ s)
          (hψ_cd.contMDiffAt (ψ_ch.open_target.mem_nhds (hγ_tgt s hsI)))).contDiffAt
      have hd_comp := (htrans_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (hγ_d s)
      have hvec : fderiv ℝ (e ∘ ψ_ch.symm) (γ s) (modelMorseVF k (γ s)) = chartVec e D.X_str_cut.toFun (e (ψ_ch.symm (γ s))) := by
        rw [← hψ_X _ (hγ_tgt s hsI)]; unfold chartVec tangentSpaceCastModel
        change fderiv ℝ (e ∘ ψ_ch.symm) (γ s)
            (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ψ_ch (ψ_ch.symm (γ s)) (D.X_str.toFun (ψ_ch.symm (γ s)))) =
          mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e (e.symm (e (ψ_ch.symm (γ s)))) (D.X_str_cut.toFun (e.symm (e (ψ_ch.symm (γ s)))))
        rw [e.left_inv hmem, D.hXstrcut_eq _ (hψ_W₀ (ψ_ch.map_target (hγ_tgt s hsI)))]
        have hmf : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (e ∘ ψ_ch.symm) (γ s) = fderiv ℝ (e ∘ ψ_ch.symm) _ := mfderiv_model_eq_fderiv _ _
        rw [← hmf]
        have hd_ef : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (e ∘ ψ_ch.symm) (ψ_ch (ψ_ch.symm (γ s))) := by
          rw [ψ_ch.right_inv (hγ_tgt s hsI)]
          exact (htrans_cd.differentiableAt (by simp)).mdifferentiableAt
        have hd_ψ : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ψ_ch (ψ_ch.symm (γ s)) :=
          ((contMDiffOn_of_mem_maximalAtlas hψ_ma).contMDiffAt
            (ψ_ch.open_source.mem_nhds (ψ_ch.map_target (hγ_tgt s hsI)))).mdifferentiableAt (by simp)
        have hcomp := mfderiv_comp (I := 𝓘(ℝ, Euc5)) (I' := 𝓘(ℝ, Euc5)) (I'' := 𝓘(ℝ, Euc5)) (ψ_ch.symm (γ s)) hd_ef hd_ψ
        rw [ψ_ch.right_inv (hγ_tgt s hsI)] at hcomp
        have hev : ((e ∘ ψ_ch.symm) ∘ ψ_ch) =ᶠ[𝓝 (ψ_ch.symm (γ s))] e :=
          Filter.eventually_of_mem (ψ_ch.open_source.mem_nhds (ψ_ch.map_target (hγ_tgt s hsI))) fun z hz => by
            change e (ψ_ch.symm (ψ_ch z)) = e z; rw [ψ_ch.left_inv hz]
        have heq : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ((e ∘ ψ_ch.symm) ∘ ψ_ch) (ψ_ch.symm (γ s)) =
            mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e (ψ_ch.symm (γ s)) := hev.mfderiv_eq
        rw [heq] at hcomp
        exact (congrArg (fun L => L (D.X_str.toFun (ψ_ch.symm (γ s)))) hcomp).symm
      exact hd_comp.congr_deriv hvec
    rcases eq_or_lt_of_le (ha.trans hb) with h0 | hlt
    · intro t ht; have : t = 0 := le_antisymm (ht.2.trans (by linarith only [ha, hb, h0])) ((by linarith only [ha, hb, h0] : 0 ≤ a_t).trans ht.1)
      subst this; rw [D.hΦs0, expScale4_zero, show rk x₀ 0 = x₀ by dsimp [rk]; rw [mul_zero, Real.exp_zero, mul_one]; ring]
      exact ⟨rfl, hψ_W₀ (ψ_ch.map_target (by simpa [hγ0] using hγ_tgt 0 ht)), hx₀⟩
    · have hflow := flow_eq_of_isIntegralCurve_Icc D.hΦs0 D.hΦs_add D.hΦs_sm.continuous D.hΦs_curve hlt hc_cont hc_ic
        (t_start := 0) (x := ψ_ch.symm (γ a_t)) (by rw [D.hΦs0])
      have h0eq : D.Φ_str (-a_t) (ψ_ch.symm (γ a_t)) = ψ_ch.symm (insertCoord k (w, x₀)) := by
        have := hflow 0 ⟨ha, hb⟩; rwa [zero_add, zero_sub, hγ0] at this
      have hBa : D.Φ_str a_t (ψ_ch.symm (insertCoord k (w, x₀))) = ψ_ch.symm (γ a_t) := by
        rw [← h0eq, D.hΦs_add, add_neg_cancel, D.hΦs0]
      intro t ht
      have hEq : D.Φ_str t (ψ_ch.symm (insertCoord k (w, x₀))) = ψ_ch.symm (γ t) := by
        calc D.Φ_str t (ψ_ch.symm (insertCoord k (w, x₀))) = D.Φ_str ((t - a_t) + a_t) _ := by congr 1; ring
          _ = D.Φ_str (t - a_t) (D.Φ_str a_t _) := (D.hΦs_add _ _ _).symm
          _ = D.Φ_str (t - a_t) (ψ_ch.symm (γ a_t)) := by rw [hBa]
          _ = ψ_ch.symm (γ t) := by have := hflow t ht; rwa [zero_add] at this
      exact ⟨hEq, hEq ▸ hψ_W₀ (ψ_ch.map_target (hγ_tgt t ht)), hrk_Ioo t⟩
  -- Step 4: Build compact `C_fwd` & `C_bwd` and prove EVERY point transits avoiding `S_core`!
  let L_mod : ℝ := 1 + 3 * δ_box / 4
  let L_box : ℝ := 1 + 2 * δ_box / 3
  let S_core : Set M := ψ_ch.symm '' {y : Euc5 | dropCoord k y = 0 ∧ |y k| ≤ L_box}
  let B_fwd : Set Euc5 := {y : Euc5 | projU4 k (dropCoord k y) = 0 ∧
    ((y k = -L_mod ∧ ‖projV4 k (dropCoord k y)‖ ≤ R_out) ∨
     (‖projV4 k (dropCoord k y)‖ = R_out ∧ |y k| ≤ L_mod))}
  let B_bwd : Set Euc5 := {y : Euc5 | projV4 k (dropCoord k y) = 0 ∧
    ((y k = L_mod ∧ ‖projU4 k (dropCoord k y)‖ ≤ R_out) ∨
     (‖projU4 k (dropCoord k y)‖ = R_out ∧ |y k| ≤ L_mod))}
  have hBfwd_sub : B_fwd ⊆ ψ_ch.target := fun y hy => by
    rw [hψ_tgt]
    have hdn : ‖dropCoord k y‖ ≤ R_out := by
      have h1 : dropCoord k y = projV4 k (dropCoord k y) := by have h := projU4_add_projV4 k (dropCoord k y); rw [hy.1, zero_add] at h; exact h.symm
      rw [h1]; exact hy.2.elim (fun h => h.2) (fun h => h.1.le)
    refine ⟨hdn.trans_lt (by linarith only [hRout_lt_Rch, hRout_pos]), ?_⟩
    rcases hy.2 with ⟨heq, _⟩ | ⟨_, hle⟩
    · rw [heq, abs_neg, abs_of_pos (by dsimp [L_mod]; linarith only [hδbox_pos])]; dsimp [L_mod]; linarith only [hδbox_pos, hδbox_le_x]
    · exact hle.trans_lt (by dsimp [L_mod]; linarith only [hδbox_pos, hδbox_le_x])
  have hBbwd_sub : B_bwd ⊆ ψ_ch.target := fun y hy => by
    rw [hψ_tgt]
    have hdn : ‖dropCoord k y‖ ≤ R_out := by
      have h1 : dropCoord k y = projU4 k (dropCoord k y) := by have h := projU4_add_projV4 k (dropCoord k y); rw [hy.1, add_zero] at h; exact h.symm
      rw [h1]; exact hy.2.elim (fun h => h.2) (fun h => h.1.le)
    refine ⟨hdn.trans_lt (by linarith only [hRout_lt_Rch, hRout_pos]), ?_⟩
    rcases hy.2 with ⟨heq, _⟩ | ⟨_, hle⟩
    · rw [heq, abs_of_pos (by dsimp [L_mod]; linarith only [hδbox_pos])]; dsimp [L_mod]; linarith only [hδbox_pos, hδbox_le_x]
    · exact hle.trans_lt (by dsimp [L_mod]; linarith only [hδbox_pos, hδbox_le_x])
  have hBfwd_cpt : IsCompact B_fwd := by
    have hcl : IsClosed B_fwd :=
      (isClosed_eq ((projU4 k).continuous.comp (dropCoord k).continuous) continuous_const).inter
        (((isClosed_eq (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous continuous_const).inter
            (isClosed_le (continuous_norm.comp ((projV4 k).continuous.comp (dropCoord k).continuous)) continuous_const)).union
          ((isClosed_eq (continuous_norm.comp ((projV4 k).continuous.comp (dropCoord k).continuous)) continuous_const).inter
            (isClosed_le (continuous_abs.comp (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous) continuous_const)))
    refine (isCompact_closedBall (0 : Euc5) (R_out + L_mod)).of_isClosed_subset hcl fun y hy => ?_
    rw [Metric.mem_closedBall, dist_zero_right, ← insertCoord_dropCoord k y]
    have hdn : ‖dropCoord k y‖ ≤ R_out := by
      have h1 : dropCoord k y = projV4 k (dropCoord k y) := by have h := projU4_add_projV4 k (dropCoord k y); rw [hy.1, zero_add] at h; exact h.symm
      rw [h1]; exact hy.2.elim (fun h => h.2) (fun h => h.1.le)
    have hkn : |y k| ≤ L_mod := by
      rcases hy.2 with ⟨heq, _⟩ | ⟨_, hle⟩
      · rw [heq, abs_neg, abs_of_pos (by dsimp [L_mod]; linarith only [hδbox_pos])]
      · exact hle
    exact (norm_insertCoord_le k _ _).trans (by linarith only [hdn, hkn])
  have hBbwd_cpt : IsCompact B_bwd := by
    have hcl : IsClosed B_bwd :=
      (isClosed_eq ((projV4 k).continuous.comp (dropCoord k).continuous) continuous_const).inter
        (((isClosed_eq (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous continuous_const).inter
            (isClosed_le (continuous_norm.comp ((projU4 k).continuous.comp (dropCoord k).continuous)) continuous_const)).union
          ((isClosed_eq (continuous_norm.comp ((projU4 k).continuous.comp (dropCoord k).continuous)) continuous_const).inter
            (isClosed_le (continuous_abs.comp (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous) continuous_const)))
    refine (isCompact_closedBall (0 : Euc5) (R_out + L_mod)).of_isClosed_subset hcl fun y hy => ?_
    rw [Metric.mem_closedBall, dist_zero_right, ← insertCoord_dropCoord k y]
    have hdn : ‖dropCoord k y‖ ≤ R_out := by
      have h1 : dropCoord k y = projU4 k (dropCoord k y) := by have h := projU4_add_projV4 k (dropCoord k y); rw [hy.1, add_zero] at h; exact h.symm
      rw [h1]; exact hy.2.elim (fun h => h.2) (fun h => h.1.le)
    have hkn : |y k| ≤ L_mod := by
      rcases hy.2 with ⟨heq, _⟩ | ⟨_, hle⟩
      · rw [heq, abs_of_pos (by dsimp [L_mod]; linarith only [hδbox_pos])]
      · exact hle
    exact (norm_insertCoord_le k _ _).trans (by linarith only [hdn, hkn])
  let C_fwd : Set M := ψ_ch.symm '' B_fwd
  let C_bwd : Set M := ψ_ch.symm '' B_bwd
  have hCfwd_cpt : IsCompact C_fwd := hBfwd_cpt.image_of_continuousOn (ψ_ch.continuousOn_symm.mono hBfwd_sub)
  have hCbwd_cpt : IsCompact C_bwd := hBbwd_cpt.image_of_continuousOn (ψ_ch.continuousOn_symm.mono hBbwd_sub)
  -- Helper: `F (ψ_ch.symm y) > F p + (mobiusSP s_p' T_big (-L_box))²` on `B_fwd`,
  -- and `F (ψ_ch.symm y) < F q - (mobiusSQ (s_q'/5) T_big L_box)²` on `B_bwd`!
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
            have hc2 : c_mob ≤ Real.exp T_big * R_out / 2 := min_le_right _ _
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
          have hc1 : c_mob ≤ s_p' / 2 := (min_le_left _ _).trans (min_le_left _ _)
          linarith only [hle_m, hmobSP_box, hc1]
        rw [← sq_abs (mobiusSP s_p' T_big (-L_box))]
        nlinarith only [hFgt, hlt_m, abs_nonneg (mobiusSP s_p' T_big (-L_box)), hsp'_pos]
    linarith only [hFx_le, hFy_gt]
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
            have hc2 : c_mob ≤ Real.exp T_big * R_out / 2 := min_le_right _ _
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
          have hc1 : c_mob ≤ s_q' / 10 := (min_le_left _ _).trans (min_le_right _ _)
          linarith only [hle_m, hmobSQ_box, hc1]
        rw [← sq_abs (mobiusSQ (s_q' / 5) T_big L_box)]
        nlinarith only [hFlt, hlt_m, abs_nonneg (mobiusSQ (s_q' / 5) T_big L_box), hsq'_pos]
    linarith only [hFx_ge, hFy_lt]
  -- Now prove EVERY `z ∈ C_fwd` transits forward under `D.Φ_str` to `{b < F}` avoiding `S_core`!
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
              exact mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos (by dsimp [L_mod]; linarith only [hδbox_pos]) (by dsimp [L_mod]; linarith only [hδbox_pos]))
            exact ⟨fun h0 => hneg.ne (by rw [h0]; rfl), fun ⟨_, hp⟩ => by linarith only [hneg, hp]⟩
          · have hne_d : dropCoord k z_p ≠ 0 := by
              dsimp [z_p]; rw [dropCoord_insertCoord]
              intro h0
              have h1 : dropCoord k y = 0 := (smul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne'
              rw [h1, map_zero, norm_zero] at heqR; linarith only [heqR, hRout_pos]
            exact ⟨fun h0 => hne_d (by rw [h0, map_zero]), fun ⟨hd, _⟩ => hne_d hd⟩
        exact transit_forward_Wu_p_5d hF hW₀_open hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve hrp hrq hsp'_pos hsp'_lt hsq'_pos hsq'_lt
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
              have h1 := mul_le_mul_of_nonneg_left he_ge (show 0 ≤ (1 - y k) * Real.exp (2 * (-t_bk)) * Real.exp (-(T_big + 1)) by positivity)
              have h2 : (1 - y k) * Real.exp (2 * (-t_bk)) * Real.exp (-(T_big + 1)) * (((1 + y k) / (1 - y k)) * Real.exp (T_big + 1)) =
                  (1 + y k) * Real.exp (2 * (-t_bk)) := by
                have hexp1 : Real.exp (-(T_big + 1)) * Real.exp (T_big + 1) = 1 := by rw [← Real.exp_add]; simp
                field_simp [(show 1 - y k ≠ 0 by linarith only [hyIoo.2])]; linear_combination (1 + y k) * Real.exp (2 * (-t_bk)) * hexp1
              have h3 : (1 - y k) * Real.exp (2 * (-t_bk)) * Real.exp (-(T_big + 1)) * Real.exp (2 * t_bk) = (1 - y k) * Real.exp (-(T_big + 1)) := by
                linear_combination (1 - y k) * Real.exp (-(T_big + 1)) * hprod
              linarith only [h1, h2, h3]
            have hden : 0 < (1 + y k) * Real.exp (2 * (-t_bk)) + (1 - y k) := by nlinarith only [hyIoo.1, hyIoo.2, Real.exp_pos (2 * (-t_bk))]
            have hth := (tanh_ratio_identities T_big).2.2.1
            have hI := (tanh_ratio_identities T_big).1
            dsimp [rk]; rw [div_lt_iff₀ hden]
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
            rw [h1]; congr 1; ring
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
            transit_forward_Wu_p_5d hF hW₀_open hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve hrp hrq hsp'_pos hsp'_lt hsq'_pos hsq'_lt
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
          · exact (hmobSQ_hi (y k) ⟨hge1, hy.2.elim (fun h => by rw [h.1]; dsimp [L_mod]; linarith only [hδbox_pos, hδbox_le_hi]) (fun h => by linarith only [(abs_le.mp h.2).2, hδbox_pos, hδbox_le_hi])⟩).trans (by linarith only [hsq'_pos])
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
              exact mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos (by dsimp [L_mod]; linarith only [hδbox_pos]) (by dsimp [L_mod]; linarith only [hδbox_pos]))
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
              rw [norm_sq_insertCoord, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, mul_pow, sq_abs]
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
            dsimp [rk]; rw [lt_div_iff₀ hden]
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
            rw [h1]; congr 1; ring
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
  let ρ : ℝ := min (min ρ_fwd ρ_bwd) (min (R_out / 4) (min (ε_f / 2) (ε_b / 2)))
  have hρ_pos : 0 < ρ := lt_min (lt_min hρfwd_pos hρbwd_pos) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hρ_lt_Rout : 2 * ρ < R_out := by
    have : ρ ≤ R_out / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith only [this, hRout_pos]
  have hρ_lt_Rch : 2 * ρ < R_ch := by linarith only [hρ_lt_Rout, hRout_lt_Rch, hRout_pos]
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
              · subst hik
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
            have h2 : ρ ≤ ε_f / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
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
      obtain ⟨T_u, hTu_pos, hTu_stay, hTu_Fb⟩ := hUfwd_tr ρ hρ_pos ((min_le_left _ _).trans (min_le_left _ _)) (ψ_ch.symm y_e) hye_U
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
              · subst hik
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
            have h2 : ρ ≤ ε_b / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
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
      obtain ⟨T_u, hTu_pos, hTu_stay, hTu_Fa⟩ := hUbwd_tr ρ hρ_pos ((min_le_left _ _).trans (min_le_right _ _)) (ψ_ch.symm y_e) hye_U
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
            rw [projU4_apply, if_pos hi, dropCoord_apply_coord]; congr 1
            rw [Fin.succAbove_of_castSucc_lt k ⟨i.1, by omega⟩ (by exact hi)]; ext; rfl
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
              rw [projU4_apply, if_pos hilt, dropCoord_apply_coord]; congr 1
              rw [Fin.succAbove_of_castSucc_lt k ⟨i.1, by omega⟩ (by exact hilt)]; ext; rfl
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
