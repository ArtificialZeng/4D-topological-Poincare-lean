import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_CancelLocalPart4A

set_option maxSynthPendingDepth 3

noncomputable section


namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace Classical

private abbrev Euc4 := Poincare4DModern.DiffTop.Euc 4
private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

section Part4LocalMilnorCancelB

lemma euc5_single_apply (k i : Fin 5) (x : ℝ) :
    (EuclideanSpace.single k x : Euc5) i = if i = k then x else 0 := by
  simp only [EuclideanSpace.single, PiLp.single_apply, Pi.single_apply]

lemma dropCoord_apply_coord (k : Fin 5) (y : Euc5) (j : Fin 4) :
    dropCoord k y j = y (k.succAbove j) := rfl

lemma strictMono_tanh : StrictMono Real.tanh := by
  intro a b hab
  have h : ∀ t : ℝ, Real.tanh t = 1 - 2 / (Real.exp (2 * t) + 1) := fun t => by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, two_mul, Real.exp_add]
    have hp : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    have h1 : Real.exp t + (Real.exp t)⁻¹ ≠ 0 := by positivity
    have h2 : Real.exp t * Real.exp t + 1 ≠ 0 := by positivity
    field_simp [hp, h1, h2]; ring
  rw [h a, h b]
  have he : Real.exp (2 * a) < Real.exp (2 * b) := Real.exp_lt_exp.mpr (by linarith)
  have hdiv : 2 / (Real.exp (2 * b) + 1) < 2 / (Real.exp (2 * a) + 1) :=
    div_lt_div_of_pos_left two_pos (by positivity) (by linarith)
  linarith

noncomputable def cancelExpScale4CLE (k : Fin 5) (t : ℝ) : Euc4 ≃L[ℝ] Euc4 :=
  { toFun := expScale4 k t, invFun := expScale4 k (-t),
    map_add' := fun a b => by dsimp [expScale4]; simp only [map_add, smul_add]; abel,
    map_smul' := fun r a => by dsimp [expScale4]; simp only [map_smul, smul_add]; rw [smul_comm r (Real.exp _), smul_comm r (Real.exp _)],
    left_inv := fun a => by rw [expScale4_add, neg_add_cancel, expScale4_zero],
    right_inv := fun a => by rw [expScale4_add, add_neg_cancel, expScale4_zero],
    continuous_toFun := (contDiff_expScale4 k).continuous.comp (continuous_const.prodMk continuous_id),
    continuous_invFun := (contDiff_expScale4 k).continuous.comp (continuous_const.prodMk continuous_id) }

lemma cancelExpScale4CLE_apply (k : Fin 5) (t : ℝ) (w : Euc4) :
    cancelExpScale4CLE k t w = expScale4 k t w := rfl

lemma cancelExpScale4CLE_symm_apply (k : Fin 5) (t : ℝ) (w : Euc4) :
    (cancelExpScale4CLE k t).symm w = expScale4 k (-t) w := rfl

/-- **Backward Transit of `W^s_X(q) \ ({q} ∪ γ₀)` under `D.Φ_str` (`transit_backward_Ws_q_5d`)**:
Every point `z = D.φ_q'.symm y` on the local stable manifold of `q` away from `q` and the positive
connecting ray `γ₀` (with `y k ≤ s_q / 5`) flows backward under `D.Φ_str` inside `W₀` to `{F < a}`! -/
lemma transit_backward_Ws_q_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X X_cut₀ : SmoothVectorField 5 M} {W₀ : Set M} (hW₀_open : IsOpen W₀)
    (hXcut₀_eq : ∀ x ∈ W₀, X_cut₀.toFun x = X.toFun x)
    {Φ₀ : ℝ → M → M}
    (hΦ₀0 : ∀ x, Φ₀ 0 x = x) (hΦ₀_add : ∀ s t x, Φ₀ s (Φ₀ t x) = Φ₀ (s + t) x)
    (hΦ₀_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ₀))
    (hΦ₀_curve : ∀ x, X_cut₀.IsIntegralCurve (fun t => Φ₀ t x) Set.univ)
    {k : Fin 5} {p q : M} {a r_p r_q s_p s_q T₀ : ℝ}
    (hrp : 0 < r_p) (hrq : 0 < r_q)
    (hsp : 0 < s_p) (hsp_lt : s_p < r_p / 4)
    (hsq : 0 < s_q) (hsq_lt : s_q < r_q / 5)
    (hFpq_lt : F p + r_p ^ 2 < F q - r_q ^ 2)
    (hX_nn : ∀ x ∈ W₀, 0 ≤ X.lieDeriv F x)
    {φ_p φ_q : OpenPartialHomeomorph M Euc5}
    (hφp_ma : φ_p ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hφq_ma : φ_q ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hcb_p : Metric.closedBall (0 : Euc5) r_p ⊆ φ_p.target)
    (hcb_q : Metric.closedBall (0 : Euc5) r_q ⊆ φ_q.target)
    (hφp_W₀ : φ_p.symm '' Metric.closedBall (0 : Euc5) r_p ⊆ W₀)
    (hφq_W₀ : φ_q.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ W₀)
    (hφpq_disj : Disjoint (φ_p.symm '' Metric.closedBall (0 : Euc5) r_p)
      (φ_q.symm '' Metric.closedBall (0 : Euc5) r_q))
    (hφp_F : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, F (φ_p.symm y) = F p + morseQuad k.1 5 y)
    (hφq_F : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, F (φ_q.symm y) = F q + morseQuad (k.1 + 1) 5 y)
    (hφp_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, chartVec φ_p X.toFun y = morseGrad2 k.1 y)
    (hφq_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, chartVec φ_q X.toFun y = morseGrad2 (k.1 + 1) y)
    (D : FourBandStraightenData F X X_cut₀ W₀ Φ₀ k q r_p r_q s_p s_q T₀ φ_p φ_q)
    (B : FourBandBackData D)
    (hSs_q_transit : ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q / 4),
      projV4 k (dropCoord k y) = 0 → ¬ (dropCoord k y = 0 ∧ 0 < y k) →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ t (φ_q.symm y) ∈ W₀) ∧ F (Φ₀ (-T) (φ_q.symm y)) < a)
    (hU_sp_transit : ∀ y ∈ Metric.closedBall (0 : Euc5) (7 * r_p / 8),
      ‖projU4 k (dropCoord k y)‖ = 3 * r_p / 4 →
      ‖projV4 k (dropCoord k y)‖ ≤ s_p → |y k| ≤ s_p →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ t (φ_p.symm y) ∈ W₀) ∧ F (Φ₀ (-T) (φ_p.symm y)) < a)
    {y : Euc5} (hy_cb : y ∈ Metric.closedBall (0 : Euc5) (3 * r_q / 4))
    (hy_v : projV4 k (dropCoord k y) = 0) (hy_ne : y ≠ 0)
    (hy_notγ : ¬ (dropCoord k y = 0 ∧ 0 < y k)) (hy_kle : y k ≤ s_q / 5) :
    ∃ T_b > 0, (∀ t ∈ Set.Icc (-T_b) (0 : ℝ), D.Φ_str t (D.φ_q'.symm y) ∈ W₀) ∧
      F (D.Φ_str (-T_b) (D.φ_q'.symm y)) < a := by
  classical
  have hφq'_W₀ : D.φ_q'.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ W₀ := by
    rw [D.hφq'_img_cb r_q hrq]; exact hφq_W₀
  have hS5_norm : ∀ z : Euc5, ‖signFlip5 k D.su D.sv z‖ = ‖z‖ := fun z => by
    have hsq' : ‖signFlip5 k D.su D.sv z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖if i.1 = 0 ∧ D.su ∧ 0 < k.1 then -z i else if i.1 = 4 ∧ D.sv ∧ k.1 < 4 then -z i else z i‖ ^ 2 = ‖z i‖ ^ 2
      split_ifs <;> simp
    nlinarith only [hsq', norm_nonneg (signFlip5 k D.su D.sv z), norm_nonneg z]
  have hKstr_ratio : ∀ z ∈ D.K_str, ∃ yK ∈ Metric.ball (0 : Euc5) (r_q / 2),
      z = D.φ_q'.symm yK ∧ s_q < yK k ∧ s_q * ‖projU4 k (dropCoord k yK)‖ ≤ D.R_cap * yK k := by
    intro z hz; rw [D.hKstr_eq] at hz
    have hband : ∀ {R a' b' : ℝ}, 0 < R → R ≤ D.R_cap → -(1 / 4 : ℝ) < a' → b' < 0 →
        z ∈ D.φ_q'.symm '' (γqMap k s_q '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) R ×ˢ Set.Icc a' b'))) →
        ∃ yK ∈ Metric.ball (0 : Euc5) (r_q / 2), z = D.φ_q'.symm yK ∧ s_q < yK k ∧
          s_q * ‖projU4 k (dropCoord k yK)‖ ≤ D.R_cap * yK k := by
      rintro R a' b' hR hRle ha' hb' ⟨yK, ⟨_, ⟨⟨wK, τK⟩, ⟨hwK, hτK⟩, rfl⟩, rfl⟩, rfl⟩
      refine ⟨_, (D.hγq_tgt_of_band hR hRle ha' hb'.le _ ⟨_, ⟨⟨wK, τK⟩, ⟨hwK, hτK⟩, rfl⟩, rfl⟩).1, rfl, ?_, ?_⟩
      · rw [γqMap_joinLastEuc, insertCoord_apply_same]
        have he : 1 < Real.exp (-2 * τK) := Real.one_lt_exp_iff.mpr (by linarith only [hτK.2, hb'])
        nlinarith only [he, hsq]
      · rw [γqMap_joinLastEuc, dropCoord_insertCoord, insertCoord_apply_same]
        dsimp [expScale4]; rw [map_add, map_smul, map_smul, projU4_projU4, projU4_projV4, smul_zero, add_zero,
          norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hwR : ‖projU4 k wK‖ ≤ D.R_cap := ((norm_projU4_le k wK).trans (by rwa [Metric.mem_closedBall, dist_zero_right] at hwK)).trans hRle
        have h1 : s_q * (Real.exp (-2 * τK) * ‖projU4 k wK‖) = (s_q * Real.exp (-2 * τK)) * ‖projU4 k wK‖ := by ring
        rw [h1]; nlinarith only [hwR, mul_pos hsq (Real.exp_pos (-2 * τK))]
    rcases hz with ((m1 | m2) | m3) | m4
    · rw [D.hK₁_eq'] at m1; exact hband D.hR₁_pos D.hR₁_lt.le (by norm_num) (by norm_num) m1
    · rw [D.hK₂_eq] at m2; exact hband D.hR₂_pos D.hR₂_lt.le (by norm_num) (by norm_num) m2
    · rw [D.hK₃_eq] at m3; exact hband D.hR₃_pos D.hR₃_lt.le (by norm_num) (by norm_num) m3
    · rw [D.hK₄_eq] at m4; exact hband (mul_pos two_pos D.hreq0_pos) D.hreq0_cap (by norm_num) (by norm_num) m4
  -- Helper: any point `z_S = φ_q.symm y_S` on `S^s(q) \ γ₀` at radius `3 r_q / 4` transits backward under `D.Φ_str = Φ₀`!
  have hSs_q_str : ∀ y_S ∈ Metric.sphere (0 : Euc5) (3 * r_q / 4),
      projV4 k (dropCoord k y_S) = 0 → ¬ (dropCoord k y_S = 0 ∧ 0 < y_S k) →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), D.Φ_str t (φ_q.symm y_S) ∈ W₀) ∧
        F (D.Φ_str (-T) (φ_q.symm y_S)) < a := by
    intro y_S hyS hyV hyNot
    obtain ⟨T, hT_pos, hT_W₀, hT_Fa⟩ := hSs_q_transit y_S hyS hyV hyNot
    have hyS_lt_K : ∀ z ∈ D.K_str, F (φ_q.symm y_S) < F z := fun z hz => by
      have hK_lo := B.hX₄_F_bounds.2.1 z hz
      have hcbS : y_S ∈ Metric.closedBall (0 : Euc5) r_q := by
        rw [Metric.mem_closedBall, dist_zero_right, show ‖y_S‖ = 3 * r_q / 4 by simpa [Metric.mem_sphere, dist_zero_right] using hyS]
        linarith only [hrq]
      rw [hφq_F y_S hcbS]
      have hmq : morseQuad (k.1 + 1) 5 y_S = -(3 * r_q / 4) ^ 2 := by
        have hgt0 : ∀ i : Fin 5, ¬ (i.1 < k.1 + 1) → y_S i = 0 := fun i hi => by
          have hne : i ≠ k := fun h => hi (by subst h; exact Nat.lt_succ_self _)
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
          have hge : k.1 ≤ j.1 := by
            by_contra hlt; push Not at hlt
            have : (k.succAbove j).1 = j.1 := by rw [Fin.succAbove_of_castSucc_lt k j (by exact hlt)]; rfl
            omega
          have hvj := congrArg (fun v : Euc4 => v j) hyV
          have hprojj : projV4 k (dropCoord k y_S) j = y_S (k.succAbove j) := by rw [projV4_apply, if_neg (not_lt.mpr hge)]; rfl
          rwa [hprojj] at hvj
        rw [morseQuad_eq_sum_ite]
        have h1 : ∑ i : Fin 5, (if i.1 < k.1 + 1 then -(y_S i) ^ 2 else (y_S i) ^ 2) = -‖y_S‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Real.norm_eq_abs, sq_abs]; by_cases hi : i.1 < k.1 + 1
          · simp [hi]
          · simp [hi, hgt0 i hi]
        rw [h1, show ‖y_S‖ = 3 * r_q / 4 by simpa [Metric.mem_sphere, dist_zero_right] using hyS]
      have hexp64 : Real.exp (64 / 100 : ℝ) < 2 := by
        have h1 := Real.exp_bound (x := (64 / 100 : ℝ)) (by norm_num) (n := 4) (by norm_num)
        rw [abs_le] at h1
        norm_num [Finset.sum_range_succ, Nat.factorial] at h1; linarith only [h1.2]
      have hsq2 : s_q ^ 2 * Real.exp (64 / 100) < 2 * (r_q / 5) ^ 2 := by nlinarith only [hexp64, hsq, hsq_lt]
      nlinarith only [hK_lo, hmq, hsq2, D.hRcap_rq, D.hRcap_pos, hrq]
    have hseg_eq : ∀ t ∈ Set.Icc (-T) (0 : ℝ), D.Φ_str t (φ_q.symm y_S) = Φ₀ t (φ_q.symm y_S) :=
      flow_eq_of_avoid_Ioo_5d (fun x hxW hxK => by rw [D.hXstrcut_eq x hxW, D.hXstr_out x hxK, hXcut₀_eq x hxW])
        D.hΦs0 D.hΦs_add hΦ₀_sm.continuous D.hΦs_sm.continuous hΦ₀_curve D.hΦs_curve
        (by linarith only [hT_pos]) (by linarith only [hT_pos]) le_rfl (hΦ₀0 _) fun t ht =>
        ⟨hT_W₀ t ⟨ht.1.le, ht.2.le⟩, fun hk => by
          have hle := flow_mono_F_5d hF hXcut₀_eq hX_nn hΦ₀_curve ht.2.le (fun s hs => hT_W₀ s ⟨ht.1.le.trans hs.1, hs.2⟩)
          rw [hΦ₀0] at hle; linarith only [hle, hyS_lt_K _ hk]⟩
    exact ⟨T, hT_pos, fun t ht => by rw [hseg_eq t ht]; exact hT_W₀ t ht, by rw [hseg_eq (-T) ⟨le_rfl, by linarith only [hT_pos]⟩]; exact hT_Fa⟩
  -- Coordinatewise vanishing for `i > k` on `y`:
  have hy_gt0 : ∀ i : Fin 5, ¬ (i.1 < k.1 + 1) → y i = 0 := fun i hi => by
    have hne : i ≠ k := fun h => hi (by subst h; exact Nat.lt_succ_self _)
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
    have hge : k.1 ≤ j.1 := by
      by_contra hlt; push Not at hlt
      have : (k.succAbove j).1 = j.1 := by rw [Fin.succAbove_of_castSucc_lt k j (by exact hlt)]; rfl
      omega
    have hvj := congrArg (fun v : Euc4 => v j) hy_v
    have hprojj : projV4 k (dropCoord k y) j = y (k.succAbove j) := by rw [projV4_apply, if_neg (not_lt.mpr hge)]; rfl
    rwa [hprojj] at hvj
  have hvec_q : ∀ t : ℝ, (WithLp.toLp 2 fun i : Fin 5 =>
      if i.1 < k.1 + 1 then Real.exp (-2 * t) * y i else Real.exp (2 * t) * y i : Euc5) = Real.exp (-2 * t) • y := fun t => by
    ext i; by_cases hi : i.1 < k.1 + 1
    · simp [hi]
    · simp [hi, hy_gt0 i hi]
  have hnorm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  have hnorm_le : ‖y‖ ≤ 3 * r_q / 4 := by rwa [Metric.mem_closedBall, dist_zero_right] at hy_cb
  -- Split into Case 1 (`y k ≤ 0 ∨ D.R_cap * y k < s_q * ‖projU4 k (dropCoord k y)‖`: radial backward flow avoids `K_str`!)
  -- and Case 2 (`0 < y k ∧ s_q * ‖projU4 k (dropCoord k y)‖ ≤ D.R_cap * y k`: hits `{z_k = s_q}` inside `R_cap` → `trace_backward_Ws_q_5d`!).
  by_cases hCase1 : y k ≤ 0 ∨ D.R_cap * y k < s_q * ‖projU4 k (dropCoord k y)‖
  · let t_rad : ℝ := (1 / 2 : ℝ) * Real.log ((3 * r_q / 4) / ‖y‖)
    have htrad_nn : 0 ≤ t_rad := mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hnorm_pos).mpr hnorm_le))
    have hexp_rad : Real.exp (2 * t_rad) = (3 * r_q / 4) / ‖y‖ := by
      rw [show 2 * t_rad = Real.log ((3 * r_q / 4) / ‖y‖) by dsimp [t_rad]; ring,
        Real.exp_log (div_pos (by positivity) hnorm_pos)]
    have hstay_q : ∀ t ∈ Set.Icc (-t_rad) (0 : ℝ), (WithLp.toLp 2 fun i : Fin 5 =>
        if i.1 < k.1 + 1 then Real.exp (-2 * t) * y i else Real.exp (2 * t) * y i : Euc5) ∈ Metric.closedBall (0 : Euc5) r_q := fun t ht => by
      rw [hvec_q t, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have he : Real.exp (-2 * t) ≤ (3 * r_q / 4) / ‖y‖ := (Real.exp_le_exp.mpr (by linarith only [ht.1])).trans hexp_rad.le
      calc Real.exp (-2 * t) * ‖y‖ ≤ ((3 * r_q / 4) / ‖y‖) * ‖y‖ := mul_le_mul_of_nonneg_right he hnorm_pos.le
        _ = 3 * r_q / 4 := div_mul_cancel₀ _ hnorm_pos.ne'
        _ ≤ r_q := by linarith only [hrq]
    have hΦ0_rad := flow_morseGrad2_chart_5d hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm.continuous hΦ₀_curve
      hrq D.hφq'_ma D.hcb_q' hφq'_W₀ D.hφq'_X (by linarith only [htrad_nn]) le_rfl hstay_q
    have hΦstr_rad : ∀ t ∈ Set.Icc (-t_rad) (0 : ℝ), D.Φ_str t (D.φ_q'.symm y) = D.φ_q'.symm (Real.exp (-2 * t) • y) := fun t ht => by
      have heq := flow_eq_of_avoid_Ioo_5d (fun x hxW hxK => by rw [D.hXstrcut_eq x hxW, D.hXstr_out x hxK, hXcut₀_eq x hxW])
        D.hΦs0 D.hΦs_add hΦ₀_sm.continuous D.hΦs_sm.continuous hΦ₀_curve D.hΦs_curve
        (neg_nonpos.mpr htrad_nn) (neg_nonpos.mpr htrad_nn) le_rfl (hΦ₀0 _) fun s hs => by
        refine ⟨(hΦ0_rad s ⟨hs.1.le, hs.2.le⟩).2, fun hk => ?_⟩
        rw [(hΦ0_rad s ⟨hs.1.le, hs.2.le⟩).1, hvec_q s] at hk
        obtain ⟨yK, hyK_ball, hzEq, hyK_gt, hyK_rat⟩ := hKstr_ratio _ hk
        have hs_cb : Real.exp (-2 * s) • y ∈ Metric.closedBall (0 : Euc5) r_q := by
          have h1 := hstay_q s ⟨hs.1.le, hs.2.le⟩; rwa [hvec_q s] at h1
        have hy_eq := D.φ_q'.symm.injOn (D.hcb_q' hs_cb)
          (D.hcb_q' (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [hrq]) hyK_ball))) hzEq
        have he_pos : 0 < Real.exp (-2 * s) := Real.exp_pos _
        rcases hCase1 with hkle | hrat
        · have hkEq := congrArg (fun v : Euc5 => v k) hy_eq
          change Real.exp (-2 * s) * y k = yK k at hkEq
          nlinarith only [hkEq, hkle, hyK_gt, he_pos, hsq]
        · have hkEq : Real.exp (-2 * s) * y k = yK k := congrArg (fun v : Euc5 => v k) hy_eq
          have huEq : ‖projU4 k (dropCoord k yK)‖ = Real.exp (-2 * s) * ‖projU4 k (dropCoord k y)‖ := by
            rw [← hy_eq, map_smul, map_smul, norm_smul, Real.norm_of_nonneg he_pos.le]
          rw [huEq, ← hkEq] at hyK_rat
          have hmul : Real.exp (-2 * s) * (s_q * ‖projU4 k (dropCoord k y)‖) ≤ Real.exp (-2 * s) * (D.R_cap * y k) := by
            linarith only [hyK_rat]
          nlinarith only [hmul, hrat, he_pos]
      rw [heq t ht, (hΦ0_rad t ht).1, hvec_q t]
    let y_S' : Euc5 := (signFlip5 k D.su D.sv).symm (Real.exp (2 * t_rad) • y)
    have hStep_S : D.Φ_str (-t_rad) (D.φ_q'.symm y) = φ_q.symm y_S' := by
      rw [hΦstr_rad (-t_rad) ⟨le_rfl, by linarith only [htrad_nn]⟩, show -2 * (-t_rad) = 2 * t_rad by ring, D.hφq'_symm]
    have hyS'_sph : y_S' ∈ Metric.sphere (0 : Euc5) (3 * r_q / 4) := by
      rw [Metric.mem_sphere, dist_zero_right]
      have h1 : ‖signFlip5 k D.su D.sv y_S'‖ = ‖y_S'‖ := hS5_norm y_S'
      rw [← h1]; dsimp [y_S']; rw [ContinuousLinearEquiv.apply_symm_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        hexp_rad, div_mul_cancel₀ _ hnorm_pos.ne']
    have hyS'_v : projV4 k (dropCoord k y_S') = 0 := by
      ext j; rw [projV4_apply]
      by_cases hlt : j.1 < k.1
      · simp only [hlt, ↓reduceIte]; rfl
      · simp only [hlt, ↓reduceIte]
        have hge : k ≤ j.castSucc := Fin.le_iff_val_le_val.mpr (not_lt.mp hlt)
        have hgt : ¬ ((k.succAbove j).1 < k.1 + 1) := by
          rw [Fin.succAbove_of_le_castSucc k j hge]; change ¬ (j.1 + 1 < k.1 + 1); omega
        change (if (k.succAbove j).1 = 0 ∧ D.su ∧ 0 < k.1 then -(Real.exp (2 * t_rad) * y (k.succAbove j))
          else if (k.succAbove j).1 = 4 ∧ D.sv ∧ k.1 < 4 then -(Real.exp (2 * t_rad) * y (k.succAbove j))
          else Real.exp (2 * t_rad) * y (k.succAbove j)) = 0
        rw [hy_gt0 _ hgt]; simp
    have hyS'_notγ : ¬ (dropCoord k y_S' = 0 ∧ 0 < y_S' k) := by
      rintro ⟨hd, hk⟩; apply hy_notγ
      have hpos_e : 0 < Real.exp (2 * t_rad) := Real.exp_pos _
      have hk_eq : y_S' k = Real.exp (2 * t_rad) * y k := by
        dsimp [y_S']
        change (if k.1 = 0 ∧ D.su ∧ 0 < k.1 then -(Real.exp (2 * t_rad) * y k)
          else if k.1 = 4 ∧ D.sv ∧ k.1 < 4 then -(Real.exp (2 * t_rad) * y k)
          else Real.exp (2 * t_rad) * y k) = _
        split_ifs with h1 h2
        · omega
        · omega
        · rfl
      refine ⟨?_, pos_of_mul_pos_right (hk_eq ▸ hk) hpos_e.le⟩
      ext j
      have hdj := congrArg (fun v : Euc4 => v j) hd
      have h1 : y_S' (k.succAbove j) = 0 := hdj
      have h2 : (Real.exp (2 * t_rad) • y) (k.succAbove j) = 0 := by
        dsimp [y_S'] at h1
        change (if (k.succAbove j).1 = 0 ∧ D.su ∧ 0 < k.1 then -((Real.exp (2 * t_rad) • y) (k.succAbove j))
          else if (k.succAbove j).1 = 4 ∧ D.sv ∧ k.1 < 4 then -((Real.exp (2 * t_rad) • y) (k.succAbove j))
          else (Real.exp (2 * t_rad) • y) (k.succAbove j)) = 0 at h1
        split_ifs at h1 <;> linarith only [h1]
      change y (k.succAbove j) = 0
      exact (mul_eq_zero.mp (by simpa using h2)).resolve_left hpos_e.ne'
    obtain ⟨T_S, hTS_pos, hTS_W₀, hTS_Fa⟩ := hSs_q_str y_S' hyS'_sph hyS'_v hyS'_notγ
    refine ⟨t_rad + T_S, by linarith only [htrad_nn, hTS_pos], fun t ht => ?_, ?_⟩
    · by_cases c : -t_rad ≤ t
      · rw [hΦstr_rad t ⟨c, ht.2⟩]
        have hs_cb : Real.exp (-2 * t) • y ∈ Metric.closedBall (0 : Euc5) r_q := by
          have h1 := hstay_q t ⟨c, ht.2⟩; rwa [hvec_q t] at h1
        exact hφq'_W₀ ⟨_, hs_cb, rfl⟩
      · rw [show t = (t + t_rad) + (-t_rad) by ring, ← D.hΦs_add, hStep_S]
        exact hTS_W₀ (t + t_rad) ⟨by linarith only [ht.1], by linarith only [c]⟩
    · rw [show -(t_rad + T_S) = (-T_S) + (-t_rad) by ring, ← D.hΦs_add, hStep_S]; exact hTS_Fa
  · -- Case 2: `0 < y k` and `s_q * ‖projU4 k (dropCoord k y)‖ ≤ D.R_cap * y k`!
    push Not at hCase1
    have hyk_pos : 0 < y k := hCase1.1
    have hrat_le : s_q * ‖projU4 k (dropCoord k y)‖ ≤ D.R_cap * y k := hCase1.2
    have hy_Une : projU4 k (dropCoord k y) ≠ 0 := by
      intro hu0; apply hy_notγ; refine ⟨?_, hyk_pos⟩
      rw [← projU4_add_projV4 k (dropCoord k y), hu0, hy_v, add_zero]
    let t_s : ℝ := (1 / 2 : ℝ) * Real.log (s_q / y k)
    have hts_pos : 0 < t_s := mul_pos (by norm_num) (Real.log_pos ((one_lt_div hyk_pos).mpr (by linarith only [hy_kle, hsq])))
    have hexp_ts : Real.exp (2 * t_s) = s_q / y k := by
      rw [show 2 * t_s = Real.log (s_q / y k) by dsimp [t_s]; ring, Real.exp_log (div_pos hsq hyk_pos)]
    let w_end : Euc4 := (s_q / y k) • dropCoord k y
    have hwend_V0 : projV4 k w_end = 0 := by dsimp [w_end]; rw [map_smul, hy_v, smul_zero]
    have hwend_ne : w_end ≠ 0 := by
      intro h0; apply hy_Une
      have h1 := congrArg (projU4 k) h0
      dsimp [w_end] at h1; rw [map_smul, map_zero] at h1
      exact (smul_eq_zero.mp h1).resolve_left (div_pos hsq hyk_pos).ne'
    have hwend_cap : ‖w_end‖ ≤ D.R_cap := by
      have h1 : w_end = projU4 k w_end := by
        have h := projU4_add_projV4 k w_end; rw [hwend_V0, add_zero] at h; exact h.symm
      rw [h1]; dsimp [w_end]; rw [map_smul, norm_smul, Real.norm_of_nonneg (div_pos hsq hyk_pos).le]
      rw [div_mul_eq_mul_div, div_le_iff₀ hyk_pos]; exact hrat_le
    have hstay_ts : ∀ t ∈ Set.Icc (-t_s) (0 : ℝ), (WithLp.toLp 2 fun i : Fin 5 =>
        if i.1 < k.1 + 1 then Real.exp (-2 * t) * y i else Real.exp (2 * t) * y i : Euc5) ∈ Metric.closedBall (0 : Euc5) r_q := fun t ht => by
      rw [hvec_q t, Metric.mem_closedBall, dist_zero_right]
      have hnorm_y : ‖y‖ ≤ ‖projU4 k (dropCoord k y)‖ + y k := by
        have hd_eq : dropCoord k y = projU4 k (dropCoord k y) := by
          have h := projU4_add_projV4 k (dropCoord k y); rw [hy_v, add_zero] at h; exact h.symm
        have h := norm_insertCoord_le k (dropCoord k y) (y k)
        rw [insertCoord_dropCoord, abs_of_pos hyk_pos] at h
        calc ‖y‖ ≤ ‖dropCoord k y‖ + y k := h
          _ = ‖projU4 k (dropCoord k y)‖ + y k := by rw [← hd_eq]
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have he : Real.exp (-2 * t) ≤ s_q / y k := (Real.exp_le_exp.mpr (by linarith only [ht.1])).trans hexp_ts.le
      calc Real.exp (-2 * t) * ‖y‖ ≤ (s_q / y k) * (‖projU4 k (dropCoord k y)‖ + y k) :=
            mul_le_mul he hnorm_y (norm_nonneg _) (div_pos hsq hyk_pos).le
        _ = (s_q / y k) * ‖projU4 k (dropCoord k y)‖ + s_q := by field_simp [hyk_pos.ne']
        _ ≤ D.R_cap + s_q := by
            have h1 : (s_q / y k) * ‖projU4 k (dropCoord k y)‖ ≤ D.R_cap := by
              rw [div_mul_eq_mul_div, div_le_iff₀ hyk_pos]; exact hrat_le
            linarith only [h1]
        _ ≤ r_q := by linarith only [D.hRcap_rq, hsq_lt, hrq]
    have hΦ0_ts := flow_morseGrad2_chart_5d hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm.continuous hΦ₀_curve
      hrq D.hφq'_ma D.hcb_q' hφq'_W₀ D.hφq'_X (by linarith only [hts_pos]) le_rfl hstay_ts
    have hΦstr_ts : ∀ t ∈ Set.Icc (-t_s) (0 : ℝ), D.Φ_str t (D.φ_q'.symm y) = D.φ_q'.symm (Real.exp (-2 * t) • y) := fun t ht => by
      have heq := flow_eq_of_avoid_Ioo_5d (a := -t_s) (b := 0) (fun x hxW hxK => by rw [D.hXstrcut_eq x hxW, D.hXstr_out x hxK, hXcut₀_eq x hxW])
        D.hΦs0 D.hΦs_add hΦ₀_sm.continuous D.hΦs_sm.continuous hΦ₀_curve D.hΦs_curve
        (by linarith only [hts_pos]) (by linarith only [hts_pos]) le_rfl (hΦ₀0 _) fun s hs => by
        refine ⟨(hΦ0_ts s ⟨hs.1.le, hs.2.le⟩).2, fun hk => ?_⟩
        rw [(hΦ0_ts s ⟨hs.1.le, hs.2.le⟩).1, hvec_q s] at hk
        obtain ⟨yK, hyK_ball, hzEq, hyK_gt, _⟩ := hKstr_ratio _ hk
        have hcb_s : Real.exp (-2 * s) • y ∈ Metric.closedBall (0 : Euc5) r_q := by
          have h := hstay_ts s ⟨hs.1.le, hs.2.le⟩; rwa [hvec_q s] at h
        have hy_eq := D.φ_q'.symm.injOn (D.hcb_q' hcb_s)
          (D.hcb_q' (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [hrq]) hyK_ball))) hzEq
        have hkEq : Real.exp (-2 * s) * y k = yK k := congrArg (fun v : Euc5 => v k) hy_eq
        have he_lt : Real.exp (-2 * s) < s_q / y k := (Real.exp_lt_exp.mpr (by linarith only [hs.1])).trans_eq hexp_ts
        have hlt : Real.exp (-2 * s) * y k < s_q := by
          calc Real.exp (-2 * s) * y k < (s_q / y k) * y k := mul_lt_mul_of_pos_right he_lt hyk_pos
            _ = s_q := div_mul_cancel₀ _ hyk_pos.ne'
        linarith only [hkEq, hyK_gt, hlt]
      rw [heq t ht, (hΦ0_ts t ht).1, hvec_q t]
    have hStep_ts : D.Φ_str (-t_s) (D.φ_q'.symm y) = D.φ_q'.symm (insertCoord k (w_end, s_q)) := by
      rw [hΦstr_ts (-t_s) ⟨le_rfl, by linarith only [hts_pos]⟩, show -2 * (-t_s) = 2 * t_s by ring, hexp_ts]
      congr 1; rw [← insertCoord_dropCoord k ((s_q / y k) • y), map_smul]
      congr 1; exact Prod.ext rfl (by change (s_q / y k) * y k = s_q; exact div_mul_cancel₀ _ hyk_pos.ne')
    obtain ⟨T_b, hTb_pos, hTb_W₀, hcase⟩ :=
      trace_backward_Ws_q_5d hF hW₀_open hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve
        hrq hsq hsq_lt hφq_ma hcb_q hφq_W₀ hφq_X D B hwend_cap hwend_V0 hwend_ne
    rcases hcase with ⟨w_0, hw₀_cap, hw₀_V0, hw₀_ne, h18_eq⟩ | ⟨w_p, hwp_sm, hwp_Une, hwp_eq⟩
    · -- Case A: `φ_q.symm y_18` (`F < min_{K_str} F`) → radial backward flow in `φ_q` to `S^s(q) \ γ₀` → `{F < a}`!
      let y_18 : Euc5 := γqMap k s_q (joinLastEuc 4 (w_0, -(18 / 100 : ℝ)))
      have hy18_split : y_18 = insertCoord k (expScale4 k (-(18 / 100 : ℝ)) w_0, s_q * Real.exp (36 / 100 : ℝ)) := by
        dsimp [y_18]; rw [γqMap_joinLastEuc, show (-2 : ℝ) * -(18 / 100 : ℝ) = 36 / 100 by norm_num]
      have hy18_ball : y_18 ∈ Metric.ball (0 : Euc5) (r_q / 2) := by
        have h1 := (D.hγq_tgt_of_band D.hRcap_pos le_rfl (by norm_num) (by norm_num) (γqMap k s_q (joinLastEuc 4 (signFlip4 k D.su D.sv w_0, -(18 / 100 : ℝ))))
          ⟨_, ⟨⟨signFlip4 k D.su D.sv w_0, -(18 / 100 : ℝ)⟩, ⟨by
            have hcb : signFlip4 k D.su D.sv w_0 ∈ signFlip4 k D.su D.sv '' Metric.closedBall (0 : Euc4) D.R_cap :=
              ⟨w_0, by rwa [Metric.mem_closedBall, dist_zero_right], rfl⟩
            rwa [D.hS4_cb] at hcb, ⟨le_rfl, le_rfl⟩⟩, rfl⟩, rfl⟩).1
        rw [Metric.mem_ball, dist_zero_right] at h1 ⊢
        rwa [← hS5_norm y_18, signFlip5_γqMap]
      have hy18_ne : y_18 ≠ 0 := fun h0 => by
        have hk := congrArg (fun v : Euc5 => v k) h0
        rw [hy18_split, insertCoord_apply_same] at hk
        exact (mul_pos hsq (Real.exp_pos _)).ne' hk
      have hy18_v : projV4 k (dropCoord k y_18) = 0 := by
        rw [hy18_split, dropCoord_insertCoord]; dsimp [expScale4]
        rw [map_add, map_smul, map_smul, projV4_projU4, projV4_projV4, hw₀_V0, smul_zero, smul_zero, add_zero]
      have hy18_gt0 : ∀ i : Fin 5, ¬ (i.1 < k.1 + 1) → y_18 i = 0 := fun i hi => by
        have hne : i ≠ k := fun h => hi (by subst h; exact Nat.lt_succ_self _)
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
        have hge : k.1 ≤ j.1 := by
          by_contra hlt; push Not at hlt
          have : (k.succAbove j).1 = j.1 := by rw [Fin.succAbove_of_castSucc_lt k j (by exact hlt)]; rfl
          omega
        have hvj := congrArg (fun v : Euc4 => v j) hy18_v
        have hprojj : projV4 k (dropCoord k y_18) j = y_18 (k.succAbove j) := by rw [projV4_apply, if_neg (not_lt.mpr hge)]; rfl
        rwa [hprojj] at hvj
      have hy18_lt_K : ∀ z ∈ D.K_str, F (φ_q.symm y_18) < F z := fun z hz => by
        have hK_lo := B.hX₄_F_bounds.2.1 z hz
        rw [hφq_F y_18 (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [hrq]) hy18_ball))]
        have hmq : morseQuad (k.1 + 1) 5 y_18 ≤ -(s_q ^ 2 * Real.exp (72 / 100)) := by
          rw [morseQuad_eq_sum_ite]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          simp only [Nat.lt_succ_self, ↓reduceIte]
          have hrest : ∑ i ∈ Finset.univ.erase k, (if i.1 < k.1 + 1 then -(y_18 i) ^ 2 else (y_18 i) ^ 2) ≤ 0 := by
            refine Finset.sum_nonpos fun i _ => ?_
            by_cases hi : i.1 < k.1 + 1
            · simp [hi, sq_nonneg]
            · simp [hi, hy18_gt0 i hi]
          have hyk : (y_18 k) ^ 2 = s_q ^ 2 * Real.exp (72 / 100) := by
            rw [hy18_split, insertCoord_apply_same, mul_pow, ← Real.exp_nat_mul]; congr 2; norm_num
          linarith only [hrest, hyk]
        have hdiff_pos : 0 < s_q ^ 2 * (Real.exp (72 / 100) - Real.exp (64 / 100)) :=
          mul_pos (sq_pos_of_pos hsq) (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num)))
        have hbound := B.hRcap_bounds.2.1
        rw [mul_sub] at hbound hdiff_pos
        linarith only [hK_lo, hmq, hbound, hdiff_pos]
      have hn18_pos : 0 < ‖y_18‖ := norm_pos_iff.mpr hy18_ne
      have hn18_lt : ‖y_18‖ < 3 * r_q / 4 := by
        have : ‖y_18‖ < r_q / 2 := by rwa [Metric.mem_ball, dist_zero_right] at hy18_ball
        linarith only [this, hrq]
      let t_18 : ℝ := (1 / 2 : ℝ) * Real.log ((3 * r_q / 4) / ‖y_18‖)
      have ht18_pos : 0 < t_18 := mul_pos (by norm_num) (Real.log_pos ((one_lt_div hn18_pos).mpr hn18_lt))
      have hexp_18 : Real.exp (2 * t_18) = (3 * r_q / 4) / ‖y_18‖ := by
        rw [show 2 * t_18 = Real.log ((3 * r_q / 4) / ‖y_18‖) by dsimp [t_18]; ring, Real.exp_log (div_pos (by positivity) hn18_pos)]
      have hvec_18 : ∀ t : ℝ, (WithLp.toLp 2 fun i : Fin 5 =>
          if i.1 < k.1 + 1 then Real.exp (-2 * t) * y_18 i else Real.exp (2 * t) * y_18 i : Euc5) = Real.exp (-2 * t) • y_18 := fun t => by
        ext i
        by_cases hi : i.1 < k.1 + 1
        · simp [hi]
        · simp [hi, hy18_gt0 i hi]
      have hstay_18 : ∀ t ∈ Set.Icc (-t_18) (0 : ℝ), (WithLp.toLp 2 fun i : Fin 5 =>
          if i.1 < k.1 + 1 then Real.exp (-2 * t) * y_18 i else Real.exp (2 * t) * y_18 i : Euc5) ∈ Metric.closedBall (0 : Euc5) r_q := fun t ht => by
        rw [hvec_18 t, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        have he : Real.exp (-2 * t) ≤ (3 * r_q / 4) / ‖y_18‖ := (Real.exp_le_exp.mpr (by linarith only [ht.1])).trans hexp_18.le
        calc Real.exp (-2 * t) * ‖y_18‖ ≤ ((3 * r_q / 4) / ‖y_18‖) * ‖y_18‖ := mul_le_mul_of_nonneg_right he hn18_pos.le
          _ = 3 * r_q / 4 := div_mul_cancel₀ _ hn18_pos.ne'
          _ ≤ r_q := by linarith only [hrq]
      have hΦ0_18 := flow_morseGrad2_chart_5d hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm.continuous hΦ₀_curve
        hrq hφq_ma hcb_q hφq_W₀ hφq_X (by linarith only [ht18_pos]) le_rfl hstay_18
      have hΦstr_18 : ∀ t ∈ Set.Icc (-t_18) (0 : ℝ), D.Φ_str t (φ_q.symm y_18) = Φ₀ t (φ_q.symm y_18) :=
        flow_eq_of_avoid_Ioo_5d (fun x hxW hxK => by rw [D.hXstrcut_eq x hxW, D.hXstr_out x hxK, hXcut₀_eq x hxW])
          D.hΦs0 D.hΦs_add hΦ₀_sm.continuous D.hΦs_sm.continuous hΦ₀_curve D.hΦs_curve
          (by linarith only [ht18_pos]) (by linarith only [ht18_pos]) le_rfl (hΦ₀0 _) fun s hs =>
          ⟨(hΦ0_18 s ⟨hs.1.le, hs.2.le⟩).2, fun hk => by
            have hle := flow_mono_F_5d hF hXcut₀_eq hX_nn hΦ₀_curve hs.2.le (fun u hu => (hΦ0_18 u ⟨hs.1.le.trans hu.1, hu.2⟩).2)
            rw [hΦ₀0] at hle; linarith only [hle, hy18_lt_K _ hk]⟩
      let y_18S : Euc5 := Real.exp (2 * t_18) • y_18
      have hy18S_sph : y_18S ∈ Metric.sphere (0 : Euc5) (3 * r_q / 4) := by
        rw [Metric.mem_sphere, dist_zero_right]; dsimp [y_18S]
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hexp_18, div_mul_cancel₀ _ hn18_pos.ne']
      have hy18S_v : projV4 k (dropCoord k y_18S) = 0 := by dsimp [y_18S]; rw [map_smul, map_smul, hy18_v, smul_zero]
      have hy18S_notγ : ¬ (dropCoord k y_18S = 0 ∧ 0 < y_18S k) := fun ⟨hd, _⟩ => by
        dsimp [y_18S] at hd; rw [map_smul] at hd
        have hd0 := (smul_eq_zero.mp hd).resolve_left (Real.exp_pos _).ne'
        rw [hy18_split, dropCoord_insertCoord] at hd0
        have h1 : w_0 = 0 := by
          have := congrArg (expScale4 k (18 / 100 : ℝ)) hd0
          rw [expScale4_add, show (18 / 100 : ℝ) + -(18 / 100 : ℝ) = 0 by ring, expScale4_zero,
            show expScale4 k (18 / 100 : ℝ) 0 = 0 by simp [expScale4]] at this
          exact this
        exact hw₀_ne h1
      obtain ⟨T_S, hTS_pos, hTS_W₀, hTS_Fa⟩ := hSs_q_str y_18S hy18S_sph hy18S_v hy18S_notγ
      have hStep_18 : D.Φ_str (-(t_s + T_b)) (D.φ_q'.symm y) = φ_q.symm y_18 := by
        rw [show -(t_s + T_b) = (-T_b) + (-t_s) by ring, ← D.hΦs_add, hStep_ts]; exact h18_eq
      have hStep_18S : D.Φ_str (-(t_s + T_b + t_18)) (D.φ_q'.symm y) = φ_q.symm y_18S := by
        rw [show -(t_s + T_b + t_18) = (-t_18) + (-(t_s + T_b)) by ring, ← D.hΦs_add, hStep_18,
          hΦstr_18 (-t_18) ⟨le_rfl, by linarith only [ht18_pos]⟩, (hΦ0_18 (-t_18) ⟨le_rfl, by linarith only [ht18_pos]⟩).1,
          hvec_18 (-t_18), show -2 * (-t_18) = 2 * t_18 by ring]
      refine ⟨t_s + T_b + t_18 + T_S, by linarith only [hts_pos, hTb_pos, ht18_pos, hTS_pos], fun t ht => ?_, ?_⟩
      · by_cases c1 : -t_s ≤ t
        · rw [hΦstr_ts t ⟨c1, ht.2⟩]; exact hφq'_W₀ ⟨_, by have h := hstay_ts t ⟨c1, ht.2⟩; rwa [hvec_q t] at h, rfl⟩
        · by_cases c2 : -(t_s + T_b) ≤ t
          · rw [show t = (t + t_s) + (-t_s) by ring, ← D.hΦs_add, hStep_ts]
            exact hTb_W₀ (t + t_s) ⟨by linarith only [c2], by linarith only [c1]⟩
          · by_cases c3 : -(t_s + T_b + t_18) ≤ t
            · rw [show t = (t + (t_s + T_b)) + (-(t_s + T_b)) by ring, ← D.hΦs_add, hStep_18,
                hΦstr_18 _ ⟨by linarith only [c3], by linarith only [c2]⟩]
              exact (hΦ0_18 _ ⟨by linarith only [c3], by linarith only [c2]⟩).2
            · rw [show t = (t + (t_s + T_b + t_18)) + (-(t_s + T_b + t_18)) by ring, ← D.hΦs_add, hStep_18S]
              exact hTS_W₀ _ ⟨by linarith only [ht.1], by linarith only [c3]⟩
      · rw [show -(t_s + T_b + t_18 + T_S) = (-T_S) + (-(t_s + T_b + t_18)) by ring, ← D.hΦs_add, hStep_18S]; exact hTS_Fa
    · -- Case B: `φ_p.symm (insertCoord k (w_p, s_p))` with `projU4 k w_p ≠ 0` → flow backward in `φ_p` into `U_sp` → `{F < a}`!
      let u_p := projU4 k w_p
      have hup_pos : 0 < ‖u_p‖ := norm_pos_iff.mpr hwp_Une
      have hup_lt : ‖u_p‖ < 3 * r_p / 4 := by
        have h1 := (norm_projU4_le k w_p).trans (lt_min_iff.mp hwp_sm).1.le; linarith only [h1, hrp]
      let t_u : ℝ := (1 / 2 : ℝ) * Real.log ((3 * r_p / 4) / ‖u_p‖)
      have htu_pos : 0 < t_u := mul_pos (by norm_num) (Real.log_pos ((one_lt_div hup_pos).mpr hup_lt))
      have hexp_tu : Real.exp (2 * t_u) = (3 * r_p / 4) / ‖u_p‖ := by
        rw [show 2 * t_u = Real.log ((3 * r_p / 4) / ‖u_p‖) by dsimp [t_u]; ring, Real.exp_log (div_pos (by positivity) hup_pos)]
      let g_p : ℝ → Euc5 := fun t => insertCoord k (expScale4 k t w_p, Real.exp (2 * t) * s_p)
      have hgp_eq : ∀ t, g_p t = WithLp.toLp 2 fun i : Fin 5 =>
          if i.1 < k.1 then Real.exp (-2 * t) * insertCoord k (w_p, s_p) i else Real.exp (2 * t) * insertCoord k (w_p, s_p) i := fun t => by
        ext i
        by_cases hik : i = k
        · subst hik; simp [g_p, insertCoord_apply_same, lt_irrefl]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
          dsimp [g_p]; rw [insertCoord_apply_succAbove, insertCoord_apply_succAbove]
          by_cases hlt : j.1 < k.1
          · have hj1 : (k.succAbove j).1 < k.1 := by rw [Fin.succAbove_of_castSucc_lt k j (by exact hlt)]; exact hlt
            simp [hj1, expScale4, projU4, projV4, hlt, not_le.mpr hlt]
          · have hj1 : ¬ (k.succAbove j).1 < k.1 := by rw [Fin.succAbove_of_le_castSucc k j (by exact not_lt.mp hlt)]; change ¬ (j.1 + 1 < k.1); omega
            simp [hj1, expScale4, projU4, projV4, hlt, not_lt.mp hlt]
      have hgp_cb : ∀ t ∈ Set.Icc (-t_u) (0 : ℝ), g_p t ∈ Metric.closedBall (0 : Euc5) (7 * r_p / 8) := fun t ht => by
        rw [Metric.mem_closedBall, dist_zero_right]; dsimp [g_p]
        have hu : ‖projU4 k (expScale4 k t w_p)‖ ≤ 3 * r_p / 4 := by
          dsimp [expScale4]; rw [map_add, map_smul, map_smul, projU4_projU4, projU4_projV4, smul_zero, add_zero,
            norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          have he : Real.exp (-2 * t) ≤ (3 * r_p / 4) / ‖u_p‖ := (Real.exp_le_exp.mpr (by linarith only [ht.1])).trans hexp_tu.le
          calc Real.exp (-2 * t) * ‖u_p‖ ≤ ((3 * r_p / 4) / ‖u_p‖) * ‖u_p‖ := mul_le_mul_of_nonneg_right he hup_pos.le
            _ = 3 * r_p / 4 := div_mul_cancel₀ _ hup_pos.ne'
        have hv : ‖projV4 k (expScale4 k t w_p)‖ ≤ s_p := by
          dsimp [expScale4]; rw [map_add, map_smul, map_smul, projV4_projU4, projV4_projV4, smul_zero, zero_add,
            norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          calc Real.exp (2 * t) * ‖projV4 k w_p‖ ≤ 1 * s_p :=
                mul_le_mul (Real.exp_le_one_iff.mpr (by linarith only [ht.2])) ((norm_projV4_le k w_p).trans (lt_min_iff.mp hwp_sm).2.le) (norm_nonneg _) zero_le_one
            _ = s_p := one_mul _
        have hzk : |Real.exp (2 * t) * s_p| ≤ s_p := by
          rw [abs_of_pos (mul_pos (Real.exp_pos _) hsp)]
          exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith only [ht.2])) hsp.le).trans (by rw [one_mul])
        have hsq_g : ‖insertCoord k (expScale4 k t w_p, Real.exp (2 * t) * s_p)‖ ^ 2 ≤ (7 * r_p / 8) ^ 2 := by
          rw [norm_sq_insertCoord, norm_sq_add_projU4_projV4 k]
          have hu2 : ‖projU4 k (expScale4 k t w_p)‖ ^ 2 ≤ (3 * r_p / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
          have hv2 : ‖projV4 k (expScale4 k t w_p)‖ ^ 2 ≤ s_p ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
          have hz2 : (Real.exp (2 * t) * s_p) ^ 2 ≤ s_p ^ 2 := by
            rw [← sq_abs (Real.exp (2 * t) * s_p)]; exact pow_le_pow_left₀ (abs_nonneg _) hzk 2
          nlinarith only [hu2, hv2, hz2, hsp, hsp_lt, hrp]
        nlinarith only [hsq_g, norm_nonneg (insertCoord k (expScale4 k t w_p, Real.exp (2 * t) * s_p)), hrp]
      have hφp_Xstr : ∀ z ∈ Metric.closedBall (0 : Euc5) r_p, chartVec φ_p D.X_str.toFun z = morseGrad2 k.1 z := fun z hz => by
        have hnotK : φ_p.symm z ∉ D.K_str := fun hk =>
          Set.disjoint_left.mp hφpq_disj ⟨z, hz, rfl⟩
            (Set.image_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [hrq]))) (D.hKstr_ball hk))
        have hEq : chartVec φ_p D.X_str.toFun z = chartVec φ_p X.toFun z := by dsimp only [chartVec]; rw [D.hXstr_out _ hnotK]
        rw [hEq, hφp_X z hz]
      have hΦstr_gp : ∀ t ∈ Set.Icc (-t_u) (0 : ℝ), D.Φ_str t (φ_p.symm (insertCoord k (w_p, s_p))) = φ_p.symm (g_p t) ∧
          D.Φ_str t (φ_p.symm (insertCoord k (w_p, s_p))) ∈ W₀ := fun t ht => by
        have hf := flow_morseGrad2_chart_5d D.hXstrcut_eq D.hΦs0 D.hΦs_add D.hΦs_sm.continuous D.hΦs_curve
          hrp hφp_ma hcb_p hφp_W₀ hφp_Xstr (by linarith only [htu_pos]) le_rfl
          (fun s hs => by rw [← hgp_eq s]; exact Metric.closedBall_subset_closedBall (by linarith only [hrp]) (hgp_cb s hs)) t ht
        simpa [hgp_eq t] using hf
      have hgpu_U : ‖projU4 k (dropCoord k (g_p (-t_u)))‖ = 3 * r_p / 4 := by
        dsimp [g_p]; rw [dropCoord_insertCoord]; dsimp [expScale4]
        rw [map_add, map_smul, map_smul, projU4_projU4, projU4_projV4, smul_zero, add_zero,
          norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, show -2 * (-t_u) = 2 * t_u by ring, hexp_tu, div_mul_cancel₀ _ hup_pos.ne']
      have hgpu_V : ‖projV4 k (dropCoord k (g_p (-t_u)))‖ ≤ s_p := by
        dsimp [g_p]; rw [dropCoord_insertCoord]; dsimp [expScale4]
        rw [map_add, map_smul, map_smul, projV4_projU4, projV4_projV4, smul_zero, zero_add,
          norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        calc Real.exp (2 * (-t_u)) * ‖projV4 k w_p‖ ≤ 1 * s_p :=
              mul_le_mul (Real.exp_le_one_iff.mpr (by linarith only [htu_pos])) ((norm_projV4_le k w_p).trans (lt_min_iff.mp hwp_sm).2.le) (norm_nonneg _) zero_le_one
          _ = s_p := one_mul _
      have hgpu_k : |g_p (-t_u) k| ≤ s_p := by
        dsimp [g_p]; rw [insertCoord_apply_same, abs_of_pos (mul_pos (Real.exp_pos _) hsp)]
        exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith only [htu_pos])) hsp.le).trans (by rw [one_mul])
      obtain ⟨T_p, hTp_pos, hTp_W₀, hTp_Fa⟩ :=
        hU_sp_transit (g_p (-t_u)) (hgp_cb (-t_u) ⟨le_rfl, by linarith only [htu_pos]⟩) hgpu_U hgpu_V hgpu_k
      have hFp_lt_K : ∀ z ∈ D.K_str, F (φ_p.symm (g_p (-t_u))) < F z := fun z hz => by
        have hK_lo := B.hX₄_F_bounds.2.1 z hz
        rw [hφp_F _ (Metric.closedBall_subset_closedBall (by linarith only [hrp]) (hgp_cb (-t_u) ⟨le_rfl, by linarith only [htu_pos]⟩))]
        have hmq_le : morseQuad k.1 5 (g_p (-t_u)) ≤ r_p ^ 2 := by
          have h1 : morseQuad k.1 5 (g_p (-t_u)) ≤ ‖g_p (-t_u)‖ ^ 2 := by
            rw [morseQuad_eq_sum_ite]; rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_le_sum fun i _ => ?_
            rw [Real.norm_eq_abs, sq_abs]; split_ifs <;> nlinarith only [sq_nonneg (g_p (-t_u) i)]
          have h2 : ‖g_p (-t_u)‖ ≤ 7 * r_p / 8 := by simpa [Metric.mem_closedBall, dist_zero_right] using hgp_cb (-t_u) ⟨le_rfl, by linarith only [htu_pos]⟩
          nlinarith only [h1, h2, norm_nonneg (g_p (-t_u)), hrp]
        have hexp64 : Real.exp (64 / 100 : ℝ) < 2 := by
          have h1 := Real.exp_bound (x := (64 / 100 : ℝ)) (by norm_num) (n := 4) (by norm_num)
          rw [abs_le] at h1; norm_num [Finset.sum_range_succ, Nat.factorial] at h1; linarith only [h1.2]
        have hsq2 : s_q ^ 2 * Real.exp (64 / 100) < 2 * (r_q / 5) ^ 2 := by nlinarith only [hexp64, hsq, hsq_lt]
        nlinarith only [hK_lo, hmq_le, hFpq_lt, hsq2, D.hRcap_rq, D.hRcap_pos, hrq]
      have hΦstr_Tp : ∀ t ∈ Set.Icc (-T_p) (0 : ℝ), D.Φ_str t (φ_p.symm (g_p (-t_u))) = Φ₀ t (φ_p.symm (g_p (-t_u))) :=
        flow_eq_of_avoid_Ioo_5d (fun x hxW hxK => by rw [D.hXstrcut_eq x hxW, D.hXstr_out x hxK, hXcut₀_eq x hxW])
          D.hΦs0 D.hΦs_add hΦ₀_sm.continuous D.hΦs_sm.continuous hΦ₀_curve D.hΦs_curve
          (by linarith only [hTp_pos]) (by linarith only [hTp_pos]) le_rfl (hΦ₀0 _) fun s hs =>
          ⟨hTp_W₀ s ⟨hs.1.le, hs.2.le⟩, fun hk => by
            have hle := flow_mono_F_5d hF hXcut₀_eq hX_nn hΦ₀_curve hs.2.le (fun u hu => hTp_W₀ u ⟨hs.1.le.trans hu.1, hu.2⟩)
            rw [hΦ₀0] at hle; linarith only [hle, hFp_lt_K _ hk]⟩
      have hStep_p : D.Φ_str (-(t_s + T_b)) (D.φ_q'.symm y) = φ_p.symm (insertCoord k (w_p, s_p)) := by
        rw [show -(t_s + T_b) = (-T_b) + (-t_s) by ring, ← D.hΦs_add, hStep_ts]; exact hwp_eq
      have hStep_gp : D.Φ_str (-(t_s + T_b + t_u)) (D.φ_q'.symm y) = φ_p.symm (g_p (-t_u)) := by
        rw [show -(t_s + T_b + t_u) = (-t_u) + (-(t_s + T_b)) by ring, ← D.hΦs_add, hStep_p]
        exact (hΦstr_gp (-t_u) ⟨le_rfl, by linarith only [htu_pos]⟩).1
      refine ⟨t_s + T_b + t_u + T_p, by linarith only [hts_pos, hTb_pos, htu_pos, hTp_pos], fun t ht => ?_, ?_⟩
      · by_cases c1 : -t_s ≤ t
        · rw [hΦstr_ts t ⟨c1, ht.2⟩]; exact hφq'_W₀ ⟨_, by have h := hstay_ts t ⟨c1, ht.2⟩; rwa [hvec_q t] at h, rfl⟩
        · by_cases c2 : -(t_s + T_b) ≤ t
          · rw [show t = (t + t_s) + (-t_s) by ring, ← D.hΦs_add, hStep_ts]
            exact hTb_W₀ (t + t_s) ⟨by linarith only [c2], by linarith only [c1]⟩
          · by_cases c3 : -(t_s + T_b + t_u) ≤ t
            · rw [show t = (t + (t_s + T_b)) + (-(t_s + T_b)) by ring, ← D.hΦs_add, hStep_p]
              exact (hΦstr_gp _ ⟨by linarith only [c3], by linarith only [c2]⟩).2
            · rw [show t = (t + (t_s + T_b + t_u)) + (-(t_s + T_b + t_u)) by ring, ← D.hΦs_add, hStep_gp,
                hΦstr_Tp _ ⟨by linarith only [ht.1], by linarith only [c3]⟩]
              exact hTp_W₀ _ ⟨by linarith only [ht.1], by linarith only [c3]⟩
      · rw [show -(t_s + T_b + t_u + T_p) = (-T_p) + (-(t_s + T_b + t_u)) by ring, ← D.hΦs_add, hStep_gp,
          hΦstr_Tp (-T_p) ⟨le_rfl, by linarith only [hTp_pos]⟩]; exact hTp_Fa

/-- Closed-form flow of `modelMorseVF k` inside `ψ_ch`: from lateral exit face of `B_mod`
(`cancelVSq k y₁ = (5ρ/4)²` forward, or `cancelUSq k y_in = (5ρ/4)²` backward), carries the orbit
under `Φ_cancel` inside `ψ_ch.source` directly to the outer shell `{‖v‖ = R_out} ∪ {x_k = -(1+3δ/4)}`
(forward) or `{‖u‖ = R_out} ∪ {x_k = 1+3δ/4}` (backward), without ever entering `K_box`! -/
lemma modelMorseVF_exit_lateral_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X_cancel X_cut : SmoothVectorField 5 M} {W₀ : Set M}
    (hXcut_eq : ∀ x ∈ W₀, X_cut.toFun x = X_cancel.toFun x)
    {Φ : ℝ → M → M}
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦ_add : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦ_sm : Continuous (Function.uncurry Φ))
    (hΦ_curve : ∀ x, X_cut.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {k : Fin 5} {R_ch δ_x δ_box R_out ρ : ℝ}
    (hRch : 0 < R_ch) (hδbox : 0 < δ_box) (hδle : δ_box ≤ δ_x)
    (hRout : 0 < R_out) (hRout_lt : 2 * R_out < R_ch)
    (hρ : 0 < ρ) (hρ_lt : 2 * ρ < R_out)
    {ψ_ch : OpenPartialHomeomorph M Euc5}
    (hψ_ma : ψ_ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hψ_tgt : ψ_ch.target = {y : Euc5 | ‖dropCoord k y‖ < R_ch ∧ |y k| < 1 + δ_x})
    (hψ_W₀ : ψ_ch.source ⊆ W₀)
    (hψ_X : ∀ y ∈ ψ_ch.target, chartVec ψ_ch X_cancel.toFun y = modelCancelVF k δ_box ρ y) :
    (∀ y₁ : Euc5, cancelUSq k y₁ ≤ (5 * ρ / 4) ^ 2 → cancelVSq k y₁ = (5 * ρ / 4) ^ 2 → |y₁ k| ≤ 1 + 3 * δ_box / 4 →
      ∃ t_e ≥ 0, (∀ s ∈ Set.Icc (0 : ℝ) t_e, Φ s (ψ_ch.symm y₁) ∈ W₀) ∧
        ∃ y_e : Euc5, y_e ∈ ψ_ch.target ∧ Φ t_e (ψ_ch.symm y₁) = ψ_ch.symm y_e ∧
          ‖projU4 k (dropCoord k y_e)‖ ≤ 5 * ρ / 4 ∧
          ((y_e k = -(1 + 3 * δ_box / 4) ∧ ‖projV4 k (dropCoord k y_e)‖ ≤ R_out) ∨
            (‖projV4 k (dropCoord k y_e)‖ = R_out ∧ |y_e k| ≤ 1 + 3 * δ_box / 4))) ∧
    (∀ y_in : Euc5, cancelUSq k y_in = (5 * ρ / 4) ^ 2 → cancelVSq k y_in ≤ (5 * ρ / 4) ^ 2 → |y_in k| ≤ 1 + 3 * δ_box / 4 →
      ∃ t_e ≤ 0, (∀ s ∈ Set.Icc t_e (0 : ℝ), Φ s (ψ_ch.symm y_in) ∈ W₀) ∧
        ∃ y_e : Euc5, y_e ∈ ψ_ch.target ∧ Φ t_e (ψ_ch.symm y_in) = ψ_ch.symm y_e ∧
          ‖projV4 k (dropCoord k y_e)‖ ≤ 5 * ρ / 4 ∧
          ((y_e k = 1 + 3 * δ_box / 4 ∧ ‖projU4 k (dropCoord k y_e)‖ ≤ R_out) ∨
            (‖projU4 k (dropCoord k y_e)‖ = R_out ∧ |y_e k| ≤ 1 + 3 * δ_box / 4))) := by
  -- Helper: given an explicit curve `γ : ℝ → Euc5` solving `γ' = modelMorseVF k γ` outside `B_ρ` inside `ψ_ch.target`,
  -- `Φ t (ψ_ch.symm (γ 0)) = ψ_ch.symm (γ t)`!
  have hflow_morse : ∀ (γ : ℝ → Euc5) (a_t b_t : ℝ), a_t ≤ 0 → 0 ≤ b_t →
      (∀ t ∈ Set.Icc a_t b_t, γ t ∈ ψ_ch.target) →
      (∀ t ∈ Set.Icc a_t b_t, ρ ^ 2 ≤ cancelUSq k (γ t) ∨ ρ ^ 2 ≤ cancelVSq k (γ t)) →
      (∀ t ∈ Set.Icc a_t b_t, HasDerivAt γ (modelMorseVF k (γ t)) t) →
      ∀ t ∈ Set.Icc a_t b_t, Φ t (ψ_ch.symm (γ 0)) = ψ_ch.symm (γ t) ∧ Φ t (ψ_ch.symm (γ 0)) ∈ W₀ := by
    intro γ a_t b_t ha hb htgt hout hd
    have hγ_cont : ContinuousOn γ (Set.Icc a_t b_t) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
    have hc_cont : ContinuousOn (fun t => ψ_ch.symm (γ t)) (Set.Icc a_t b_t) :=
      ψ_ch.continuousOn_symm.comp hγ_cont htgt
    have hc_ic : X_cut.IsIntegralCurve (fun t => ψ_ch.symm (γ t)) (Set.Ioo a_t b_t) := by
      refine ⟨hc_cont.mono Set.Ioo_subset_Icc_self, fun t ht e he hmem => ?_⟩
      have htI : t ∈ Set.Icc a_t b_t := ⟨ht.1.le, ht.2.le⟩
      have hψ_cd := contMDiffOn_symm_of_mem_maximalAtlas hψ_ma
      have he_cd := contMDiffOn_of_mem_maximalAtlas he
      have htrans_cd : ContDiffAt ℝ ∞ (e ∘ ψ_ch.symm) (γ t) :=
        ((he_cd.contMDiffAt (e.open_source.mem_nhds hmem)).comp (γ t)
          (hψ_cd.contMDiffAt (ψ_ch.open_target.mem_nhds (htgt t htI)))).contDiffAt
      have hd_comp := (htrans_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hd t htI)
      have hvec : fderiv ℝ (e ∘ ψ_ch.symm) (γ t) (modelMorseVF k (γ t)) = chartVec e X_cut.toFun (e (ψ_ch.symm (γ t))) := by
        have hm_eq : modelMorseVF k (γ t) = chartVec ψ_ch X_cancel.toFun (γ t) := by
          rw [hψ_X (γ t) (htgt t htI)]
          rcases hout t htI with hu | hv
          · exact (modelCancelVF_eq_modelMorseVF_outside hδbox hρ (Or.inl hu)).symm
          · exact (modelCancelVF_eq_modelMorseVF_outside hδbox hρ (Or.inr (Or.inl hv))).symm
        rw [hm_eq]; unfold chartVec tangentSpaceCastModel
        change fderiv ℝ (e ∘ ψ_ch.symm) (γ t)
            (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ψ_ch (ψ_ch.symm (γ t)) (X_cancel.toFun (ψ_ch.symm (γ t)))) =
          mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e (e.symm (e (ψ_ch.symm (γ t)))) (X_cut.toFun (e.symm (e (ψ_ch.symm (γ t)))))
        rw [e.left_inv hmem, hXcut_eq _ (hψ_W₀ (ψ_ch.map_target (htgt t htI)))]
        have hmf : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (e ∘ ψ_ch.symm) (γ t) = fderiv ℝ (e ∘ ψ_ch.symm) (γ t) := mfderiv_model_eq_fderiv _ _
        rw [← hmf]
        have hd_ef : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (e ∘ ψ_ch.symm) (ψ_ch (ψ_ch.symm (γ t))) := by
          rw [ψ_ch.right_inv (htgt t htI)]
          exact (htrans_cd.differentiableAt (by simp)).mdifferentiableAt
        have hd_ψ : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ψ_ch (ψ_ch.symm (γ t)) :=
          ((contMDiffOn_of_mem_maximalAtlas hψ_ma).contMDiffAt
            (ψ_ch.open_source.mem_nhds (ψ_ch.map_target (htgt t htI)))).mdifferentiableAt (by simp)
        have hcomp := mfderiv_comp (I := 𝓘(ℝ, Euc5)) (I' := 𝓘(ℝ, Euc5)) (I'' := 𝓘(ℝ, Euc5)) (ψ_ch.symm (γ t)) hd_ef hd_ψ
        rw [ψ_ch.right_inv (htgt t htI)] at hcomp
        have hev : ((e ∘ ψ_ch.symm) ∘ ψ_ch) =ᶠ[𝓝 (ψ_ch.symm (γ t))] e :=
          Filter.eventually_of_mem (ψ_ch.open_source.mem_nhds (ψ_ch.map_target (htgt t htI))) fun z hz => by
            change e (ψ_ch.symm (ψ_ch z)) = e z; rw [ψ_ch.left_inv hz]
        have heq : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ((e ∘ ψ_ch.symm) ∘ ψ_ch) (ψ_ch.symm (γ t)) =
            mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e (ψ_ch.symm (γ t)) := hev.mfderiv_eq
        rw [heq] at hcomp
        exact (congrArg (fun L => L (X_cancel.toFun (ψ_ch.symm (γ t)))) hcomp).symm
      exact hd_comp.congr_deriv hvec
    rcases eq_or_lt_of_le (ha.trans hb) with h0 | hlt
    · intro t ht; have : t = 0 := le_antisymm (ht.2.trans (by linarith only [ha, hb, h0])) ((by linarith only [ha, hb, h0] : 0 ≤ a_t).trans ht.1)
      subst this; rw [hΦ0]; exact ⟨rfl, hψ_W₀ (ψ_ch.map_target (htgt 0 ht))⟩
    · have hflow := flow_eq_of_isIntegralCurve_Icc hΦ0 hΦ_add hΦ_sm hΦ_curve hlt hc_cont hc_ic
        (t_start := 0) (x := ψ_ch.symm (γ a_t)) (by rw [hΦ0])
      have h0eq : Φ (-a_t) (ψ_ch.symm (γ a_t)) = ψ_ch.symm (γ 0) := by
        have := hflow 0 ⟨ha, hb⟩; rwa [zero_add, zero_sub] at this
      have hBa : Φ a_t (ψ_ch.symm (γ 0)) = ψ_ch.symm (γ a_t) := by rw [← h0eq, hΦ_add, add_neg_cancel, hΦ0]
      intro t ht
      have hEq : Φ t (ψ_ch.symm (γ 0)) = ψ_ch.symm (γ t) := by
        calc Φ t (ψ_ch.symm (γ 0)) = Φ ((t - a_t) + a_t) (ψ_ch.symm (γ 0)) := by congr 1; ring
          _ = Φ (t - a_t) (Φ a_t (ψ_ch.symm (γ 0))) := (hΦ_add _ _ _).symm
          _ = Φ (t - a_t) (ψ_ch.symm (γ a_t)) := by rw [hBa]
          _ = ψ_ch.symm (γ t) := by have := hflow t ht; rwa [zero_add] at this
      exact ⟨hEq, hEq ▸ hψ_W₀ (ψ_ch.map_target (htgt t ht))⟩
  -- Explicit 1D logistic flow `rk x₀ t = ((1 + x₀) e^{2t} - (1 - x₀)) / ((1 + x₀) e^{2t} + (1 - x₀))` solving `x' = 1 - x²`!
  let rk : ℝ → ℝ → ℝ := fun x₀ t =>
    ((1 + x₀) * Real.exp (2 * t) - (1 - x₀)) / ((1 + x₀) * Real.exp (2 * t) + (1 - x₀))
  have hrk_0 : ∀ x₀, rk x₀ 0 = x₀ := fun x₀ => by dsimp [rk]; rw [mul_zero, Real.exp_zero, mul_one]; ring
  have hrk_deriv : ∀ x₀ t, (1 + x₀) * Real.exp (2 * t) + (1 - x₀) ≠ 0 →
      HasDerivAt (rk x₀) (1 - (rk x₀ t) ^ 2) t := fun x₀ t hden => by
    have he : HasDerivAt (fun s => (1 + x₀) * Real.exp (2 * s)) (2 * (1 + x₀) * Real.exp (2 * t)) t := by
      have h1 := (((hasDerivAt_id t).const_mul 2).exp).const_mul (1 + x₀)
      exact h1.congr_deriv (by dsimp only [id]; ring)
    have hd := (he.sub_const (1 - x₀)).div (he.add_const (1 - x₀)) hden
    exact hd.congr_deriv (by dsimp [rk]; field_simp [hden]; ring)
  have hmk_deriv : ∀ (y₀ : Euc5) (t : ℝ), (1 + y₀ k) * Real.exp (2 * t) + (1 - y₀ k) ≠ 0 →
      HasDerivAt (fun s => insertCoord k (expScale4 k s (dropCoord k y₀), rk (y₀ k) s))
        (modelMorseVF k (insertCoord k (expScale4 k t (dropCoord k y₀), rk (y₀ k) t))) t := fun y₀ t hden => by
    have hw_d : HasDerivAt (fun s => expScale4 k s (dropCoord k y₀))
        ((-2 : ℝ) • projU4 k (expScale4 k t (dropCoord k y₀)) + (2 : ℝ) • projV4 k (expScale4 k t (dropCoord k y₀))) t := by
      have hu : HasDerivAt (fun s => Real.exp (-2 * s) • projU4 k (dropCoord k y₀))
          ((-2 * Real.exp (-2 * t)) • projU4 k (dropCoord k y₀)) t := by
        have h1 := (((hasDerivAt_id t).const_mul (-2)).exp).smul_const (projU4 k (dropCoord k y₀))
        exact h1.congr_deriv (by dsimp only [id]; congr 1; ring)
      have hv : HasDerivAt (fun s => Real.exp (2 * s) • projV4 k (dropCoord k y₀))
          ((2 * Real.exp (2 * t)) • projV4 k (dropCoord k y₀)) t := by
        have h1 := (((hasDerivAt_id t).const_mul 2).exp).smul_const (projV4 k (dropCoord k y₀))
        exact h1.congr_deriv (by dsimp only [id]; congr 1; ring)
      have hsum : HasDerivAt (fun s => expScale4 k s (dropCoord k y₀))
          ((-2 * Real.exp (-2 * t)) • projU4 k (dropCoord k y₀) + (2 * Real.exp (2 * t)) • projV4 k (dropCoord k y₀)) t :=
        hu.add hv
      refine hsum.congr_deriv ?_
      dsimp [expScale4]; rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul,
        projU4_projU4, projU4_projV4, projV4_projU4, projV4_projV4, smul_zero, smul_zero, add_zero, zero_add,
        smul_smul, smul_smul]
    have hcomp := (insertCoord k).hasFDerivAt.comp_hasDerivAt t (hw_d.prodMk (hrk_deriv (y₀ k) t hden))
    refine hcomp.congr_deriv ?_
    ext i
    by_cases hik : i = k
    · subst hik; simp [modelMorseVF, insertCoord_apply_same, lt_irrefl]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
      dsimp [modelMorseVF]; rw [insertCoord_apply_succAbove, insertCoord_apply_succAbove]
      by_cases hlt : j.1 < k.1
      · have hj1 : (k.succAbove j).1 < k.1 := by rw [Fin.succAbove_of_castSucc_lt k j (by exact hlt)]; exact hlt
        simp [hj1, projU4, projV4, hlt, not_le.mpr hlt]
      · have hj1 : ¬ (k.succAbove j).1 < k.1 := by rw [Fin.succAbove_of_le_castSucc k j (by exact not_lt.mp hlt)]; change ¬ (j.1 + 1 < k.1); omega
        have hjne : k.succAbove j ≠ k := k.succAbove_ne j
        simp [hj1, hjne, projU4, projV4, hlt, not_lt.mp hlt]
  have hnorm_drop : ∀ (w : Euc4) (u_b v_b : ℝ), ‖projU4 k w‖ ≤ u_b → ‖projV4 k w‖ ≤ v_b → 0 ≤ u_b → 0 ≤ v_b →
      u_b + v_b < R_ch → ‖w‖ < R_ch := fun w u_b v_b hu hv hub hvb hlt => by
    have hsq' := norm_sq_add_projU4_projV4 k w
    have hle : ‖w‖ ≤ u_b + v_b := by nlinarith only [hsq', hu, hv, norm_nonneg w, norm_nonneg (projU4 k w), norm_nonneg (projV4 k w), hub, hvb]
    linarith only [hle, hlt]
  constructor
  · -- **Forward lateral exit** (`cancelVSq k y₁ = (5ρ/4)²`):
    intro y₁ hu₁ hv₁ hk₁
    let x₀ : ℝ := y₁ k
    let L : ℝ := 1 + 3 * δ_box / 4
    have hL_gt1 : 1 < L := by dsimp [L]; linarith only [hδbox]
    have hL_lt : L < 1 + δ_x := by dsimp [L]; linarith only [hδbox, hδle]
    have hv1_norm : ‖projV4 k (dropCoord k y₁)‖ = 5 * ρ / 4 := by
      have h1 : cancelVSq k y₁ = ‖projV4 k (dropCoord k y₁)‖ ^ 2 := by
        simpa [insertCoord_dropCoord] using cancelVSq_insertCoord k (dropCoord k y₁) (y₁ k)
      rw [h1] at hv₁; nlinarith only [hv₁, norm_nonneg (projV4 k (dropCoord k y₁)), hρ]
    have hu1_norm : ‖projU4 k (dropCoord k y₁)‖ ≤ 5 * ρ / 4 := by
      have h1 : cancelUSq k y₁ = ‖projU4 k (dropCoord k y₁)‖ ^ 2 := by
        simpa [insertCoord_dropCoord] using cancelUSq_insertCoord k (dropCoord k y₁) (y₁ k)
      rw [h1] at hu₁; nlinarith only [hu₁, norm_nonneg (projU4 k (dropCoord k y₁)), hρ]
    let t_grow : ℝ := (1 / 2 : ℝ) * Real.log (R_out / (5 * ρ / 4))
    have htg_pos : 0 < t_grow := mul_pos (by norm_num) (Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith only [hρ, hρ_lt])))
    have hexp_tg : Real.exp (2 * t_grow) = R_out / (5 * ρ / 4) := by
      rw [show 2 * t_grow = Real.log (R_out / (5 * ρ / 4)) by dsimp [t_grow]; ring, Real.exp_log (div_pos hRout (by positivity))]
    let t_e : ℝ :=
      if h : x₀ < -1 then min t_grow ((1 / 2 : ℝ) * Real.log (((1 - x₀) * (L - 1)) / ((-(1 + x₀)) * (L + 1))))
      else t_grow
    have hte_nn : 0 ≤ t_e := by
      dsimp [t_e]; split_ifs with h
      · refine le_min htg_pos.le (mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div (mul_pos (by linarith only [h]) (by linarith only [hL_gt1]))).mpr ?_)))
        have hlo : -L ≤ x₀ := (abs_le.mp hk₁).1
        nlinarith only [hlo, h, hL_gt1]
      · exact htg_pos.le
    have hte_le_tg : t_e ≤ t_grow := by
      dsimp [t_e]
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    have hden_pos : ∀ s ∈ Set.Icc (0 : ℝ) t_e, 0 < (1 + x₀) * Real.exp (2 * s) + (1 - x₀) := fun s hs => by
      by_cases h : x₀ < -1
      · have hle_log : s ≤ (1 / 2 : ℝ) * Real.log (((1 - x₀) * (L - 1)) / ((-(1 + x₀)) * (L + 1))) :=
          hs.2.trans (by dsimp [t_e]; rw [if_pos h]; exact min_le_right _ _)
        have hrat_pos : 0 < ((1 - x₀) * (L - 1)) / ((-(1 + x₀)) * (L + 1)) :=
          div_pos (mul_pos (by linarith only [h]) (by linarith only [hL_gt1])) (mul_pos (by linarith only [h]) (by linarith only [hL_gt1]))
        have he_le : Real.exp (2 * s) ≤ ((1 - x₀) * (L - 1)) / ((-(1 + x₀)) * (L + 1)) := by
          calc Real.exp (2 * s) ≤ Real.exp (Real.log (((1 - x₀) * (L - 1)) / ((-(1 + x₀)) * (L + 1)))) :=
                Real.exp_le_exp.mpr (by linarith only [hle_log])
            _ = _ := Real.exp_log hrat_pos
        have hmul : (-(1 + x₀)) * Real.exp (2 * s) ≤ (1 - x₀) * ((L - 1) / (L + 1)) := by
          have h1 := mul_le_mul_of_nonneg_left he_le (show 0 ≤ -(1 + x₀) by linarith only [h])
          convert h1 using 1
          field_simp [(show 1 + x₀ ≠ 0 by linarith only [h]), (show L + 1 ≠ 0 by linarith only [hL_gt1])]
        have hfrac : (L - 1) / (L + 1) < 1 := (div_lt_one (by linarith only [hL_gt1])).mpr (by linarith only [hL_gt1])
        nlinarith only [hmul, hfrac, h]
      · push Not at h
        by_cases h1 : x₀ ≤ 1
        · have he1 : 0 < Real.exp (2 * s) := Real.exp_pos _
          by_cases heq : x₀ = -1
          · rw [heq]; norm_num
          · have hlt : -1 < x₀ := lt_of_le_of_ne h (Ne.symm heq)
            nlinarith only [hlt, h1, he1]
        · push Not at h1
          have he1 : 1 ≤ Real.exp (2 * s) := Real.one_le_exp (by linarith only [hs.1])
          nlinarith only [h1, he1]
    have hrk_bd : ∀ s ∈ Set.Icc (0 : ℝ) t_e, |rk x₀ s| ≤ L := fun s hs => by
      have hd := hden_pos s hs
      rw [abs_le]; dsimp [rk]
      rw [le_div_iff₀ hd, div_le_iff₀ hd]
      have he1 : 1 ≤ Real.exp (2 * s) := Real.one_le_exp (by linarith only [hs.1])
      have hlo : -L ≤ x₀ := (abs_le.mp hk₁).1
      have hhi : x₀ ≤ L := (abs_le.mp hk₁).2
      constructor
      · by_cases h : x₀ < -1
        · have hle_log : s ≤ (1 / 2 : ℝ) * Real.log (((1 - x₀) * (L - 1)) / ((-(1 + x₀)) * (L + 1))) :=
            hs.2.trans (by dsimp [t_e]; rw [if_pos h]; exact min_le_right _ _)
          have hrat_pos : 0 < ((1 - x₀) * (L - 1)) / ((-(1 + x₀)) * (L + 1)) :=
            div_pos (mul_pos (by linarith only [h]) (by linarith only [hL_gt1])) (mul_pos (by linarith only [h]) (by linarith only [hL_gt1]))
          have he_le : Real.exp (2 * s) ≤ ((1 - x₀) * (L - 1)) / ((-(1 + x₀)) * (L + 1)) :=
            (Real.exp_le_exp.mpr (by linarith only [hle_log])).trans (Real.exp_log hrat_pos).le
          have h1 := (le_div_iff₀ (mul_pos (show 0 < -(1 + x₀) by linarith only [h]) (show 0 < L + 1 by linarith only [hL_gt1]))).mp he_le
          nlinarith only [h1]
        · push Not at h
          have hprod : (L + 1) * (1 + x₀) ≤ (L + 1) * (1 + x₀) * Real.exp (2 * s) :=
            le_mul_of_one_le_right (by nlinarith only [h, hL_gt1]) he1
          nlinarith only [hprod, h, hL_gt1]
      · by_cases hx1 : x₀ < -1
        · nlinarith only [hx1, hd, hL_gt1, Real.exp_pos (2 * s)]
        · push Not at hx1
          have hprod : (L - 1) * (1 + x₀) ≤ (L - 1) * (1 + x₀) * Real.exp (2 * s) :=
            le_mul_of_one_le_right (by nlinarith only [hx1, hL_gt1]) he1
          nlinarith only [hprod, hhi, hL_gt1]
    let γ : ℝ → Euc5 := fun s => insertCoord k (expScale4 k s (dropCoord k y₁), rk x₀ s)
    have hγ0 : γ 0 = y₁ := by dsimp [γ]; rw [expScale4_zero, hrk_0, insertCoord_dropCoord]
    have hγ_u : ∀ s ∈ Set.Icc (0 : ℝ) t_e, ‖projU4 k (dropCoord k (γ s))‖ ≤ 5 * ρ / 4 := fun s hs => by
      dsimp [γ]; rw [dropCoord_insertCoord]; dsimp [expScale4]
      rw [map_add, map_smul, map_smul, projU4_projU4, projU4_projV4, smul_zero, add_zero, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc Real.exp (-2 * s) * ‖projU4 k (dropCoord k y₁)‖ ≤ 1 * (5 * ρ / 4) :=
            mul_le_mul (Real.exp_le_one_iff.mpr (by linarith only [hs.1])) hu1_norm (norm_nonneg _) zero_le_one
        _ = 5 * ρ / 4 := one_mul _
    have hγ_v : ∀ s ∈ Set.Icc (0 : ℝ) t_e, ‖projV4 k (dropCoord k (γ s))‖ = Real.exp (2 * s) * (5 * ρ / 4) := fun s _ => by
      dsimp [γ]; rw [dropCoord_insertCoord]; dsimp [expScale4]
      rw [map_add, map_smul, map_smul, projV4_projU4, projV4_projV4, smul_zero, zero_add, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hv1_norm]
    have hγ_v_le : ∀ s ∈ Set.Icc (0 : ℝ) t_e, ‖projV4 k (dropCoord k (γ s))‖ ≤ R_out := fun s hs => by
      rw [hγ_v s hs]
      have he : Real.exp (2 * s) ≤ R_out / (5 * ρ / 4) := (Real.exp_le_exp.mpr (by linarith only [hs.2, hte_le_tg])).trans hexp_tg.le
      calc Real.exp (2 * s) * (5 * ρ / 4) ≤ (R_out / (5 * ρ / 4)) * (5 * ρ / 4) := mul_le_mul_of_nonneg_right he (by positivity)
        _ = R_out := div_mul_cancel₀ _ (by positivity)
    have hγ_tgt : ∀ s ∈ Set.Icc (0 : ℝ) t_e, γ s ∈ ψ_ch.target := fun s hs => by
      rw [hψ_tgt]; refine ⟨hnorm_drop _ (5 * ρ / 4) R_out (hγ_u s hs) (hγ_v_le s hs) (by positivity) hRout.le (by linarith only [hρ, hρ_lt, hRout_lt]), ?_⟩
      dsimp [γ]; rw [insertCoord_apply_same]; exact (hrk_bd s hs).trans_lt hL_lt
    have hγ_out : ∀ s ∈ Set.Icc (0 : ℝ) t_e, ρ ^ 2 ≤ cancelUSq k (γ s) ∨ ρ ^ 2 ≤ cancelVSq k (γ s) := fun s hs => by
      right
      have h1 : cancelVSq k (γ s) = ‖projV4 k (dropCoord k (γ s))‖ ^ 2 := by
        simpa [insertCoord_dropCoord] using cancelVSq_insertCoord k (dropCoord k (γ s)) (γ s k)
      rw [h1, hγ_v s hs]
      have he1 : 1 ≤ Real.exp (2 * s) := Real.one_le_exp (by linarith only [hs.1])
      have h2 : ρ ≤ Real.exp (2 * s) * (5 * ρ / 4) := by nlinarith only [he1, hρ]
      nlinarith only [h2, hρ]
    have hflow := hflow_morse γ 0 t_e le_rfl hte_nn hγ_tgt hγ_out (fun s hs => hmk_deriv y₁ s (hden_pos s hs).ne')
    rw [hγ0] at hflow
    refine ⟨t_e, hte_nn, fun s hs => (hflow s hs).2, γ t_e, hγ_tgt t_e ⟨hte_nn, le_rfl⟩,
      (hflow t_e ⟨hte_nn, le_rfl⟩).1, hγ_u t_e ⟨hte_nn, le_rfl⟩, ?_⟩
    by_cases hte_eq : t_e = t_grow
    · right; refine ⟨?_, ?_⟩
      · rw [hγ_v t_e ⟨hte_nn, le_rfl⟩, hte_eq, hexp_tg, div_mul_cancel₀ _ (by positivity)]
      · dsimp [γ]; rw [insertCoord_apply_same]; exact hrk_bd t_e ⟨hte_nn, le_rfl⟩
    · left
      have hxlt : x₀ < -1 := by by_contra h; dsimp [t_e] at hte_eq; rw [if_neg h] at hte_eq; exact hte_eq rfl
      have hte_log : t_e = (1 / 2 : ℝ) * Real.log (((1 - x₀) * (L - 1)) / ((-(1 + x₀)) * (L + 1))) := by
        dsimp [t_e] at hte_eq ⊢; rw [if_pos hxlt] at hte_eq ⊢
        rcases min_cases t_grow ((1 / 2 : ℝ) * Real.log (((1 - x₀) * (L - 1)) / ((-(1 + x₀)) * (L + 1)))) with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact absurd h1 hte_eq
        · exact h2
      refine ⟨?_, hγ_v_le t_e ⟨hte_nn, le_rfl⟩⟩
      dsimp [γ]; rw [insertCoord_apply_same]; dsimp [rk]
      have hrat_pos : 0 < ((1 - x₀) * (L - 1)) / ((-(1 + x₀)) * (L + 1)) :=
        div_pos (mul_pos (by linarith only [hxlt]) (by linarith only [hL_gt1])) (mul_pos (by linarith only [hxlt]) (by linarith only [hL_gt1]))
      have hexp_te : Real.exp (2 * t_e) = ((1 - x₀) * (L - 1)) / ((-(1 + x₀)) * (L + 1)) := by
        rw [show 2 * t_e = Real.log (((1 - x₀) * (L - 1)) / ((-(1 + x₀)) * (L + 1))) by rw [hte_log]; ring, Real.exp_log hrat_pos]
      rw [hexp_te]
      have hden_ne := (hden_pos t_e ⟨hte_nn, le_rfl⟩).ne'
      rw [hexp_te] at hden_ne
      change ((1 + x₀) * ((1 - x₀) * (L - 1) / (-(1 + x₀) * (L + 1))) - (1 - x₀)) /
          ((1 + x₀) * ((1 - x₀) * (L - 1) / (-(1 + x₀) * (L + 1))) + (1 - x₀)) = -L
      rw [div_eq_iff hden_ne]
      field_simp [(show 1 + x₀ ≠ 0 by linarith only [hxlt]), (show L + 1 ≠ 0 by linarith only [hL_gt1])]; ring
  · -- **Backward lateral exit** (`cancelUSq k y_in = (5ρ/4)²`): exact mirror!
    intro y_in hu_in hv_in hk_in
    let x₀ : ℝ := y_in k
    let L : ℝ := 1 + 3 * δ_box / 4
    have hL_gt1 : 1 < L := by dsimp [L]; linarith only [hδbox]
    have hL_lt : L < 1 + δ_x := by dsimp [L]; linarith only [hδbox, hδle]
    have hu_norm : ‖projU4 k (dropCoord k y_in)‖ = 5 * ρ / 4 := by
      have h1 : cancelUSq k y_in = ‖projU4 k (dropCoord k y_in)‖ ^ 2 := by
        simpa [insertCoord_dropCoord] using cancelUSq_insertCoord k (dropCoord k y_in) (y_in k)
      rw [h1] at hu_in; nlinarith only [hu_in, norm_nonneg (projU4 k (dropCoord k y_in)), hρ]
    have hv_norm : ‖projV4 k (dropCoord k y_in)‖ ≤ 5 * ρ / 4 := by
      have h1 : cancelVSq k y_in = ‖projV4 k (dropCoord k y_in)‖ ^ 2 := by
        simpa [insertCoord_dropCoord] using cancelVSq_insertCoord k (dropCoord k y_in) (y_in k)
      rw [h1] at hv_in; nlinarith only [hv_in, norm_nonneg (projV4 k (dropCoord k y_in)), hρ]
    let t_grow : ℝ := (1 / 2 : ℝ) * Real.log (R_out / (5 * ρ / 4))
    have htg_pos : 0 < t_grow := mul_pos (by norm_num) (Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith only [hρ, hρ_lt])))
    have hexp_tg : Real.exp (2 * t_grow) = R_out / (5 * ρ / 4) := by
      rw [show 2 * t_grow = Real.log (R_out / (5 * ρ / 4)) by dsimp [t_grow]; ring, Real.exp_log (div_pos hRout (by positivity))]
    let t_b : ℝ :=
      if h : 1 < x₀ then min t_grow ((1 / 2 : ℝ) * Real.log (((1 + x₀) * (L - 1)) / ((x₀ - 1) * (L + 1))))
      else t_grow
    have htb_nn : 0 ≤ t_b := by
      dsimp [t_b]; split_ifs with h
      · refine le_min htg_pos.le (mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div (mul_pos (by linarith only [h]) (by linarith only [hL_gt1]))).mpr ?_)))
        have hhi : x₀ ≤ L := (abs_le.mp hk_in).2
        nlinarith only [hhi, h, hL_gt1]
      · exact htg_pos.le
    have htb_le_tg : t_b ≤ t_grow := by
      dsimp [t_b]
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    have hden_pos : ∀ s ∈ Set.Icc (-t_b) (0 : ℝ), 0 < (1 + x₀) * Real.exp (2 * s) + (1 - x₀) := fun s hs => by
      by_cases h : 1 < x₀
      · have hle_log : -s ≤ (1 / 2 : ℝ) * Real.log (((1 + x₀) * (L - 1)) / ((x₀ - 1) * (L + 1))) :=
          (by linarith only [hs.1] : -s ≤ t_b).trans (by dsimp [t_b]; rw [if_pos h]; exact min_le_right _ _)
        have hrat_pos : 0 < ((1 + x₀) * (L - 1)) / ((x₀ - 1) * (L + 1)) :=
          div_pos (mul_pos (by linarith only [h]) (by linarith only [hL_gt1])) (mul_pos (by linarith only [h]) (by linarith only [hL_gt1]))
        have he_le : Real.exp (-2 * s) ≤ ((1 + x₀) * (L - 1)) / ((x₀ - 1) * (L + 1)) :=
          (Real.exp_le_exp.mpr (by linarith only [hle_log])).trans (Real.exp_log hrat_pos).le
        have hprod : Real.exp (2 * s) * Real.exp (-2 * s) = 1 := by rw [← Real.exp_add]; simp
        have hinv : ((x₀ - 1) * (L + 1)) / ((1 + x₀) * (L - 1)) ≤ Real.exp (2 * s) := by
          have h1 := mul_le_mul_of_nonneg_left he_le (Real.exp_pos (2 * s)).le
          rw [hprod] at h1
          have h2 : 1 / (((1 + x₀) * (L - 1)) / ((x₀ - 1) * (L + 1))) ≤ Real.exp (2 * s) :=
            (div_le_iff₀ hrat_pos).mpr (by linarith only [h1])
          rw [one_div, inv_div] at h2; exact h2
        have hmul : (x₀ - 1) * ((L + 1) / (L - 1)) ≤ (1 + x₀) * Real.exp (2 * s) := by
          have h1 := mul_le_mul_of_nonneg_left hinv (show 0 ≤ 1 + x₀ by linarith only [h])
          convert h1 using 1; field_simp [(show 1 + x₀ ≠ 0 by linarith only [h]), (show L - 1 ≠ 0 by linarith only [hL_gt1])]
        have hfrac : 1 < (L + 1) / (L - 1) := (one_lt_div (by linarith only [hL_gt1])).mpr (by linarith only [hL_gt1])
        nlinarith only [hmul, hfrac, h]
      · push Not at h
        by_cases h1 : -1 ≤ x₀
        · have he1 : 0 < Real.exp (2 * s) := Real.exp_pos _
          by_cases heq : x₀ = 1
          · rw [heq]; positivity
          · have hlt : x₀ < 1 := lt_of_le_of_ne h heq
            nlinarith only [hlt, h1, he1]
        · push Not at h1
          have he1 : Real.exp (2 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hs.2])
          nlinarith only [h1, he1]
    have hrk_bd : ∀ s ∈ Set.Icc (-t_b) (0 : ℝ), |rk x₀ s| ≤ L := fun s hs => by
      have hd := hden_pos s hs
      rw [abs_le]; dsimp [rk]; rw [le_div_iff₀ hd, div_le_iff₀ hd]
      have he1 : Real.exp (2 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hs.2])
      have hlo : -L ≤ x₀ := (abs_le.mp hk_in).1
      constructor
      · by_cases hx1 : 1 < x₀
        · nlinarith only [hx1, hd, hL_gt1, Real.exp_pos (2 * s)]
        · push Not at hx1
          by_cases hx2 : -1 ≤ x₀
          · have h1 : 0 ≤ (L + 1) * (1 + x₀) * Real.exp (2 * s) :=
              mul_nonneg (by nlinarith only [hx2, hL_gt1]) (Real.exp_pos _).le
            nlinarith only [h1, hx1, hL_gt1]
          · push Not at hx2
            have h1 : (L + 1) * (1 + x₀) ≤ (L + 1) * (1 + x₀) * Real.exp (2 * s) := by
              have hle := mul_le_mul_of_nonpos_left he1 (show (L + 1) * (1 + x₀) ≤ 0 by nlinarith only [hx2, hL_gt1])
              linarith only [hle]
            nlinarith only [h1, hlo, hL_gt1]
      · by_cases h : 1 < x₀
        · have hle_log : -s ≤ (1 / 2 : ℝ) * Real.log (((1 + x₀) * (L - 1)) / ((x₀ - 1) * (L + 1))) :=
            (by linarith only [hs.1] : -s ≤ t_b).trans (by dsimp [t_b]; rw [if_pos h]; exact min_le_right _ _)
          have hrat_pos : 0 < ((1 + x₀) * (L - 1)) / ((x₀ - 1) * (L + 1)) :=
            div_pos (mul_pos (by linarith only [h]) (by linarith only [hL_gt1])) (mul_pos (by linarith only [h]) (by linarith only [hL_gt1]))
          have he_le : Real.exp (-2 * s) ≤ ((1 + x₀) * (L - 1)) / ((x₀ - 1) * (L + 1)) :=
            (Real.exp_le_exp.mpr (by linarith only [hle_log])).trans (Real.exp_log hrat_pos).le
          have h1 := (le_div_iff₀ (mul_pos (show 0 < x₀ - 1 by linarith only [h]) (show 0 < L + 1 by linarith only [hL_gt1]))).mp he_le
          have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (2 * s)).le
          have hprod : Real.exp (2 * s) * Real.exp (-2 * s) = 1 := by rw [← Real.exp_add]; simp
          have hmul' : (x₀ - 1) * (L + 1) ≤ Real.exp (2 * s) * ((1 + x₀) * (L - 1)) := by
            calc (x₀ - 1) * (L + 1) = Real.exp (2 * s) * Real.exp (-2 * s) * ((x₀ - 1) * (L + 1)) := by rw [hprod, one_mul]
              _ = Real.exp (2 * s) * (Real.exp (-2 * s) * ((x₀ - 1) * (L + 1))) := by ring
              _ ≤ Real.exp (2 * s) * ((1 + x₀) * (L - 1)) := hmul
          nlinarith only [hmul']
        · push Not at h
          by_cases hx2 : -1 ≤ x₀
          · have h1 : 0 ≤ (L - 1) * (1 + x₀) * Real.exp (2 * s) :=
              mul_nonneg (by nlinarith only [hx2, hL_gt1]) (Real.exp_pos _).le
            nlinarith only [h1, h, hL_gt1]
          · push Not at hx2
            have h1 : (L - 1) * (1 + x₀) ≤ (L - 1) * (1 + x₀) * Real.exp (2 * s) := by
              have hle := mul_le_mul_of_nonpos_left he1 (show (L - 1) * (1 + x₀) ≤ 0 by nlinarith only [hx2, hL_gt1])
              linarith only [hle]
            nlinarith only [h1, h, hL_gt1]
    let γ : ℝ → Euc5 := fun s => insertCoord k (expScale4 k s (dropCoord k y_in), rk x₀ s)
    have hγ0 : γ 0 = y_in := by dsimp [γ]; rw [expScale4_zero, hrk_0, insertCoord_dropCoord]
    have hγ_v : ∀ s ∈ Set.Icc (-t_b) (0 : ℝ), ‖projV4 k (dropCoord k (γ s))‖ ≤ 5 * ρ / 4 := fun s hs => by
      dsimp [γ]; rw [dropCoord_insertCoord]; dsimp [expScale4]
      rw [map_add, map_smul, map_smul, projV4_projU4, projV4_projV4, smul_zero, zero_add, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc Real.exp (2 * s) * ‖projV4 k (dropCoord k y_in)‖ ≤ 1 * (5 * ρ / 4) :=
            mul_le_mul (Real.exp_le_one_iff.mpr (by linarith only [hs.2])) hv_norm (norm_nonneg _) zero_le_one
        _ = 5 * ρ / 4 := one_mul _
    have hγ_u : ∀ s ∈ Set.Icc (-t_b) (0 : ℝ), ‖projU4 k (dropCoord k (γ s))‖ = Real.exp (-2 * s) * (5 * ρ / 4) := fun s _ => by
      dsimp [γ]; rw [dropCoord_insertCoord]; dsimp [expScale4]
      rw [map_add, map_smul, map_smul, projU4_projU4, projU4_projV4, smul_zero, add_zero, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hu_norm]
    have hγ_u_le : ∀ s ∈ Set.Icc (-t_b) (0 : ℝ), ‖projU4 k (dropCoord k (γ s))‖ ≤ R_out := fun s hs => by
      rw [hγ_u s hs]
      have he : Real.exp (-2 * s) ≤ R_out / (5 * ρ / 4) := (Real.exp_le_exp.mpr (by linarith only [hs.1, htb_le_tg])).trans hexp_tg.le
      calc Real.exp (-2 * s) * (5 * ρ / 4) ≤ (R_out / (5 * ρ / 4)) * (5 * ρ / 4) := mul_le_mul_of_nonneg_right he (by positivity)
        _ = R_out := div_mul_cancel₀ _ (by positivity)
    have hγ_tgt : ∀ s ∈ Set.Icc (-t_b) (0 : ℝ), γ s ∈ ψ_ch.target := fun s hs => by
      rw [hψ_tgt]; refine ⟨hnorm_drop _ R_out (5 * ρ / 4) (hγ_u_le s hs) (hγ_v s hs) hRout.le (by positivity) (by linarith only [hρ, hρ_lt, hRout_lt]), ?_⟩
      dsimp [γ]; rw [insertCoord_apply_same]; exact (hrk_bd s hs).trans_lt hL_lt
    have hγ_out : ∀ s ∈ Set.Icc (-t_b) (0 : ℝ), ρ ^ 2 ≤ cancelUSq k (γ s) ∨ ρ ^ 2 ≤ cancelVSq k (γ s) := fun s hs => by
      left
      have h1 : cancelUSq k (γ s) = ‖projU4 k (dropCoord k (γ s))‖ ^ 2 := by
        simpa [insertCoord_dropCoord] using cancelUSq_insertCoord k (dropCoord k (γ s)) (γ s k)
      rw [h1, hγ_u s hs]
      have he1 : 1 ≤ Real.exp (-2 * s) := Real.one_le_exp (by linarith only [hs.2])
      have h2 : ρ ≤ Real.exp (-2 * s) * (5 * ρ / 4) := by nlinarith only [he1, hρ]
      nlinarith only [h2, hρ]
    have hflow := hflow_morse γ (-t_b) 0 (by linarith only [htb_nn]) le_rfl hγ_tgt hγ_out (fun s hs => hmk_deriv y_in s (hden_pos s hs).ne')
    rw [hγ0] at hflow
    refine ⟨-t_b, by linarith only [htb_nn], fun s hs => (hflow s hs).2, γ (-t_b), hγ_tgt (-t_b) ⟨le_rfl, by linarith only [htb_nn]⟩,
      (hflow (-t_b) ⟨le_rfl, by linarith only [htb_nn]⟩).1, hγ_v (-t_b) ⟨le_rfl, by linarith only [htb_nn]⟩, ?_⟩
    by_cases htb_eq : t_b = t_grow
    · right; refine ⟨?_, ?_⟩
      · rw [hγ_u (-t_b) ⟨le_rfl, by linarith only [htb_nn]⟩, show -2 * (-t_b) = 2 * t_b by ring, htb_eq, hexp_tg, div_mul_cancel₀ _ (by positivity)]
      · dsimp [γ]; rw [insertCoord_apply_same]; exact hrk_bd (-t_b) ⟨le_rfl, by linarith only [htb_nn]⟩
    · left
      have hxgt : 1 < x₀ := by by_contra h; dsimp [t_b] at htb_eq; rw [if_neg h] at htb_eq; exact htb_eq rfl
      have htb_log : t_b = (1 / 2 : ℝ) * Real.log (((1 + x₀) * (L - 1)) / ((x₀ - 1) * (L + 1))) := by
        dsimp [t_b] at htb_eq ⊢; rw [if_pos hxgt] at htb_eq ⊢
        rcases min_cases t_grow ((1 / 2 : ℝ) * Real.log (((1 + x₀) * (L - 1)) / ((x₀ - 1) * (L + 1)))) with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact absurd h1 htb_eq
        · exact h2
      refine ⟨?_, hγ_u_le (-t_b) ⟨le_rfl, by linarith only [htb_nn]⟩⟩
      dsimp [γ]; rw [insertCoord_apply_same]; dsimp [rk]
      have hrat_pos : 0 < ((1 + x₀) * (L - 1)) / ((x₀ - 1) * (L + 1)) :=
        div_pos (mul_pos (by linarith only [hxgt]) (by linarith only [hL_gt1])) (mul_pos (by linarith only [hxgt]) (by linarith only [hL_gt1]))
      have hexp_tb : Real.exp (2 * (-t_b)) = ((x₀ - 1) * (L + 1)) / ((1 + x₀) * (L - 1)) := by
        rw [show 2 * (-t_b) = -Real.log (((1 + x₀) * (L - 1)) / ((x₀ - 1) * (L + 1))) by rw [htb_log]; ring,
          Real.exp_neg, Real.exp_log hrat_pos, inv_div]
      rw [hexp_tb]
      have hden_ne := (hden_pos (-t_b) ⟨le_rfl, by linarith only [htb_nn]⟩).ne'
      rw [hexp_tb] at hden_ne
      change ((1 + x₀) * ((x₀ - 1) * (L + 1) / ((1 + x₀) * (L - 1))) - (1 - x₀)) /
          ((1 + x₀) * ((x₀ - 1) * (L + 1) / ((1 + x₀) * (L - 1))) + (1 - x₀)) = L
      rw [div_eq_iff hden_ne]
      field_simp [(show 1 + x₀ ≠ 0 by linarith only [hxgt]), (show L - 1 ≠ 0 by linarith only [hL_gt1])]; ring

set_option maxHeartbeats 600000 in
/-- **Spine Properties in `ψ_ch` (`spine_disjoint_of_transit_5d`)**:
Proves from the Möbius chart `ψ_ch`:
1. `D.Φ_str (-D.T_base) (D.φ_q'.symm (insertCoord k (0, s_q))) = φ_p.symm (insertCoord k (0, s_p))`,
2. For all `x ∈ (-1, 1 + 2δ/3]` and `t ≥ 0`: `F (D.Φ_str t (ψ_ch.symm (single k x))) ≤ F q` (never reaches `{F > b}`),
3. For all `x ∈ [-(1 + 2δ/3), 1)` and `t ≤ 0`: `F p ≤ F (D.Φ_str t (ψ_ch.symm (single k x)))` (never reaches `{F < a}`). -/
lemma spine_disjoint_of_transit_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X X_cut₀ : SmoothVectorField 5 M} {W₀ : Set M}
    (hXcut₀_eq : ∀ x ∈ W₀, X_cut₀.toFun x = X.toFun x)
    (hX_nn : ∀ x ∈ W₀, 0 ≤ X.lieDeriv F x)
    {Φ₀ : ℝ → M → M}
    (hΦ₀0 : ∀ x, Φ₀ 0 x = x) (hΦ₀_add : ∀ s t x, Φ₀ s (Φ₀ t x) = Φ₀ (s + t) x)
    (hΦ₀_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ₀))
    (hΦ₀_curve : ∀ x, X_cut₀.IsIntegralCurve (fun t => Φ₀ t x) Set.univ)
    {k : Fin 5} {p q : M} {r_p r_q s_p s_q T₀ R_ch δ_x δ_box : ℝ}
    (hrp : 0 < r_p) (hrq : 0 < r_q)
    (hsp : 0 < s_p) (hsp_lt : s_p < r_p / 4)
    (hsq : 0 < s_q) (hsq_lt : s_q < r_q / 5)
    (hRch : 0 < R_ch) (hδbox : 0 < δ_box) (hδle : δ_box ≤ δ_x) (hδx_lt : δ_x < 1 / 4)
    {φ_p φ_q : OpenPartialHomeomorph M Euc5}
    (hφp_ma : φ_p ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hcb_p : Metric.closedBall (0 : Euc5) r_p ⊆ φ_p.target)
    (hφp_W₀ : φ_p.symm '' Metric.closedBall (0 : Euc5) r_p ⊆ W₀)
    (hφq_W₀ : φ_q.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ W₀)
    (hφpq_disj : Disjoint (φ_p.symm '' Metric.closedBall (0 : Euc5) r_p)
      (φ_q.symm '' Metric.closedBall (0 : Euc5) r_q))
    (hφp_F : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, F (φ_p.symm y) = F p + morseQuad k.1 5 y)
    (hφp_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, chartVec φ_p X.toFun y = morseGrad2 k.1 y)
    (D : FourBandStraightenData F X X_cut₀ W₀ Φ₀ k q r_p r_q s_p s_q T₀ φ_p φ_q)
    {ψ_ch : OpenPartialHomeomorph M Euc5}
    (hψ_ma : ψ_ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hψ_tgt : ψ_ch.target = {y : Euc5 | ‖dropCoord k y‖ < R_ch ∧ |y k| < 1 + δ_x})
    (hψ_W₀ : ψ_ch.source ⊆ W₀)
    (hψ_P : ∀ y ∈ ψ_ch.target, y k < -Real.tanh ((D.T_base + D.t_in) / 2) →
      ψ_ch.symm y = φ_p.symm (insertCoord k (expScale4 k ((D.T_base + D.t_in) / 2) (dropCoord k y), mobiusSP s_p (D.T_base + D.t_in) (y k))))
    (hψ_Q : ∀ y ∈ ψ_ch.target, Real.tanh ((D.T_base + D.t_in) / 2) < y k →
      ψ_ch.symm y = D.φ_q'.symm (insertCoord k (expScale4 k (-(D.T_base + D.t_in) / 2) (dropCoord k y), mobiusSQ (s_q / 5) (D.T_base + D.t_in) (y k))))
    (hψ_X : ∀ y ∈ ψ_ch.target, chartVec ψ_ch D.X_str.toFun y = modelMorseVF k y)
    (hsp_mob : |mobiusSP s_p (D.T_base + D.t_in) (-(1 + 2 * δ_box / 3))| < r_p / 2)
    (hsq_mob : |mobiusSQ (s_q / 5) (D.T_base + D.t_in) (1 + 2 * δ_box / 3)| < r_q / 2) :
    D.Φ_str (-D.T_base) (D.φ_q'.symm (insertCoord k (0, s_q))) = φ_p.symm (insertCoord k (0, s_p)) ∧
    (∀ x ∈ Set.Ioc (-1 : ℝ) (1 + 2 * δ_box / 3), ∀ t ≥ 0,
      F (D.Φ_str t (ψ_ch.symm (EuclideanSpace.single k x))) ≤ F q) ∧
    (∀ x ∈ Set.Ico (-(1 + 2 * δ_box / 3)) (1 : ℝ), ∀ t ≤ 0,
      F p ≤ F (D.Φ_str t (ψ_ch.symm (EuclideanSpace.single k x)))) ∧
    (∀ x ∈ Set.Ico (-Real.tanh ((D.T_base + D.t_in) / 2)) (1 : ℝ),
      F p + s_p ^ 2 ≤ F (ψ_ch.symm (EuclideanSpace.single k x))) ∧
    (∀ x ∈ Set.Ioc (-1 : ℝ) (Real.tanh ((D.T_base + D.t_in) / 2)),
      F (ψ_ch.symm (EuclideanSpace.single k x)) ≤ F q - (s_q / 5) ^ 2) := by
  let T_big : ℝ := D.T_base + D.t_in
  have hTbig_pos : 0 < T_big := add_pos D.hTbase_pos D.htin_pos
  have hXstr_nn : ∀ x ∈ W₀, 0 ≤ D.X_str.lieDeriv F x := fun x hxW => by
    rcases eq_or_lt_of_le (hX_nn x hxW) with h0 | hpos
    · rw [D.hXstr_zero x h0.symm]
    · exact (D.hXstr_pos x hpos).le
  have hφp_Xstr : ∀ z ∈ Metric.closedBall (0 : Euc5) r_p, chartVec φ_p D.X_str.toFun z = morseGrad2 k.1 z := fun z hz => by
    have hnotK : φ_p.symm z ∉ D.K_str := fun hk =>
      Set.disjoint_left.mp hφpq_disj ⟨z, hz, rfl⟩
        (Set.image_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [hrq]))) (D.hKstr_ball hk))
    have hEq : chartVec φ_p D.X_str.toFun z = chartVec φ_p X.toFun z := by dsimp only [chartVec]; rw [D.hXstr_out _ hnotK]
    rw [hEq, hφp_X z hz]
  have hφq'_W₀ : D.φ_q'.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ W₀ := by
    rw [D.hφq'_img_cb r_q hrq]; exact hφq_W₀
  have hK_zk : ∀ z ∈ D.K_str, ∃ yK ∈ Metric.ball (0 : Euc5) (r_q / 2), z = D.φ_q'.symm yK ∧ s_q < yK k := by
    intro z hz; rw [D.hKstr_eq] at hz
    have hband : ∀ {R a' b' : ℝ}, 0 < R → R ≤ D.R_cap → -(1 / 4 : ℝ) < a' → b' < 0 →
        z ∈ D.φ_q'.symm '' (γqMap k s_q '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) R ×ˢ Set.Icc a' b'))) →
        ∃ yK ∈ Metric.ball (0 : Euc5) (r_q / 2), z = D.φ_q'.symm yK ∧ s_q < yK k := by
      rintro R a' b' hR hRle ha' hb' ⟨yK, ⟨_, ⟨⟨wK, τK⟩, ⟨hwK, hτK⟩, rfl⟩, rfl⟩, rfl⟩
      refine ⟨_, (D.hγq_tgt_of_band hR hRle ha' hb'.le _ ⟨_, ⟨⟨wK, τK⟩, ⟨hwK, hτK⟩, rfl⟩, rfl⟩).1, rfl, ?_⟩
      rw [γqMap_joinLastEuc, insertCoord_apply_same]
      have he : 1 < Real.exp (-2 * τK) := Real.one_lt_exp_iff.mpr (by linarith only [hτK.2, hb'])
      nlinarith only [he, hsq]
    rcases hz with ((m1 | m2) | m3) | m4
    · rw [D.hK₁_eq'] at m1; exact hband D.hR₁_pos D.hR₁_lt.le (by norm_num) (by norm_num) m1
    · rw [D.hK₂_eq] at m2; exact hband D.hR₂_pos D.hR₂_lt.le (by norm_num) (by norm_num) m2
    · rw [D.hK₃_eq] at m3; exact hband D.hR₃_pos D.hR₃_lt.le (by norm_num) (by norm_num) m3
    · rw [D.hK₄_eq] at m4; exact hband (mul_pos two_pos D.hreq0_pos) D.hreq0_cap (by norm_num) (by norm_num) m4
  -- Global flow along the spine `(-1, 1)` inside `ψ_ch`:
  let rk : ℝ → ℝ → ℝ := fun x₀ t =>
    ((1 + x₀) * Real.exp (2 * t) - (1 - x₀)) / ((1 + x₀) * Real.exp (2 * t) + (1 - x₀))
  have hsingle_tgt : ∀ x : ℝ, |x| < 1 + δ_x → EuclideanSpace.single k x ∈ ψ_ch.target := fun x hx => by
    rw [hψ_tgt]; refine ⟨?_, by simpa [euc5_single_apply] using hx⟩
    have hd : dropCoord k (EuclideanSpace.single k x) = 0 := by
      ext j; rw [dropCoord_apply_coord, euc5_single_apply, if_neg (k.succAbove_ne j)]; rfl
    rw [hd, norm_zero]; exact hRch
  have hspine_flow : ∀ x₀ ∈ Set.Icc (-1 : ℝ) 1, ∀ t : ℝ,
      D.Φ_str t (ψ_ch.symm (EuclideanSpace.single k x₀)) = ψ_ch.symm (EuclideanSpace.single k (rk x₀ t)) ∧
      rk x₀ t ∈ Set.Icc (-1 : ℝ) 1 ∧ (x₀ ∈ Set.Ioo (-1 : ℝ) 1 → rk x₀ t ∈ Set.Ioo (-1 : ℝ) 1) := by
    intro x₀ hx₀
    have hden_pos : ∀ s : ℝ, 0 < (1 + x₀) * Real.exp (2 * s) + (1 - x₀) := fun s => by
      have he : 0 < Real.exp (2 * s) := Real.exp_pos _
      by_cases h1 : x₀ = -1
      · rw [h1]; norm_num
      · have hlt : -1 < x₀ := lt_of_le_of_ne hx₀.1 (Ne.symm h1)
        nlinarith only [hlt, hx₀.2, he]
    have hrk_Icc : ∀ s : ℝ, rk x₀ s ∈ Set.Icc (-1 : ℝ) 1 := fun s => by
      have hd := hden_pos s; dsimp [rk]; rw [Set.mem_Icc, le_div_iff₀ hd, div_le_iff₀ hd]
      have he : 0 < Real.exp (2 * s) := Real.exp_pos _
      exact ⟨by nlinarith only [hx₀.1, he], by nlinarith only [hx₀.2]⟩
    have hrk_Ioo : x₀ ∈ Set.Ioo (-1 : ℝ) 1 → ∀ s : ℝ, rk x₀ s ∈ Set.Ioo (-1 : ℝ) 1 := fun hI s => by
      have hd := hden_pos s; dsimp [rk]; rw [Set.mem_Ioo, lt_div_iff₀ hd, div_lt_iff₀ hd]
      have he : 0 < Real.exp (2 * s) := Real.exp_pos _
      exact ⟨by nlinarith only [hI.1, he], by nlinarith only [hI.2]⟩
    have hγ_d : ∀ s : ℝ, HasDerivAt (fun u => EuclideanSpace.single k (rk x₀ u))
        (modelMorseVF k (EuclideanSpace.single k (rk x₀ s))) s := fun s => by
      have he : HasDerivAt (fun u => (1 + x₀) * Real.exp (2 * u)) (2 * (1 + x₀) * Real.exp (2 * s)) s := by
        have h1 := (((hasDerivAt_id s).const_mul 2).exp).const_mul (1 + x₀)
        exact h1.congr_deriv (by dsimp only [id]; ring)
      have hd1 : HasDerivAt (rk x₀) (1 - (rk x₀ s) ^ 2) s := by
        have hd := (he.sub_const (1 - x₀)).div (he.add_const (1 - x₀)) (hden_pos s).ne'
        exact hd.congr_deriv (by dsimp [rk]; field_simp [(hden_pos s).ne']; ring)
      have hL : HasDerivAt (fun u => (EuclideanSpace.single k (1 : ℝ) : Euc5)) 0 s := hasDerivAt_const s _
      have hsc : (fun u => EuclideanSpace.single k (rk x₀ u)) = fun u => rk x₀ u • EuclideanSpace.single k (1 : ℝ) := by
        funext u; ext i; simp [euc5_single_apply]
      rw [hsc]
      have hd2 := hd1.smul_const (EuclideanSpace.single k (1 : ℝ) : Euc5)
      convert hd2 using 1
      ext i; by_cases hik : i = k
      · subst hik; simp [modelMorseVF, lt_irrefl, euc5_single_apply]
      · simp [modelMorseVF, hik, euc5_single_apply]
    have hγ_tgt : ∀ s : ℝ, EuclideanSpace.single k (rk x₀ s) ∈ ψ_ch.target := fun s =>
      hsingle_tgt (rk x₀ s) (by rw [abs_lt]; exact ⟨by linarith only [(hrk_Icc s).1, hδbox, hδle], by linarith only [(hrk_Icc s).2, hδbox, hδle]⟩)
    have hflow_all : ∀ t : ℝ, D.Φ_str t (ψ_ch.symm (EuclideanSpace.single k x₀)) = ψ_ch.symm (EuclideanSpace.single k (rk x₀ t)) := fun t => by
      let a_t := min 0 t - 1; let b_t := max 0 t + 1
      have hlt : a_t < b_t := by dsimp [a_t, b_t]; linarith [min_le_left (0 : ℝ) t, le_max_left (0 : ℝ) t]
      have hγ_cont : ContinuousOn (fun s => EuclideanSpace.single k (rk x₀ s)) (Set.Icc a_t b_t) :=
        fun s _ => (hγ_d s).continuousAt.continuousWithinAt
      have hc_cont : ContinuousOn (fun s => ψ_ch.symm (EuclideanSpace.single k (rk x₀ s))) (Set.Icc a_t b_t) :=
        ψ_ch.continuousOn_symm.comp hγ_cont fun s _ => hγ_tgt s
      have hc_ic : D.X_str_cut.IsIntegralCurve (fun s => ψ_ch.symm (EuclideanSpace.single k (rk x₀ s))) (Set.Ioo a_t b_t) := by
        refine ⟨hc_cont.mono Set.Ioo_subset_Icc_self, fun s _ e he hmem => ?_⟩
        have hψ_cd := contMDiffOn_symm_of_mem_maximalAtlas hψ_ma
        have he_cd := contMDiffOn_of_mem_maximalAtlas he
        have htrans_cd : ContDiffAt ℝ ∞ (e ∘ ψ_ch.symm) (EuclideanSpace.single k (rk x₀ s)) :=
          ((he_cd.contMDiffAt (e.open_source.mem_nhds hmem)).comp _
            (hψ_cd.contMDiffAt (ψ_ch.open_target.mem_nhds (hγ_tgt s)))).contDiffAt
        have hd_comp := (htrans_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (hγ_d s)
        have hvec : fderiv ℝ (e ∘ ψ_ch.symm) (EuclideanSpace.single k (rk x₀ s)) (modelMorseVF k (EuclideanSpace.single k (rk x₀ s))) =
            chartVec e D.X_str_cut.toFun (e (ψ_ch.symm (EuclideanSpace.single k (rk x₀ s)))) := by
          rw [← hψ_X _ (hγ_tgt s)]; unfold chartVec tangentSpaceCastModel
          change fderiv ℝ (e ∘ ψ_ch.symm) (EuclideanSpace.single k (rk x₀ s))
              (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ψ_ch (ψ_ch.symm (EuclideanSpace.single k (rk x₀ s)))
                (D.X_str.toFun (ψ_ch.symm (EuclideanSpace.single k (rk x₀ s))))) =
            mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e (e.symm (e (ψ_ch.symm (EuclideanSpace.single k (rk x₀ s)))))
              (D.X_str_cut.toFun (e.symm (e (ψ_ch.symm (EuclideanSpace.single k (rk x₀ s))))))
          rw [e.left_inv hmem, D.hXstrcut_eq _ (hψ_W₀ (ψ_ch.map_target (hγ_tgt s)))]
          have hmf : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (e ∘ ψ_ch.symm) (EuclideanSpace.single k (rk x₀ s)) = fderiv ℝ (e ∘ ψ_ch.symm) _ := mfderiv_model_eq_fderiv _ _
          rw [← hmf]
          have hd_ef : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (e ∘ ψ_ch.symm) (ψ_ch (ψ_ch.symm (EuclideanSpace.single k (rk x₀ s)))) := by
            rw [ψ_ch.right_inv (hγ_tgt s)]
            exact (htrans_cd.differentiableAt (by simp)).mdifferentiableAt
          have hd_ψ : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ψ_ch (ψ_ch.symm (EuclideanSpace.single k (rk x₀ s))) :=
            ((contMDiffOn_of_mem_maximalAtlas hψ_ma).contMDiffAt
              (ψ_ch.open_source.mem_nhds (ψ_ch.map_target (hγ_tgt s)))).mdifferentiableAt (by simp)
          have hcomp := mfderiv_comp (I := 𝓘(ℝ, Euc5)) (I' := 𝓘(ℝ, Euc5)) (I'' := 𝓘(ℝ, Euc5)) (ψ_ch.symm (EuclideanSpace.single k (rk x₀ s))) hd_ef hd_ψ
          rw [ψ_ch.right_inv (hγ_tgt s)] at hcomp
          have hev : ((e ∘ ψ_ch.symm) ∘ ψ_ch) =ᶠ[𝓝 (ψ_ch.symm (EuclideanSpace.single k (rk x₀ s)))] e :=
            Filter.eventually_of_mem (ψ_ch.open_source.mem_nhds (ψ_ch.map_target (hγ_tgt s))) fun z hz => by
              change e (ψ_ch.symm (ψ_ch z)) = e z; rw [ψ_ch.left_inv hz]
          have heq : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ((e ∘ ψ_ch.symm) ∘ ψ_ch) (ψ_ch.symm (EuclideanSpace.single k (rk x₀ s))) =
              mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e (ψ_ch.symm (EuclideanSpace.single k (rk x₀ s))) := hev.mfderiv_eq
          rw [heq] at hcomp
          exact (congrArg (fun L => L (D.X_str.toFun (ψ_ch.symm (EuclideanSpace.single k (rk x₀ s))))) hcomp).symm
        exact hd_comp.congr_deriv hvec
      have hflow := flow_eq_of_isIntegralCurve_Icc D.hΦs0 D.hΦs_add D.hΦs_sm.continuous D.hΦs_curve hlt hc_cont hc_ic
        (t_start := 0) (x := ψ_ch.symm (EuclideanSpace.single k (rk x₀ a_t))) (by rw [D.hΦs0])
      have h0eq : D.Φ_str (-a_t) (ψ_ch.symm (EuclideanSpace.single k (rk x₀ a_t))) = ψ_ch.symm (EuclideanSpace.single k x₀) := by
        have := hflow 0 ⟨by dsimp [a_t]; linarith [min_le_left (0 : ℝ) t], by dsimp [b_t]; linarith [le_max_left (0 : ℝ) t]⟩
        rw [zero_add, zero_sub, show rk x₀ 0 = x₀ by dsimp [rk]; rw [mul_zero, Real.exp_zero, mul_one]; ring] at this; exact this
      have hBa : D.Φ_str a_t (ψ_ch.symm (EuclideanSpace.single k x₀)) = ψ_ch.symm (EuclideanSpace.single k (rk x₀ a_t)) := by
        rw [← h0eq, D.hΦs_add, add_neg_cancel, D.hΦs0]
      calc D.Φ_str t (ψ_ch.symm (EuclideanSpace.single k x₀)) = D.Φ_str ((t - a_t) + a_t) _ := by congr 1; ring
        _ = D.Φ_str (t - a_t) (D.Φ_str a_t _) := (D.hΦs_add _ _ _).symm
        _ = D.Φ_str (t - a_t) (ψ_ch.symm (EuclideanSpace.single k (rk x₀ a_t))) := by rw [hBa]
        _ = ψ_ch.symm (EuclideanSpace.single k (rk x₀ t)) := by
            have := hflow t ⟨by dsimp [a_t]; linarith [min_le_right (0 : ℝ) t], by dsimp [b_t]; linarith [le_max_right (0 : ℝ) t]⟩
            rwa [zero_add] at this
    intro t; exact ⟨hflow_all t, hrk_Icc t, fun hI => hrk_Ioo hI t⟩
  -- Helper: `rk 0 t = Real.tanh t` and `dropCoord k (single k x) = 0`!
  have hrk0_tanh : ∀ t : ℝ, rk 0 t = Real.tanh t := fun t => by
    dsimp [rk]; rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have he : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
    have h2 : Real.exp (2 * t) = Real.exp t * Real.exp t := by rw [two_mul, Real.exp_add]
    have hp : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    have hden1 : Real.exp t + (Real.exp t)⁻¹ ≠ 0 := by positivity
    have hden2 : Real.exp t * Real.exp t + 1 ≠ 0 := by positivity
    rw [he, h2]; field_simp [hp, hden1, hden2]; ring
  have hdrop0 : ∀ x : ℝ, dropCoord k (EuclideanSpace.single k x) = 0 := fun x => by
    ext j; rw [dropCoord_apply_coord, euc5_single_apply, if_neg (k.succAbove_ne j)]; rfl
  have hexp0 : ∀ s : ℝ, expScale4 k s 0 = 0 := fun s => by simp [expScale4]
  -- Part 1: `D.Φ_str (-D.T_base) (D.φ_q'.symm (insertCoord k (0, s_q))) = φ_p.symm (insertCoord k (0, s_p))`!
  have hγ₀_str : D.Φ_str (-D.T_base) (D.φ_q'.symm (insertCoord k (0, s_q))) = φ_p.symm (insertCoord k (0, s_p)) := by
    let t₀ : ℝ := T_big / 2 + 1 / 10
    have hlt_xp : rk 0 (-t₀) < -Real.tanh (T_big / 2) := by
      rw [hrk0_tanh, Real.tanh_neg]; exact neg_lt_neg (strictMono_tanh (by dsimp [t₀]; linarith))
    have hgt_xq : Real.tanh (T_big / 2) < rk 0 t₀ := by
      rw [hrk0_tanh]; exact strictMono_tanh (by dsimp [t₀]; linarith)
    have hstep_P : D.Φ_str (-t₀) (ψ_ch.symm (EuclideanSpace.single k 0)) = φ_p.symm (insertCoord k (0, s_p * Real.exp (-(1 / 5 : ℝ)))) := by
      rw [(hspine_flow 0 ⟨by norm_num, by norm_num⟩ (-t₀)).1]
      have htgt := hsingle_tgt (rk 0 (-t₀)) (by
        have hI := (hspine_flow 0 ⟨by norm_num, by norm_num⟩ (-t₀)).2.1
        rw [abs_lt]; exact ⟨by linarith only [hI.1, hδbox, hδle], by linarith only [hI.2, hδbox, hδle]⟩)
      rw [hψ_P _ htgt (by simpa [euc5_single_apply] using hlt_xp), hdrop0, hexp0]
      congr 2; rw [euc5_single_apply, if_pos rfl]
      have hrat := (tanh_ratio_identities (2 * t₀)).2.2.1
      rw [show 2 * t₀ / 2 = t₀ by ring] at hrat
      dsimp [mobiusSP]; rw [hrk0_tanh, Real.tanh_neg, hrat, mul_assoc, ← Real.exp_add]
      congr 2; dsimp [t₀, T_big]; ring
    have hstep_P' : D.Φ_str (-(T_big / 2)) (ψ_ch.symm (EuclideanSpace.single k 0)) = φ_p.symm (insertCoord k (0, s_p)) := by
      have hvec : ∀ t : ℝ, (WithLp.toLp 2 fun i : Fin 5 =>
          if i.1 < k.1 then Real.exp (-2 * t) * insertCoord k (0, s_p * Real.exp (-(1 / 5 : ℝ))) i
          else Real.exp (2 * t) * insertCoord k (0, s_p * Real.exp (-(1 / 5 : ℝ))) i : Euc5) =
          insertCoord k (0, s_p * Real.exp (2 * t - 1 / 5)) := fun t => by
        ext i; by_cases hik : i = k
        · subst hik; simp only [WithLp.ofLp_toLp, insertCoord_apply_same, lt_irrefl, ↓reduceIte]; rw [mul_left_comm, ← Real.exp_add, ← sub_eq_add_neg]
        · simp only [WithLp.ofLp_toLp]; rw [insertCoord_apply_ne k hik, insertCoord_apply_ne k hik]; split_ifs <;> simp
      have hf := (flow_morseGrad2_chart_5d D.hXstrcut_eq D.hΦs0 D.hΦs_add D.hΦs_sm.continuous D.hΦs_curve
        hrp hφp_ma hcb_p hφp_W₀ hφp_Xstr le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 10) (fun t ht => by
          rw [hvec t, Metric.mem_closedBall, dist_zero_right]
          refine (norm_insertCoord_le k 0 _).trans ?_
          rw [norm_zero, zero_add, abs_of_pos (mul_pos hsp (Real.exp_pos _))]
          have he1 : Real.exp (2 * t - 1 / 5) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [ht.2])
          nlinarith only [he1, hsp, hsp_lt, hrp]) (1 / 10) ⟨by norm_num, le_rfl⟩).1
      rw [hvec, show 2 * (1 / 10 : ℝ) - 1 / 5 = 0 by ring, Real.exp_zero, mul_one] at hf
      rw [show -(T_big / 2) = 1 / 10 + (-t₀) by dsimp [t₀]; ring, ← D.hΦs_add, hstep_P]; exact hf
    have hstep_Q : D.Φ_str t₀ (ψ_ch.symm (EuclideanSpace.single k 0)) = D.φ_q'.symm (insertCoord k (0, (s_q / 5) * Real.exp (-(1 / 5 : ℝ)))) := by
      rw [(hspine_flow 0 ⟨by norm_num, by norm_num⟩ t₀).1]
      have htgt := hsingle_tgt (rk 0 t₀) (by
        have hI := (hspine_flow 0 ⟨by norm_num, by norm_num⟩ t₀).2.1
        rw [abs_lt]; exact ⟨by linarith only [hI.1, hδbox, hδle], by linarith only [hI.2, hδbox, hδle]⟩)
      rw [hψ_Q _ htgt (by simpa [euc5_single_apply] using hgt_xq), hdrop0, hexp0]
      congr 2; rw [euc5_single_apply, if_pos rfl]
      have hrat := (tanh_ratio_identities (2 * t₀)).2.2.2.2
      rw [show 2 * t₀ / 2 = t₀ by ring] at hrat
      dsimp [mobiusSQ]; rw [hrk0_tanh, hrat, mul_assoc, ← Real.exp_add]
      congr 2; dsimp [t₀, T_big]; ring
    have hstep_Q' : D.Φ_str (T_big / 2 - D.t_in) (ψ_ch.symm (EuclideanSpace.single k 0)) = D.φ_q'.symm (insertCoord k (0, s_q)) := by
      let t_bk : ℝ := 1 / 10 + D.t_in
      have htbk_pos : 0 < t_bk := by dsimp [t_bk]; linarith only [D.htin_pos]
      have hvec : ∀ t : ℝ, (WithLp.toLp 2 fun i : Fin 5 =>
          if i.1 < k.1 + 1 then Real.exp (-2 * t) * insertCoord k (0, (s_q / 5) * Real.exp (-(1 / 5 : ℝ))) i
          else Real.exp (2 * t) * insertCoord k (0, (s_q / 5) * Real.exp (-(1 / 5 : ℝ))) i : Euc5) =
          insertCoord k (0, (s_q / 5) * Real.exp (-2 * t - 1 / 5)) := fun t => by
        ext i; by_cases hik : i = k
        · subst hik; simp only [WithLp.ofLp_toLp, insertCoord_apply_same, Nat.lt_succ_self, ↓reduceIte]; rw [mul_left_comm, ← Real.exp_add, ← sub_eq_add_neg]
        · simp only [WithLp.ofLp_toLp]; rw [insertCoord_apply_ne k hik, insertCoord_apply_ne k hik]; split_ifs <;> simp
      have hstay : ∀ t ∈ Set.Icc (-t_bk) (0 : ℝ), (WithLp.toLp 2 fun i : Fin 5 =>
          if i.1 < k.1 + 1 then Real.exp (-2 * t) * insertCoord k (0, (s_q / 5) * Real.exp (-(1 / 5 : ℝ))) i
          else Real.exp (2 * t) * insertCoord k (0, (s_q / 5) * Real.exp (-(1 / 5 : ℝ))) i : Euc5) ∈ Metric.closedBall (0 : Euc5) r_q := fun t ht => by
        rw [hvec t, Metric.mem_closedBall, dist_zero_right]
        refine (norm_insertCoord_le k 0 _).trans ?_
        rw [norm_zero, zero_add, abs_of_pos (mul_pos (by positivity) (Real.exp_pos _))]
        have he_le : Real.exp (-2 * t - 1 / 5) ≤ 5 := by
          calc Real.exp (-2 * t - 1 / 5) ≤ Real.exp (2 * D.t_in) := Real.exp_le_exp.mpr (by dsimp [t_bk] at ht; linarith only [ht.1])
            _ = 5 := D.hetin_pos
        nlinarith only [he_le, hsq, hsq_lt, hrq]
      have hΦ0 := flow_morseGrad2_chart_5d hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm.continuous hΦ₀_curve
        hrq D.hφq'_ma D.hcb_q' hφq'_W₀ D.hφq'_X (by linarith only [htbk_pos]) le_rfl hstay
      have heq := flow_eq_of_avoid_Ioo_5d (a := -t_bk) (b := 0) (fun x hxW hxK => by rw [D.hXstrcut_eq x hxW, D.hXstr_out x hxK, hXcut₀_eq x hxW])
        D.hΦs0 D.hΦs_add hΦ₀_sm.continuous D.hΦs_sm.continuous hΦ₀_curve D.hΦs_curve
        (by linarith only [htbk_pos]) (by linarith only [htbk_pos]) le_rfl (hΦ₀0 _) fun s hs => by
        refine ⟨(hΦ0 s ⟨hs.1.le, hs.2.le⟩).2, fun hk => ?_⟩
        rw [(hΦ0 s ⟨hs.1.le, hs.2.le⟩).1, hvec s] at hk
        obtain ⟨yK, hyK_ball, hzEq, hyK_gt⟩ := hK_zk _ hk
        have hcb_s := hstay s ⟨hs.1.le, hs.2.le⟩; rw [hvec s] at hcb_s
        have hy_eq := D.φ_q'.symm.injOn (D.hcb_q' hcb_s)
          (D.hcb_q' (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [hrq]) hyK_ball))) hzEq
        have hkEq : (s_q / 5) * Real.exp (-2 * s - 1 / 5) = yK k := by
          have := congrArg (fun v : Euc5 => v k) hy_eq; rwa [insertCoord_apply_same] at this
        have he_lt : Real.exp (-2 * s - 1 / 5) < 5 := by
          calc Real.exp (-2 * s - 1 / 5) < Real.exp (2 * D.t_in) := Real.exp_lt_exp.mpr (by dsimp [t_bk] at hs; linarith only [hs.1])
            _ = 5 := D.hetin_pos
        nlinarith only [hkEq, hyK_gt, he_lt, hsq]
      rw [show T_big / 2 - D.t_in = (-t_bk) + t₀ by dsimp [t_bk, t₀]; ring, ← D.hΦs_add, hstep_Q,
        heq (-t_bk) ⟨le_rfl, by linarith only [htbk_pos]⟩, (hΦ0 (-t_bk) ⟨le_rfl, by linarith only [htbk_pos]⟩).1, hvec (-t_bk)]
      congr 2; rw [show -2 * (-t_bk) - 1 / 5 = 2 * D.t_in by dsimp [t_bk]; ring, D.hetin_pos]; ring
    calc D.Φ_str (-D.T_base) (D.φ_q'.symm (insertCoord k (0, s_q)))
        = D.Φ_str (-D.T_base) (D.Φ_str (T_big / 2 - D.t_in) (ψ_ch.symm (EuclideanSpace.single k 0))) := by rw [← hstep_Q']
      _ = D.Φ_str (-(T_big / 2)) (ψ_ch.symm (EuclideanSpace.single k 0)) := by
          rw [D.hΦs_add]; congr 1; dsimp [T_big]; ring
      _ = φ_p.symm (insertCoord k (0, s_p)) := hstep_P'
  -- Also record `D.Φ_str (-(T_big/2)) (ψ_ch.symm 0)` and `D.Φ_str (T_big/2) (ψ_ch.symm 0)` for the spine `F`-bounds!
  have hstep_P_half : D.Φ_str (-(T_big / 2)) (ψ_ch.symm (EuclideanSpace.single k 0)) = φ_p.symm (insertCoord k (0, s_p)) := by
    let t₀ : ℝ := T_big / 2 + 1 / 10
    have hlt_xp : rk 0 (-t₀) < -Real.tanh (T_big / 2) := by
      rw [hrk0_tanh, Real.tanh_neg]; exact neg_lt_neg (strictMono_tanh (by dsimp [t₀]; linarith))
    have hstep_P : D.Φ_str (-t₀) (ψ_ch.symm (EuclideanSpace.single k 0)) = φ_p.symm (insertCoord k (0, s_p * Real.exp (-(1 / 5 : ℝ)))) := by
      rw [(hspine_flow 0 ⟨by norm_num, by norm_num⟩ (-t₀)).1]
      have htgt := hsingle_tgt (rk 0 (-t₀)) (by
        have hI := (hspine_flow 0 ⟨by norm_num, by norm_num⟩ (-t₀)).2.1
        rw [abs_lt]; exact ⟨by linarith only [hI.1, hδbox, hδle], by linarith only [hI.2, hδbox, hδle]⟩)
      rw [hψ_P _ htgt (by simpa [euc5_single_apply] using hlt_xp), hdrop0, hexp0]
      congr 2; rw [euc5_single_apply, if_pos rfl]
      have hrat := (tanh_ratio_identities (2 * t₀)).2.2.1
      rw [show 2 * t₀ / 2 = t₀ by ring] at hrat
      dsimp [mobiusSP]; rw [hrk0_tanh, Real.tanh_neg, hrat, mul_assoc, ← Real.exp_add]
      congr 2; dsimp [t₀, T_big]; ring
    have hvec : ∀ t : ℝ, (WithLp.toLp 2 fun i : Fin 5 =>
        if i.1 < k.1 then Real.exp (-2 * t) * insertCoord k (0, s_p * Real.exp (-(1 / 5 : ℝ))) i
        else Real.exp (2 * t) * insertCoord k (0, s_p * Real.exp (-(1 / 5 : ℝ))) i : Euc5) =
        insertCoord k (0, s_p * Real.exp (2 * t - 1 / 5)) := fun t => by
      ext i; by_cases hik : i = k
      · subst hik; simp only [WithLp.ofLp_toLp, insertCoord_apply_same, lt_irrefl, ↓reduceIte]; rw [mul_left_comm, ← Real.exp_add, ← sub_eq_add_neg]
      · simp only [WithLp.ofLp_toLp]; rw [insertCoord_apply_ne k hik, insertCoord_apply_ne k hik]; split_ifs <;> simp
    have hf := (flow_morseGrad2_chart_5d D.hXstrcut_eq D.hΦs0 D.hΦs_add D.hΦs_sm.continuous D.hΦs_curve
      hrp hφp_ma hcb_p hφp_W₀ hφp_Xstr le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 10) (fun t ht => by
        rw [hvec t, Metric.mem_closedBall, dist_zero_right]
        refine (norm_insertCoord_le k 0 _).trans ?_
        rw [norm_zero, zero_add, abs_of_pos (mul_pos hsp (Real.exp_pos _))]
        have he1 : Real.exp (2 * t - 1 / 5) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [ht.2])
        nlinarith only [he1, hsp, hsp_lt, hrp]) (1 / 10) ⟨by norm_num, le_rfl⟩).1
    rw [hvec, show 2 * (1 / 10 : ℝ) - 1 / 5 = 0 by ring, Real.exp_zero, mul_one] at hf
    rw [show -(T_big / 2) = 1 / 10 + (-t₀) by dsimp [t₀]; ring, ← D.hΦs_add, hstep_P]; exact hf
  have hstep_Q_half : D.Φ_str (T_big / 2) (ψ_ch.symm (EuclideanSpace.single k 0)) = D.φ_q'.symm (insertCoord k (0, s_q / 5)) := by
    let t₀ : ℝ := T_big / 2 + 1 / 10
    have hgt_xq : Real.tanh (T_big / 2) < rk 0 t₀ := by
      rw [hrk0_tanh]; exact strictMono_tanh (by dsimp [t₀]; linarith)
    have hstep_Q : D.Φ_str t₀ (ψ_ch.symm (EuclideanSpace.single k 0)) = D.φ_q'.symm (insertCoord k (0, (s_q / 5) * Real.exp (-(1 / 5 : ℝ)))) := by
      rw [(hspine_flow 0 ⟨by norm_num, by norm_num⟩ t₀).1]
      have htgt := hsingle_tgt (rk 0 t₀) (by
        have hI := (hspine_flow 0 ⟨by norm_num, by norm_num⟩ t₀).2.1
        rw [abs_lt]; exact ⟨by linarith only [hI.1, hδbox, hδle], by linarith only [hI.2, hδbox, hδle]⟩)
      rw [hψ_Q _ htgt (by simpa [euc5_single_apply] using hgt_xq), hdrop0, hexp0]
      congr 2; rw [euc5_single_apply, if_pos rfl]
      have hrat := (tanh_ratio_identities (2 * t₀)).2.2.2.2
      rw [show 2 * t₀ / 2 = t₀ by ring] at hrat
      dsimp [mobiusSQ]; rw [hrk0_tanh, hrat, mul_assoc, ← Real.exp_add]
      congr 2; dsimp [t₀, T_big]; ring
    have hvec : ∀ t : ℝ, (WithLp.toLp 2 fun i : Fin 5 =>
        if i.1 < k.1 + 1 then Real.exp (-2 * t) * insertCoord k (0, (s_q / 5) * Real.exp (-(1 / 5 : ℝ))) i
        else Real.exp (2 * t) * insertCoord k (0, (s_q / 5) * Real.exp (-(1 / 5 : ℝ))) i : Euc5) =
        insertCoord k (0, (s_q / 5) * Real.exp (-2 * t - 1 / 5)) := fun t => by
      ext i; by_cases hik : i = k
      · subst hik; simp only [WithLp.ofLp_toLp, insertCoord_apply_same, Nat.lt_succ_self, ↓reduceIte]; rw [mul_left_comm, ← Real.exp_add, ← sub_eq_add_neg]
      · simp only [WithLp.ofLp_toLp]; rw [insertCoord_apply_ne k hik, insertCoord_apply_ne k hik]; split_ifs <;> simp
    have hstay : ∀ t ∈ Set.Icc (-(1 / 10 : ℝ)) (0 : ℝ), (WithLp.toLp 2 fun i : Fin 5 =>
        if i.1 < k.1 + 1 then Real.exp (-2 * t) * insertCoord k (0, (s_q / 5) * Real.exp (-(1 / 5 : ℝ))) i
        else Real.exp (2 * t) * insertCoord k (0, (s_q / 5) * Real.exp (-(1 / 5 : ℝ))) i : Euc5) ∈ Metric.closedBall (0 : Euc5) r_q := fun t ht => by
      rw [hvec t, Metric.mem_closedBall, dist_zero_right]
      refine (norm_insertCoord_le k 0 _).trans ?_
      rw [norm_zero, zero_add, abs_of_pos (mul_pos (by positivity) (Real.exp_pos _))]
      have he1 : Real.exp (-2 * t - 1 / 5) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [ht.1])
      nlinarith only [he1, hsq, hsq_lt, hrq]
    have hΦ0 := flow_morseGrad2_chart_5d hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm.continuous hΦ₀_curve
      hrq D.hφq'_ma D.hcb_q' hφq'_W₀ D.hφq'_X (by norm_num) le_rfl hstay
    have heq := flow_eq_of_avoid_Ioo_5d (a := -(1 / 10 : ℝ)) (b := 0) (fun x hxW hxK => by rw [D.hXstrcut_eq x hxW, D.hXstr_out x hxK, hXcut₀_eq x hxW])
      D.hΦs0 D.hΦs_add hΦ₀_sm.continuous D.hΦs_sm.continuous hΦ₀_curve D.hΦs_curve
      (by norm_num) (by norm_num) le_rfl (hΦ₀0 _) fun s hs => by
      refine ⟨(hΦ0 s ⟨hs.1.le, hs.2.le⟩).2, fun hk => ?_⟩
      rw [(hΦ0 s ⟨hs.1.le, hs.2.le⟩).1, hvec s] at hk
      obtain ⟨yK, hyK_ball, hzEq, hyK_gt⟩ := hK_zk _ hk
      have hcb_s := hstay s ⟨hs.1.le, hs.2.le⟩; rw [hvec s] at hcb_s
      have hy_eq := D.φ_q'.symm.injOn (D.hcb_q' hcb_s)
        (D.hcb_q' (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [hrq]) hyK_ball))) hzEq
      have hkEq : (s_q / 5) * Real.exp (-2 * s - 1 / 5) = yK k := by
        have := congrArg (fun v : Euc5 => v k) hy_eq; rwa [insertCoord_apply_same] at this
      have he1 : Real.exp (-2 * s - 1 / 5) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hs.1])
      nlinarith only [hkEq, hyK_gt, he1, hsq]
    rw [show T_big / 2 = -(1 / 10 : ℝ) + t₀ by dsimp [t₀]; ring, ← D.hΦs_add, hstep_Q,
      heq (-(1 / 10 : ℝ)) ⟨le_rfl, by norm_num⟩, (hΦ0 (-(1 / 10 : ℝ)) ⟨le_rfl, by norm_num⟩).1, hvec (-(1 / 10 : ℝ))]
    congr 2; rw [show -2 * -(1 / 10 : ℝ) - 1 / 5 = 0 by ring, Real.exp_zero, mul_one]
  refine ⟨hγ₀_str, ?_, ?_, ?_, ?_⟩
  · -- Part 2: `x ∈ (-1, 1 + 2δ/3]`, `t ≥ 0` ⇒ `F (D.Φ_str t (ψ_ch.symm (single k x))) ≤ F q`!
    intro x hx t ht
    by_cases hx1 : x < 1
    · have hIoo : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨hx.1, hx1⟩
      -- Pick `T₁ ≥ t` large enough so `rk x T₁ > tanh(T_big / 2)` (Piece Q)!
      let T₁ : ℝ := max t ((1 / 2 : ℝ) * Real.log (((1 - x) / (1 + x)) * Real.exp (T_big + 1)))
      have hT1_ge : t ≤ T₁ := le_max_left _ _
      have hle_F : F (D.Φ_str t (ψ_ch.symm (EuclideanSpace.single k x))) ≤ F (D.Φ_str T₁ (ψ_ch.symm (EuclideanSpace.single k x))) :=
        flow_mono_F_5d hF D.hXstrcut_eq hXstr_nn D.hΦs_curve hT1_ge fun s _ => by
          rw [(hspine_flow x ⟨hx.1.le, hx1.le⟩ s).1]
          have hI := (hspine_flow x ⟨hx.1.le, hx1.le⟩ s).2.1
          exact hψ_W₀ (ψ_ch.map_target (hsingle_tgt _ (by rw [abs_lt]; exact ⟨by linarith only [hI.1, hδbox, hδle], by linarith only [hI.2, hδbox, hδle]⟩)))
      have hrk_gt : Real.tanh (T_big / 2) < rk x T₁ := by
        have hrat_pos : 0 < ((1 - x) / (1 + x)) * Real.exp (T_big + 1) := mul_pos (div_pos (by linarith only [hx1]) (by linarith only [hx.1])) (Real.exp_pos _)
        have he_ge : ((1 - x) / (1 + x)) * Real.exp (T_big + 1) ≤ Real.exp (2 * T₁) := by
          have h1 : (1 / 2 : ℝ) * Real.log (((1 - x) / (1 + x)) * Real.exp (T_big + 1)) ≤ T₁ := le_max_right _ _
          calc ((1 - x) / (1 + x)) * Real.exp (T_big + 1) = Real.exp (Real.log (((1 - x) / (1 + x)) * Real.exp (T_big + 1))) := (Real.exp_log hrat_pos).symm
            _ ≤ Real.exp (2 * T₁) := Real.exp_le_exp.mpr (by linarith only [h1])
        have hmul : (1 - x) * Real.exp (T_big + 1) ≤ (1 + x) * Real.exp (2 * T₁) := by
          have h1 := mul_le_mul_of_nonneg_left he_ge (show 0 ≤ 1 + x by linarith only [hx.1])
          convert h1 using 1; field_simp [(show 1 + x ≠ 0 by linarith only [hx.1])]
        have hth := (tanh_ratio_identities T_big).2.2.2.1
        have hxq_I := (tanh_ratio_identities T_big).2.1
        have hden : 0 < (1 + x) * Real.exp (2 * T₁) + (1 - x) := by nlinarith only [hx.1, hx1, Real.exp_pos (2 * T₁)]
        dsimp [rk]; rw [lt_div_iff₀ hden]
        have h1 : Real.exp T_big < Real.exp (T_big + 1) := Real.exp_lt_exp.mpr (by linarith)
        have h2 : (1 + Real.tanh (T_big / 2)) / (1 - Real.tanh (T_big / 2)) < Real.exp (T_big + 1) := by linarith only [hth, h1]
        have h3 : (1 - x) * (1 + Real.tanh (T_big / 2)) < (1 - Real.tanh (T_big / 2)) * ((1 - x) * Real.exp (T_big + 1)) := by
          have := (div_lt_iff₀ (show 0 < 1 - Real.tanh (T_big / 2) by linarith only [hxq_I.2])).mp h2
          nlinarith only [this, hx1]
        nlinarith only [h3, hmul, hxq_I.2]
      have hI1 := (hspine_flow x ⟨hx.1.le, hx1.le⟩ T₁).2.2 hIoo
      have hT1_eq : D.Φ_str T₁ (ψ_ch.symm (EuclideanSpace.single k x)) =
          D.φ_q'.symm (insertCoord k (0, mobiusSQ (s_q / 5) T_big (rk x T₁))) := by
        rw [(hspine_flow x ⟨hx.1.le, hx1.le⟩ T₁).1]
        have htgt := hsingle_tgt (rk x T₁) (by rw [abs_lt]; exact ⟨by linarith only [hI1.1, hδbox, hδle], by linarith only [hI1.2, hδbox, hδle]⟩)
        rw [hψ_Q _ htgt (by simpa [euc5_single_apply] using hrk_gt), hdrop0, hexp0, euc5_single_apply, if_pos rfl]
      have hzk_lt : |mobiusSQ (s_q / 5) T_big (rk x T₁)| < s_q / 5 := by
        have hpos : 0 < mobiusSQ (s_q / 5) T_big (rk x T₁) := by
          dsimp [mobiusSQ]; exact mul_pos (mul_pos (by positivity) (Real.exp_pos _)) (div_pos (by linarith only [hI1.2]) (by linarith only [hI1.1]))
        rw [abs_of_pos hpos]; dsimp [mobiusSQ]
        have hrat_lt : (1 - rk x T₁) / (1 + rk x T₁) < Real.exp (-T_big) := by
          rw [← (tanh_ratio_identities T_big).2.2.2.2]
          have h1 := (tanh_ratio_identities T_big).2.1
          rw [div_lt_div_iff₀ (by linarith only [hI1.1]) (by linarith only [h1.1])]; nlinarith only [hrk_gt]
        have hmul := mul_lt_mul_of_pos_left hrat_lt (mul_pos (show 0 < s_q / 5 by positivity) (Real.exp_pos T_big))
        rw [mul_assoc (s_q / 5) (Real.exp T_big) (Real.exp (-T_big)), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
        exact hmul
      have hcb_q1 : insertCoord k (0, mobiusSQ (s_q / 5) T_big (rk x T₁)) ∈ Metric.closedBall (0 : Euc5) r_q := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_insertCoord_le k 0 _).trans (by rw [norm_zero, zero_add]; linarith only [hzk_lt, hsq_lt, hrq])
      have hF1_le : F (D.Φ_str T₁ (ψ_ch.symm (EuclideanSpace.single k x))) ≤ F q := by
        rw [hT1_eq, D.hφq'_F _ hcb_q1]; rw [morseQuad_eq_sum_ite]
        rw [Finset.sum_eq_single k (fun i _ hik => by rw [insertCoord_apply_ne k hik]; split_ifs <;> simp) (by simp)]
        simp [Nat.lt_succ_self, sq_nonneg]
      exact hle_F.trans hF1_le
    · push Not at hx1
      have hgt_xq : Real.tanh (T_big / 2) < x := (tanh_ratio_identities T_big).2.1.2.trans_le hx1
      have htgt := hsingle_tgt x (by rw [abs_lt]; exact ⟨by linarith only [hx1, hδbox, hδle], by linarith only [hx.2, hδbox, hδle]⟩)
      have hx_eq : ψ_ch.symm (EuclideanSpace.single k x) = D.φ_q'.symm (insertCoord k (0, mobiusSQ (s_q / 5) T_big x)) := by
        rw [hψ_Q _ htgt (by simpa [euc5_single_apply] using hgt_xq), hdrop0, hexp0, euc5_single_apply, if_pos rfl]
      let z_k : ℝ := mobiusSQ (s_q / 5) T_big x
      have hzk_np : z_k ≤ 0 := by
        dsimp [z_k, mobiusSQ]; exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) (Real.exp_pos _).le)
          (div_nonpos_of_nonpos_of_nonneg (by linarith only [hx1]) (by linarith only [hx1]))
      have hzk_bd : |z_k| < r_q / 2 := by
        have hmono : mobiusSQ (s_q / 5) T_big (1 + 2 * δ_box / 3) ≤ z_k := by
          dsimp [z_k, mobiusSQ]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ (by linarith only [hδbox]) (by linarith only [hx1])]; nlinarith only [hx.2]
        rw [abs_of_nonpos hzk_np]
        have h1 : |mobiusSQ (s_q / 5) T_big (1 + 2 * δ_box / 3)| = -mobiusSQ (s_q / 5) T_big (1 + 2 * δ_box / 3) :=
          abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg (by linarith only [hδbox]) (by linarith only [hδbox])))
        linarith only [hmono, h1, hsq_mob]
      have hvec : ∀ s : ℝ, (WithLp.toLp 2 fun i : Fin 5 =>
          if i.1 < k.1 + 1 then Real.exp (-2 * s) * insertCoord k (0, z_k) i
          else Real.exp (2 * s) * insertCoord k (0, z_k) i : Euc5) = insertCoord k (0, Real.exp (-2 * s) * z_k) := fun s => by
        ext i; by_cases hik : i = k
        · subst hik; simp [insertCoord_apply_same, Nat.lt_succ_self]
        · simp only [WithLp.ofLp_toLp]; rw [insertCoord_apply_ne k hik, insertCoord_apply_ne k hik]; split_ifs <;> simp
      have hstay : ∀ s ∈ Set.Icc (0 : ℝ) t, (WithLp.toLp 2 fun i : Fin 5 =>
          if i.1 < k.1 + 1 then Real.exp (-2 * s) * insertCoord k (0, z_k) i
          else Real.exp (2 * s) * insertCoord k (0, z_k) i : Euc5) ∈ Metric.closedBall (0 : Euc5) r_q := fun s hs => by
        rw [hvec s, Metric.mem_closedBall, dist_zero_right]
        refine (norm_insertCoord_le k 0 _).trans ?_
        rw [norm_zero, zero_add, abs_mul, abs_of_pos (Real.exp_pos _)]
        have he1 : Real.exp (-2 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hs.1])
        nlinarith only [he1, hzk_bd, abs_nonneg z_k, hrq]
      have hΦ0 := flow_morseGrad2_chart_5d hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm.continuous hΦ₀_curve
        hrq D.hφq'_ma D.hcb_q' hφq'_W₀ D.hφq'_X le_rfl ht hstay
      have heq := flow_eq_of_avoid_Ioo_5d (a := 0) (b := t) (fun w hwW hwK => by rw [D.hXstrcut_eq w hwW, D.hXstr_out w hwK, hXcut₀_eq w hwW])
        D.hΦs0 D.hΦs_add hΦ₀_sm.continuous D.hΦs_sm.continuous hΦ₀_curve D.hΦs_curve
        ht le_rfl ht (hΦ₀0 _) fun s hs => by
        refine ⟨(hΦ0 s ⟨hs.1.le, hs.2.le⟩).2, fun hk => ?_⟩
        rw [(hΦ0 s ⟨hs.1.le, hs.2.le⟩).1, hvec s] at hk
        obtain ⟨yK, hyK_ball, hzEq, hyK_gt⟩ := hK_zk _ hk
        have hcb_s := hstay s ⟨hs.1.le, hs.2.le⟩; rw [hvec s] at hcb_s
        have hy_eq := D.φ_q'.symm.injOn (D.hcb_q' hcb_s)
          (D.hcb_q' (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [hrq]) hyK_ball))) hzEq
        have hkEq : Real.exp (-2 * s) * z_k = yK k := by
          have := congrArg (fun v : Euc5 => v k) hy_eq; rwa [insertCoord_apply_same] at this
        have hnp : Real.exp (-2 * s) * z_k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hzk_np
        linarith only [hkEq, hyK_gt, hnp, hsq]
      have hcb_t := hstay t ⟨ht, le_rfl⟩; rw [hvec t] at hcb_t
      rw [hx_eq, heq t ⟨ht, le_rfl⟩, (hΦ0 t ⟨ht, le_rfl⟩).1, hvec t, D.hφq'_F _ hcb_t]
      rw [morseQuad_eq_sum_ite]
      rw [Finset.sum_eq_single k (fun i _ hik => by rw [insertCoord_apply_ne k hik]; split_ifs <;> simp) (by simp)]
      simp [Nat.lt_succ_self, sq_nonneg]
  · -- Part 3: `x ∈ [-(1 + 2δ/3), 1)`, `t ≤ 0` ⇒ `F p ≤ F (D.Φ_str t (ψ_ch.symm (single k x)))`!
    intro x hx t ht
    by_cases hxm1 : -1 < x
    · have hIoo : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨hxm1, hx.2⟩
      let T₁ : ℝ := min t ((1 / 2 : ℝ) * Real.log (((1 - x) / (1 + x)) * Real.exp (-(T_big + 1))))
      have hT1_le : T₁ ≤ t := min_le_left _ _
      have hle_F : F (D.Φ_str T₁ (ψ_ch.symm (EuclideanSpace.single k x))) ≤ F (D.Φ_str t (ψ_ch.symm (EuclideanSpace.single k x))) :=
        flow_mono_F_5d hF D.hXstrcut_eq hXstr_nn D.hΦs_curve hT1_le fun s _ => by
          rw [(hspine_flow x ⟨hxm1.le, hx.2.le⟩ s).1]
          have hI := (hspine_flow x ⟨hxm1.le, hx.2.le⟩ s).2.1
          exact hψ_W₀ (ψ_ch.map_target (hsingle_tgt _ (by rw [abs_lt]; exact ⟨by linarith only [hI.1, hδbox, hδle], by linarith only [hI.2, hδbox, hδle]⟩)))
      have hrk_lt : rk x T₁ < -Real.tanh (T_big / 2) := by
        have hrat_pos : 0 < ((1 - x) / (1 + x)) * Real.exp (-(T_big + 1)) := mul_pos (div_pos (by linarith only [hx.2]) (by linarith only [hxm1])) (Real.exp_pos _)
        have he_le : Real.exp (2 * T₁) ≤ ((1 - x) / (1 + x)) * Real.exp (-(T_big + 1)) := by
          have h1 : T₁ ≤ (1 / 2 : ℝ) * Real.log (((1 - x) / (1 + x)) * Real.exp (-(T_big + 1))) := min_le_right _ _
          calc Real.exp (2 * T₁) ≤ Real.exp (Real.log (((1 - x) / (1 + x)) * Real.exp (-(T_big + 1)))) := Real.exp_le_exp.mpr (by linarith only [h1])
            _ = _ := Real.exp_log hrat_pos
        have hmul : (1 + x) * Real.exp (2 * T₁) ≤ (1 - x) * Real.exp (-(T_big + 1)) := by
          have h1 := mul_le_mul_of_nonneg_left he_le (show 0 ≤ 1 + x by linarith only [hxm1])
          convert h1 using 1; field_simp [(show 1 + x ≠ 0 by linarith only [hxm1])]
        have hth := (tanh_ratio_identities T_big).2.2.1
        have hxp_I := (tanh_ratio_identities T_big).1
        have hden : 0 < (1 + x) * Real.exp (2 * T₁) + (1 - x) := by nlinarith only [hxm1, hx.2, Real.exp_pos (2 * T₁)]
        dsimp [rk]; rw [div_lt_iff₀ hden]
        have h1 : Real.exp (-(T_big + 1)) < Real.exp (-T_big) := Real.exp_lt_exp.mpr (by linarith)
        have h2 : Real.exp (-(T_big + 1)) < (1 + -Real.tanh (T_big / 2)) / (1 - -Real.tanh (T_big / 2)) := by linarith only [hth, h1]
        have h3 : (1 - -Real.tanh (T_big / 2)) * ((1 - x) * Real.exp (-(T_big + 1))) < (1 - x) * (1 + -Real.tanh (T_big / 2)) := by
          have := (lt_div_iff₀ (show 0 < 1 - -Real.tanh (T_big / 2) by linarith only [hxp_I.2])).mp h2
          nlinarith only [this, hx.2]
        nlinarith only [h3, hmul, hxp_I.2]
      have hI1 := (hspine_flow x ⟨hxm1.le, hx.2.le⟩ T₁).2.2 hIoo
      have hT1_eq : D.Φ_str T₁ (ψ_ch.symm (EuclideanSpace.single k x)) =
          φ_p.symm (insertCoord k (0, mobiusSP s_p T_big (rk x T₁))) := by
        rw [(hspine_flow x ⟨hxm1.le, hx.2.le⟩ T₁).1]
        have htgt := hsingle_tgt (rk x T₁) (by rw [abs_lt]; exact ⟨by linarith only [hI1.1, hδbox, hδle], by linarith only [hI1.2, hδbox, hδle]⟩)
        rw [hψ_P _ htgt (by simpa [euc5_single_apply] using hrk_lt), hdrop0, hexp0, euc5_single_apply, if_pos rfl]
      have hzk_lt : |mobiusSP s_p T_big (rk x T₁)| < s_p := by
        have hpos : 0 < mobiusSP s_p T_big (rk x T₁) := by
          dsimp [mobiusSP]; exact mul_pos (mul_pos hsp (Real.exp_pos _)) (div_pos (by linarith only [hI1.1]) (by linarith only [hI1.2]))
        rw [abs_of_pos hpos]; dsimp [mobiusSP]
        have hrat_lt : (1 + rk x T₁) / (1 - rk x T₁) < Real.exp (-T_big) := by
          rw [← (tanh_ratio_identities T_big).2.2.1]
          have h1 := (tanh_ratio_identities T_big).1
          rw [div_lt_div_iff₀ (by linarith only [hI1.2]) (by linarith only [h1.2])]; nlinarith only [hrk_lt]
        have hmul := mul_lt_mul_of_pos_left hrat_lt (mul_pos hsp (Real.exp_pos T_big))
        rw [mul_assoc s_p (Real.exp T_big) (Real.exp (-T_big)), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
        exact hmul
      have hcb_p1 : insertCoord k (0, mobiusSP s_p T_big (rk x T₁)) ∈ Metric.closedBall (0 : Euc5) r_p := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_insertCoord_le k 0 _).trans (by rw [norm_zero, zero_add]; linarith only [hzk_lt, hsp_lt, hrp])
      have hFp_le : F p ≤ F (D.Φ_str T₁ (ψ_ch.symm (EuclideanSpace.single k x))) := by
        rw [hT1_eq, hφp_F _ hcb_p1]; rw [morseQuad_eq_sum_ite]
        rw [Finset.sum_eq_single k (fun i _ hik => by rw [insertCoord_apply_ne k hik]; split_ifs <;> simp) (by simp)]
        simp [lt_irrefl, sq_nonneg]
      exact hFp_le.trans hle_F
    · push Not at hxm1
      have hlt_xp : x < -Real.tanh (T_big / 2) := hxm1.trans_lt (tanh_ratio_identities T_big).1.1
      have htgt := hsingle_tgt x (by rw [abs_lt]; exact ⟨by linarith only [hx.1, hδbox, hδle], by linarith only [hxm1, hδbox, hδle]⟩)
      have hx_eq : ψ_ch.symm (EuclideanSpace.single k x) = φ_p.symm (insertCoord k (0, mobiusSP s_p T_big x)) := by
        rw [hψ_P _ htgt (by simpa [euc5_single_apply] using hlt_xp), hdrop0, hexp0, euc5_single_apply, if_pos rfl]
      let z_k : ℝ := mobiusSP s_p T_big x
      have hzk_np : z_k ≤ 0 := by
        dsimp [z_k, mobiusSP]; exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hsp.le (Real.exp_pos _).le)
          (div_nonpos_of_nonpos_of_nonneg (by linarith only [hxm1]) (by linarith only [hxm1]))
      have hzk_bd : |z_k| < r_p / 2 := by
        have hmono : mobiusSP s_p T_big (-(1 + 2 * δ_box / 3)) ≤ z_k := by
          dsimp [z_k, mobiusSP]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ (by linarith only [hδbox]) (by linarith only [hxm1])]; nlinarith only [hx.1]
        rw [abs_of_nonpos hzk_np]
        have h1 : |mobiusSP s_p T_big (-(1 + 2 * δ_box / 3))| = -mobiusSP s_p T_big (-(1 + 2 * δ_box / 3)) :=
          abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg (by linarith only [hδbox]) (by linarith only [hδbox])))
        linarith only [hmono, h1, hsp_mob]
      have hvec : ∀ s : ℝ, (WithLp.toLp 2 fun i : Fin 5 =>
          if i.1 < k.1 then Real.exp (-2 * s) * insertCoord k (0, z_k) i
          else Real.exp (2 * s) * insertCoord k (0, z_k) i : Euc5) = insertCoord k (0, Real.exp (2 * s) * z_k) := fun s => by
        ext i; by_cases hik : i = k
        · subst hik; simp [insertCoord_apply_same, lt_irrefl]
        · simp only [WithLp.ofLp_toLp]; rw [insertCoord_apply_ne k hik, insertCoord_apply_ne k hik]; split_ifs <;> simp
      have hstay : ∀ s ∈ Set.Icc t (0 : ℝ), (WithLp.toLp 2 fun i : Fin 5 =>
          if i.1 < k.1 then Real.exp (-2 * s) * insertCoord k (0, z_k) i
          else Real.exp (2 * s) * insertCoord k (0, z_k) i : Euc5) ∈ Metric.closedBall (0 : Euc5) r_p := fun s hs => by
        rw [hvec s, Metric.mem_closedBall, dist_zero_right]
        refine (norm_insertCoord_le k 0 _).trans ?_
        rw [norm_zero, zero_add, abs_mul, abs_of_pos (Real.exp_pos _)]
        have he1 : Real.exp (2 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hs.2])
        nlinarith only [he1, hzk_bd, abs_nonneg z_k, hrp]
      have hf := (flow_morseGrad2_chart_5d D.hXstrcut_eq D.hΦs0 D.hΦs_add D.hΦs_sm.continuous D.hΦs_curve
        hrp hφp_ma hcb_p hφp_W₀ hφp_Xstr ht le_rfl hstay t ⟨le_rfl, ht⟩).1
      have hcb_t := hstay t ⟨le_rfl, ht⟩; rw [hvec t] at hcb_t
      rw [hx_eq, hf, hvec t, hφp_F _ hcb_t]
      rw [morseQuad_eq_sum_ite]
      rw [Finset.sum_eq_single k (fun i _ hik => by rw [insertCoord_apply_ne k hik]; split_ifs <;> simp) (by simp)]
      simp [lt_irrefl, sq_nonneg]
  · -- Part 4: `x ∈ [-tanh(T_big/2), 1)` ⇒ `F p + s_p² ≤ F (ψ_ch.symm (single k x))`!
    intro x hx
    have hx_gt : -1 < x := (tanh_ratio_identities T_big).1.1.trans_le hx.1
    let t_x : ℝ := (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x))
    have htx_ge : -(T_big / 2) ≤ t_x := by
      have h1 : Real.exp (-T_big) ≤ (1 + x) / (1 - x) := by
        rw [← (tanh_ratio_identities T_big).2.2.1]
        have hI := (tanh_ratio_identities T_big).1
        rw [div_le_div_iff₀ (by linarith only [hI.2]) (by linarith only [hx.2])]; nlinarith only [hx.1]
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rw [Real.log_exp] at h2; dsimp [t_x]; linarith only [h2]
    have hrk_eq : rk 0 t_x = x := by
      have hrat : 0 < (1 + x) / (1 - x) := div_pos (by linarith only [hx_gt]) (by linarith only [hx.2])
      dsimp [rk]; rw [show 2 * t_x = Real.log ((1 + x) / (1 - x)) by dsimp [t_x]; ring, Real.exp_log hrat]
      field_simp [(show 1 - x ≠ 0 by linarith only [hx.2]), (show (1 + x) + (1 - x) ≠ 0 by linarith)]; ring
    have hle := flow_mono_F_5d (x := ψ_ch.symm (EuclideanSpace.single k 0)) hF D.hXstrcut_eq hXstr_nn D.hΦs_curve htx_ge fun s _ => by
      rw [(hspine_flow 0 ⟨by norm_num, by norm_num⟩ s).1]
      have hI := (hspine_flow 0 ⟨by norm_num, by norm_num⟩ s).2.1
      exact hψ_W₀ (ψ_ch.map_target (hsingle_tgt _ (by rw [abs_lt]; exact ⟨by linarith only [hI.1, hδbox, hδle], by linarith only [hI.2, hδbox, hδle]⟩)))
    rw [hstep_P_half, (hspine_flow 0 ⟨by norm_num, by norm_num⟩ t_x).1, hrk_eq] at hle
    have hFsp : F (φ_p.symm (insertCoord k (0, s_p))) = F p + s_p ^ 2 := by
      have hcb : insertCoord k (0, s_p) ∈ Metric.closedBall (0 : Euc5) r_p := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_insertCoord_le k 0 _).trans (by rw [norm_zero, zero_add, abs_of_pos hsp]; linarith only [hsp_lt, hrp])
      rw [hφp_F _ hcb]; rw [morseQuad_eq_sum_ite]
      rw [Finset.sum_eq_single k (fun i _ hik => by rw [insertCoord_apply_ne k hik]; split_ifs <;> simp) (by simp)]
      simp [lt_irrefl, insertCoord_apply_same]
    linarith only [hle, hFsp]
  · -- Part 5: `x ∈ (-1, tanh(T_big/2)]` ⇒ `F (ψ_ch.symm (single k x)) ≤ F q - (s_q / 5)²`!
    intro x hx
    have hx_lt : x < 1 := hx.2.trans_lt (tanh_ratio_identities T_big).2.1.2
    let t_x : ℝ := (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x))
    have htx_le : t_x ≤ T_big / 2 := by
      have h1 : (1 + x) / (1 - x) ≤ Real.exp T_big := by
        rw [← (tanh_ratio_identities T_big).2.2.2.1]
        have hI := (tanh_ratio_identities T_big).2.1
        rw [div_le_div_iff₀ (by linarith only [hx_lt]) (by linarith only [hI.2])]; nlinarith only [hx.2]
      have h2 := Real.log_le_log (div_pos (by linarith only [hx.1]) (by linarith only [hx_lt])) h1
      rw [Real.log_exp] at h2; dsimp [t_x]; linarith only [h2]
    have hrk_eq : rk 0 t_x = x := by
      have hrat : 0 < (1 + x) / (1 - x) := div_pos (by linarith only [hx.1]) (by linarith only [hx_lt])
      dsimp [rk]; rw [show 2 * t_x = Real.log ((1 + x) / (1 - x)) by dsimp [t_x]; ring, Real.exp_log hrat]
      field_simp [(show 1 - x ≠ 0 by linarith only [hx_lt]), (show (1 + x) + (1 - x) ≠ 0 by linarith)]; ring
    have hle := flow_mono_F_5d (x := ψ_ch.symm (EuclideanSpace.single k 0)) hF D.hXstrcut_eq hXstr_nn D.hΦs_curve htx_le fun s _ => by
      rw [(hspine_flow 0 ⟨by norm_num, by norm_num⟩ s).1]
      have hI := (hspine_flow 0 ⟨by norm_num, by norm_num⟩ s).2.1
      exact hψ_W₀ (ψ_ch.map_target (hsingle_tgt _ (by rw [abs_lt]; exact ⟨by linarith only [hI.1, hδbox, hδle], by linarith only [hI.2, hδbox, hδle]⟩)))
    rw [hstep_Q_half, (hspine_flow 0 ⟨by norm_num, by norm_num⟩ t_x).1, hrk_eq] at hle
    have hFsq : F (D.φ_q'.symm (insertCoord k (0, s_q / 5))) = F q - (s_q / 5) ^ 2 := by
      have hcb : insertCoord k (0, s_q / 5) ∈ Metric.closedBall (0 : Euc5) r_q := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_insertCoord_le k 0 _).trans (by rw [norm_zero, zero_add, abs_of_pos (by positivity)]; linarith only [hsq_lt, hrq])
      rw [D.hφq'_F _ hcb]; rw [morseQuad_eq_sum_ite]
      rw [Finset.sum_eq_single k (fun i _ hik => by rw [insertCoord_apply_ne k hik]; split_ifs <;> simp) (by simp)]
      simp [Nat.lt_succ_self, insertCoord_apply_same]; ring
    linarith only [hle, hFsq]

/-- Compactness tube helper: if every `z` in compact `C` has a forward (resp. backward) `Φ`-orbit
reaching `{b < F}` (resp. `{F < a}`) inside `W₀ \ S_core`, then an open neighborhood `U ⊇ C` and
`ρ₀ > 0` exist such that every `w ∈ U` transits in `W₀ \ K_box(ρ)` for every `0 < ρ ≤ ρ₀`! -/
lemma exists_open_avoiding_spine_of_compact_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : Continuous F)
    {W₀ C : Set M} (hW₀_open : IsOpen W₀) (hC_cpt : IsCompact C)
    {Φ : ℝ → M → M} (hΦ_cont : Continuous (Function.uncurry Φ))
    {k : Fin 5} {R_ch δ_x δ_box : ℝ} (hRch : 0 < R_ch) (hδbox : 0 < δ_box) (hδle : δ_box ≤ δ_x)
    {ψ_ch : OpenPartialHomeomorph M Euc5}
    (hψ_tgt : ψ_ch.target = {y : Euc5 | ‖dropCoord k y‖ < R_ch ∧ |y k| < 1 + δ_x})
    {V_end : Set M} (hVend_open : IsOpen V_end) (fwd : Bool)
    (hC_tr : ∀ z ∈ C, ∃ T > 0,
      (∀ t ∈ (if fwd then Set.Icc (0 : ℝ) T else Set.Icc (-T) (0 : ℝ)),
        Φ t z ∈ W₀ ∧ Φ t z ∉ ψ_ch.symm '' {y : Euc5 | dropCoord k y = 0 ∧ |y k| ≤ 1 + 2 * δ_box / 3}) ∧
      Φ (if fwd then T else -T) z ∈ V_end) :
    ∃ (U : Set M) (ρ₀ : ℝ), IsOpen U ∧ C ⊆ U ∧ 0 < ρ₀ ∧ 2 * ρ₀ < R_ch ∧
      ∀ ρ > 0, ρ ≤ ρ₀ → ∀ w ∈ U, ∃ T > 0,
        (∀ t ∈ (if fwd then Set.Icc (0 : ℝ) T else Set.Icc (-T) (0 : ℝ)),
          Φ t w ∈ W₀ ∧ Φ t w ∉ ψ_ch.symm '' {y : Euc5 | cancelUSq k y ≤ ρ ^ 2 ∧ cancelVSq k y ≤ ρ ^ 2 ∧ |y k| ≤ 1 + 2 * δ_box / 3}) ∧
        Φ (if fwd then T else -T) w ∈ V_end := by
  classical
  let L_box : ℝ := 1 + 2 * δ_box / 3
  let B₀ : Set Euc5 := {y : Euc5 | dropCoord k y = 0 ∧ |y k| ≤ L_box}
  have hB₀_sub : B₀ ⊆ ψ_ch.target := fun y hy => by
    rw [hψ_tgt]; simp only [Set.mem_setOf_eq, hy.1, norm_zero]
    have hy2 : |y k| ≤ 1 + 2 * δ_box / 3 := hy.2
    exact ⟨hRch, by linarith only [hy2, hδbox, hδle]⟩
  have hB₀_cpt : IsCompact B₀ := by
    have hEq : B₀ = (fun x : ℝ => EuclideanSpace.single k x) '' Set.Icc (-L_box) L_box := by
      ext y; constructor
      · rintro ⟨hd, hk⟩
        refine ⟨y k, abs_le.mp hk, ?_⟩
        ext i; by_cases hik : i = k
        · subst hik; simp [euc5_single_apply]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
          have := congrArg (fun v : Euc4 => v j) hd
          rw [dropCoord_apply_coord] at this
          simpa [euc5_single_apply, k.succAbove_ne j] using this.symm
      · rintro ⟨x, hx, rfl⟩
        exact ⟨by ext j; rw [dropCoord_apply_coord, euc5_single_apply, if_neg (k.succAbove_ne j)]; rfl,
          by simpa [euc5_single_apply] using abs_le.mpr hx⟩
    rw [hEq]
    have hcont : Continuous (fun x : ℝ => (EuclideanSpace.single k x : Euc5)) := by
      have : (fun x : ℝ => (EuclideanSpace.single k x : Euc5)) = fun x => x • EuclideanSpace.single k (1 : ℝ) := by
        funext x; ext i; simp [euc5_single_apply]
      rw [this]; exact continuous_id.smul continuous_const
    exact isCompact_Icc.image hcont
  have hloc : ∀ z ∈ C, ∃ (U_z : Set M) (r_z T_z : ℝ),
      IsOpen U_z ∧ z ∈ U_z ∧ 0 < r_z ∧ 2 * r_z < R_ch ∧ 0 < T_z ∧
      ∀ w ∈ U_z,
        (∀ t ∈ (if fwd then Set.Icc (0 : ℝ) T_z else Set.Icc (-T_z) (0 : ℝ)),
          Φ t w ∈ W₀ ∧ Φ t w ∉ ψ_ch.symm '' {y : Euc5 | cancelUSq k y ≤ r_z ^ 2 ∧ cancelVSq k y ≤ r_z ^ 2 ∧ |y k| ≤ L_box}) ∧
        Φ (if fwd then T_z else -T_z) w ∈ V_end := by
    intro z hz
    obtain ⟨T, hT_pos, hT_stay, hT_end⟩ := hC_tr z hz
    let I_T : Set ℝ := if fwd then Set.Icc (0 : ℝ) T else Set.Icc (-T) (0 : ℝ)
    have hIT_cpt : IsCompact I_T := by dsimp [I_T]; split_ifs <;> exact isCompact_Icc
    let K_orb : Set M := (fun t => Φ t z) '' I_T
    have hKorb_cpt : IsCompact K_orb := hIT_cpt.image (hΦ_cont.comp (continuous_id.prodMk continuous_const))
    have hO_euc : IsOpen (ψ_ch.target ∩ ψ_ch.symm ⁻¹' K_orbᶜ) :=
      ψ_ch.continuousOn_symm.isOpen_inter_preimage ψ_ch.open_target hKorb_cpt.isClosed.isOpen_compl
    have hB₀_O : B₀ ⊆ ψ_ch.target ∩ ψ_ch.symm ⁻¹' K_orbᶜ := fun y hy => ⟨hB₀_sub hy, by
      rintro ⟨t, ht, hEq⟩; exact (hT_stay t ht).2 ⟨y, hy, hEq.symm⟩⟩
    obtain ⟨ε, hε_pos, hε_sub⟩ := hB₀_cpt.exists_thickening_subset_open hO_euc hB₀_O
    let r_z : ℝ := min (R_ch / 4) (ε / 4)
    have hrz_pos : 0 < r_z := lt_min (by positivity) (by positivity)
    have hrz_lt : 2 * r_z < R_ch := by have : r_z ≤ R_ch / 4 := min_le_left _ _; linarith only [this, hRch]
    let B_rz : Set Euc5 := {y : Euc5 | cancelUSq k y ≤ r_z ^ 2 ∧ cancelVSq k y ≤ r_z ^ 2 ∧ |y k| ≤ L_box}
    have hBrz_sub : B_rz ⊆ Metric.thickening ε B₀ := fun y hy => by
      rw [Metric.mem_thickening_iff]
      refine ⟨EuclideanSpace.single k (y k), ⟨by ext j; rw [dropCoord_apply_coord, euc5_single_apply, if_neg (k.succAbove_ne j)]; rfl,
        by simpa [euc5_single_apply] using hy.2.2⟩, ?_⟩
      rw [dist_eq_norm]
      have hdiff : y - EuclideanSpace.single k (y k) = insertCoord k (dropCoord k y, 0) := by
        ext i; by_cases hik : i = k
        · subst hik; simp [euc5_single_apply, insertCoord_apply_same]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
          simp [euc5_single_apply, k.succAbove_ne j, insertCoord_apply_succAbove, dropCoord_apply_coord]
      rw [hdiff]
      have hnsq : ‖insertCoord k (dropCoord k y, 0)‖ ^ 2 = cancelUSq k y + cancelVSq k y := by
        rw [norm_sq_insertCoord, zero_pow (by norm_num), add_zero]
        have h1 := norm_sq_add_projU4_projV4 k (dropCoord k y)
        have hu : cancelUSq k y = ‖projU4 k (dropCoord k y)‖ ^ 2 := by simpa [insertCoord_dropCoord] using cancelUSq_insertCoord k (dropCoord k y) (y k)
        have hv : cancelVSq k y = ‖projV4 k (dropCoord k y)‖ ^ 2 := by simpa [insertCoord_dropCoord] using cancelVSq_insertCoord k (dropCoord k y) (y k)
        linarith only [h1, hu, hv]
      have hrz_ε : r_z ≤ ε / 4 := min_le_right _ _
      have hlt2 : ‖insertCoord k (dropCoord k y, 0)‖ ^ 2 < ε ^ 2 := by nlinarith only [hnsq, hy.1, hy.2.1, hrz_pos, hrz_ε, hε_pos]
      nlinarith only [hlt2, norm_nonneg (insertCoord k (dropCoord k y, 0)), hε_pos]
    have hBrz_cpt : IsCompact B_rz := by
      have hcl : IsClosed B_rz :=
        (isClosed_le (contDiff_cancelUSq k).continuous continuous_const).inter
          ((isClosed_le (contDiff_cancelVSq k).continuous continuous_const).inter
            (isClosed_le (continuous_abs.comp (EuclideanSpace.proj k : Euc5 →L[ℝ] ℝ).continuous) continuous_const))
      have hbdd : B_rz ⊆ Metric.closedBall (0 : Euc5) (2 * r_z + L_box) := fun y hy => by
        rw [Metric.mem_closedBall, dist_zero_right, ← insertCoord_dropCoord k y]
        have hnsq : ‖dropCoord k y‖ ^ 2 ≤ 2 * r_z ^ 2 := by
          have h1 := norm_sq_add_projU4_projV4 k (dropCoord k y)
          have hu : cancelUSq k y = ‖projU4 k (dropCoord k y)‖ ^ 2 := by simpa [insertCoord_dropCoord] using cancelUSq_insertCoord k (dropCoord k y) (y k)
          have hv : cancelVSq k y = ‖projV4 k (dropCoord k y)‖ ^ 2 := by simpa [insertCoord_dropCoord] using cancelVSq_insertCoord k (dropCoord k y) (y k)
          nlinarith only [h1, hu, hv, hy.1, hy.2.1]
        have hdn : ‖dropCoord k y‖ ≤ 2 * r_z := by nlinarith only [hnsq, norm_nonneg (dropCoord k y), hrz_pos]
        exact (norm_insertCoord_le k _ _).trans (by linarith only [hdn, hy.2.2])
      exact (isCompact_closedBall _ _).of_isClosed_subset hcl hbdd
    let K_rz : Set M := ψ_ch.symm '' B_rz
    have hKrz_cpt : IsCompact K_rz := hBrz_cpt.image_of_continuousOn (ψ_ch.continuousOn_symm.mono fun y hy => (hε_sub (hBrz_sub hy)).1)
    have hO_prod : IsOpen ((Function.uncurry Φ) ⁻¹' (W₀ \ K_rz)) := (hW₀_open.sdiff hKrz_cpt.isClosed).preimage hΦ_cont
    have hIT_in : I_T ×ˢ ({z} : Set M) ⊆ (Function.uncurry Φ) ⁻¹' (W₀ \ K_rz) := by
      rintro ⟨t, w⟩ ⟨ht, hw⟩; rw [Set.mem_singleton_iff] at hw; subst hw
      refine ⟨(hT_stay t ht).1, ?_⟩
      rintro ⟨y, hy, hEq⟩
      exact (hε_sub (hBrz_sub hy)).2 ⟨t, ht, hEq.symm⟩
    obtain ⟨U_t, U₁, _, hU₁_open, hI_Ut, hz₁, hU₁_sub⟩ := generalized_tube_lemma hIT_cpt isCompact_singleton hO_prod hIT_in
    have hOe : IsOpen {w : M | Φ (if fwd then T else -T) w ∈ V_end} :=
      hVend_open.preimage (hΦ_cont.comp (continuous_const.prodMk continuous_id))
    refine ⟨U₁ ∩ {w | Φ (if fwd then T else -T) w ∈ V_end}, r_z, T, hU₁_open.inter hOe, ⟨hz₁ rfl, hT_end⟩,
      hrz_pos, hrz_lt, hT_pos, fun w ⟨hw1, hwe⟩ => ⟨fun t ht => by
        have h := hU₁_sub (Set.mk_mem_prod (hI_Ut ht) hw1); exact ⟨h.1, h.2⟩, hwe⟩⟩
  choose U_z r_z T_z hUz_open hz_U hrz_pos hrz_lt hTz_pos hUz_prop using fun z : C => hloc z.1 z.2
  obtain ⟨S, hS_cov⟩ := hC_cpt.elim_finite_subcover (fun z : C => U_z z) hUz_open
    fun w hw => Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hz_U ⟨w, hw⟩⟩
  by_cases hSne : S.Nonempty
  · obtain ⟨z_min, hzmin_S, hzmin_le⟩ := S.exists_min_image r_z hSne
    refine ⟨⋃ z ∈ S, U_z z, r_z z_min, isOpen_biUnion fun z _ => hUz_open z, hS_cov, hrz_pos z_min, hrz_lt z_min,
      fun ρ _ hρle w hw => ?_⟩
    obtain ⟨z, hzS, hwU⟩ := Set.mem_iUnion₂.mp hw
    have hρ_rz : ρ ≤ r_z z := hρle.trans (hzmin_le z hzS)
    refine ⟨T_z z, hTz_pos z, fun t ht => ⟨((hUz_prop z w hwU).1 t ht).1, ?_⟩, (hUz_prop z w hwU).2⟩
    rintro ⟨y, hy, hEq⟩
    exact ((hUz_prop z w hwU).1 t ht).2 ⟨y, ⟨hy.1.trans (pow_le_pow_left₀ (by linarith) hρ_rz 2),
      hy.2.1.trans (pow_le_pow_left₀ (by linarith) hρ_rz 2), hy.2.2⟩, hEq⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    have hC_emp : C = ∅ := Set.subset_empty_iff.mp (by simpa [hSne] using hS_cov)
    exact ⟨∅, R_ch / 4, isOpen_empty, by simp [hC_emp], by positivity, by linarith only [hRch], fun _ _ _ _ h => h.elim⟩

/-- Shrink connecting-orbit cross-section parameters `(s_p, s_q) ↦ (s_p', s_q')` while preserving
`γ₀ ⊆ W₀`, `0 < X.lieDeriv F` along `γ₀`, and Poincaré transversality `htrans`. -/
lemma shrink_connect_sections_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} {X X_cut₀ : SmoothVectorField 5 M} {W₀ : Set M}
    (hXcut₀_eq : ∀ x ∈ W₀, X_cut₀.toFun x = X.toFun x)
    {Φ₀ : ℝ → M → M}
    (hΦ₀0 : ∀ x, Φ₀ 0 x = x) (hΦ₀_add : ∀ s t x, Φ₀ s (Φ₀ t x) = Φ₀ (s + t) x)
    (hΦ₀_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ₀))
    (hΦ₀_curve : ∀ x, X_cut₀.IsIntegralCurve (fun t => Φ₀ t x) Set.univ)
    {k : Fin 5} {p q : M} {r_p r_q s_p s_q s_p' s_q' T₀ : ℝ}
    (hrp : 0 < r_p) (hrq : 0 < r_q)
    (hsp : 0 < s_p) (hsp_lt : s_p < r_p / 4) (hsp' : 0 < s_p') (hsp'_le : s_p' ≤ s_p)
    (hsq : 0 < s_q) (hsq_lt : s_q < r_q / 5) (hsq' : 0 < s_q') (hsq'_le : s_q' ≤ s_q)
    (hT₀ : 0 < T₀)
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
    (hφp_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, chartVec φ_p X.toFun y = morseGrad2 k.1 y)
    (hφq_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, chartVec φ_q X.toFun y = morseGrad2 (k.1 + 1) y)
    (hγ₀_W₀ : ∀ t ∈ Set.Icc (0 : ℝ) T₀, Φ₀ t (φ_p.symm (insertCoord k (0, s_p))) ∈ W₀)
    (hγ₀_end : Φ₀ T₀ (φ_p.symm (insertCoord k (0, s_p))) = φ_q.symm (insertCoord k (0, s_q)))
    (hγ₀_pos : ∀ t ∈ Set.Icc (0 : ℝ) T₀, 0 < X.lieDeriv F (Φ₀ t (φ_p.symm (insertCoord k (0, s_p)))))
    (htrans : ∀ (P : Euc4 → Euc4) (τ : Euc4 → ℝ) (L_P : Euc4 ≃L[ℝ] Euc4) (r_P : ℝ),
      0 < r_P → P 0 = 0 → τ 0 = T₀ → HasFDerivAt P L_P.toContinuousLinearMap 0 →
      (∀ w ∈ Metric.ball (0 : Euc4) r_P,
        Φ₀ (τ w) (φ_p.symm (insertCoord k (w, s_p))) = φ_q.symm (insertCoord k (P w, s_q))) →
      ∀ w : Euc4, projU4 k w = 0 → projV4 k (L_P w) = 0 → w = 0) :
    ∃ T₀' > 0,
      (∀ t ∈ Set.Icc (0 : ℝ) T₀', Φ₀ t (φ_p.symm (insertCoord k (0, s_p'))) ∈ W₀) ∧
      Φ₀ T₀' (φ_p.symm (insertCoord k (0, s_p'))) = φ_q.symm (insertCoord k (0, s_q')) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T₀', 0 < X.lieDeriv F (Φ₀ t (φ_p.symm (insertCoord k (0, s_p'))))) ∧
      (∀ (P : Euc4 → Euc4) (τ : Euc4 → ℝ) (L_P : Euc4 ≃L[ℝ] Euc4) (r_P : ℝ),
        0 < r_P → P 0 = 0 → τ 0 = T₀' → HasFDerivAt P L_P.toContinuousLinearMap 0 →
        (∀ w ∈ Metric.ball (0 : Euc4) r_P,
          Φ₀ (τ w) (φ_p.symm (insertCoord k (w, s_p'))) = φ_q.symm (insertCoord k (P w, s_q'))) →
        ∀ w : Euc4, projU4 k w = 0 → projV4 k (L_P w) = 0 → w = 0) := by
  let t_p : ℝ := (1 / 2 : ℝ) * Real.log (s_p / s_p')
  let t_q : ℝ := (1 / 2 : ℝ) * Real.log (s_q / s_q')
  have htp_nn : 0 ≤ t_p := mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hsp').mpr hsp'_le))
  have htq_nn : 0 ≤ t_q := mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hsq').mpr hsq'_le))
  have hexp_tp : Real.exp (2 * t_p) = s_p / s_p' := by
    rw [show 2 * t_p = Real.log (s_p / s_p') by dsimp [t_p]; ring, Real.exp_log (div_pos hsp hsp')]
  have hexp_tq : Real.exp (2 * t_q) = s_q / s_q' := by
    rw [show 2 * t_q = Real.log (s_q / s_q') by dsimp [t_q]; ring, Real.exp_log (div_pos hsq hsq')]
  have hfp_seg : ∀ (w : Euc4) (hw : ‖w‖ ≤ r_p / 4 * Real.exp (-2 * t_p)),
      ∀ t ∈ Set.Icc (0 : ℝ) t_p,
        Φ₀ t (φ_p.symm (insertCoord k (w, s_p'))) = φ_p.symm (insertCoord k (expScale4 k t w, Real.exp (2 * t) * s_p')) ∧
        Φ₀ t (φ_p.symm (insertCoord k (w, s_p'))) ∈ W₀ := by
    intro w hw
    have hvec : ∀ t, (WithLp.toLp 2 fun i : Fin 5 =>
        if i.1 < k.1 then Real.exp (-2 * t) * insertCoord k (w, s_p') i else Real.exp (2 * t) * insertCoord k (w, s_p') i : Euc5) =
        insertCoord k (expScale4 k t w, Real.exp (2 * t) * s_p') := fun t => by
      ext i; by_cases hik : i = k
      · subst hik; simp [insertCoord_apply_same, lt_irrefl]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
        simp only [WithLp.ofLp_toLp]; rw [insertCoord_apply_succAbove, insertCoord_apply_succAbove]
        by_cases hlt : j.1 < k.1
        · have hj1 : (k.succAbove j).1 < k.1 := by rw [Fin.succAbove_of_castSucc_lt k j (by exact hlt)]; exact hlt
          simp [hj1, expScale4, projU4, projV4, hlt, not_le.mpr hlt]
        · have hj1 : ¬ (k.succAbove j).1 < k.1 := by rw [Fin.succAbove_of_le_castSucc k j (by exact not_lt.mp hlt)]; change ¬ (j.1 + 1 < k.1); omega
          simp [hj1, expScale4, projU4, projV4, hlt, not_lt.mp hlt]
    have hstay : ∀ t ∈ Set.Icc (0 : ℝ) t_p, (WithLp.toLp 2 fun i : Fin 5 =>
        if i.1 < k.1 then Real.exp (-2 * t) * insertCoord k (w, s_p') i else Real.exp (2 * t) * insertCoord k (w, s_p') i : Euc5) ∈ Metric.closedBall (0 : Euc5) r_p := fun t ht => by
      rw [hvec t, Metric.mem_closedBall, dist_zero_right]
      have hwn : ‖expScale4 k t w‖ ≤ r_p / 2 := by
        have h1 : ‖expScale4 k t w‖ ≤ Real.exp (2 * t) * ‖w‖ := by
          have hsq' := norm_sq_add_projU4_projV4 k (expScale4 k t w)
          have hu : ‖projU4 k (expScale4 k t w)‖ = Real.exp (-2 * t) * ‖projU4 k w‖ := by
            dsimp [expScale4]; rw [map_add, map_smul, map_smul, projU4_projU4, projU4_projV4, smul_zero, add_zero, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          have hv : ‖projV4 k (expScale4 k t w)‖ = Real.exp (2 * t) * ‖projV4 k w‖ := by
            dsimp [expScale4]; rw [map_add, map_smul, map_smul, projV4_projU4, projV4_projV4, smul_zero, zero_add, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          have hle_e : Real.exp (-2 * t) ≤ Real.exp (2 * t) := Real.exp_le_exp.mpr (by linarith only [ht.1])
          have hsum := norm_sq_add_projU4_projV4 k w
          have hsq_le : ‖expScale4 k t w‖ ^ 2 ≤ (Real.exp (2 * t) * ‖w‖) ^ 2 := by
            have hu2 : (Real.exp (-2 * t) * ‖projU4 k w‖) ^ 2 ≤ (Real.exp (2 * t) * ‖projU4 k w‖) ^ 2 := by
              rw [mul_pow, mul_pow]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le hle_e 2) (sq_nonneg _)
            rw [hsq', hu, hv]
            calc (Real.exp (-2 * t) * ‖projU4 k w‖) ^ 2 + (Real.exp (2 * t) * ‖projV4 k w‖) ^ 2
                ≤ (Real.exp (2 * t) * ‖projU4 k w‖) ^ 2 + (Real.exp (2 * t) * ‖projV4 k w‖) ^ 2 := by linarith only [hu2]
              _ = Real.exp (2 * t) ^ 2 * (‖projU4 k w‖ ^ 2 + ‖projV4 k w‖ ^ 2) := by ring
              _ = (Real.exp (2 * t) * ‖w‖) ^ 2 := by rw [← hsum, mul_pow]
          nlinarith only [hsq_le, norm_nonneg (expScale4 k t w), mul_nonneg (Real.exp_pos (2 * t)).le (norm_nonneg w)]
        have he_le : Real.exp (2 * t) ≤ Real.exp (2 * t_p) := Real.exp_le_exp.mpr (by linarith only [ht.2])
        have hprod : Real.exp (2 * t_p) * Real.exp (-2 * t_p) = 1 := by rw [← Real.exp_add]; simp
        calc ‖expScale4 k t w‖ ≤ Real.exp (2 * t) * ‖w‖ := h1
          _ ≤ Real.exp (2 * t_p) * (r_p / 4 * Real.exp (-2 * t_p)) := mul_le_mul he_le hw (norm_nonneg _) (Real.exp_pos _).le
          _ = r_p / 4 := by calc Real.exp (2 * t_p) * (r_p / 4 * Real.exp (-2 * t_p)) = r_p / 4 * (Real.exp (2 * t_p) * Real.exp (-2 * t_p)) := by ring
              _ = r_p / 4 := by rw [hprod, mul_one]
          _ ≤ r_p / 2 := by linarith only [hrp]
      have hzk : |Real.exp (2 * t) * s_p'| ≤ s_p := by
        rw [abs_of_pos (mul_pos (Real.exp_pos _) hsp')]
        have he : Real.exp (2 * t) ≤ s_p / s_p' := (Real.exp_le_exp.mpr (by linarith only [ht.2])).trans hexp_tp.le
        calc Real.exp (2 * t) * s_p' ≤ (s_p / s_p') * s_p' := mul_le_mul_of_nonneg_right he hsp'.le
          _ = s_p := div_mul_cancel₀ _ hsp'.ne'
      exact (norm_insertCoord_le k _ _).trans (by linarith only [hwn, hzk, hsp_lt, hrp])
    have hf := flow_morseGrad2_chart_5d hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm.continuous hΦ₀_curve
      hrp hφp_ma hcb_p hφp_W₀ hφp_X le_rfl htp_nn hstay
    intro t ht; have h := hf t ht; rwa [hvec t] at h
  have hfq_seg : ∀ (w : Euc4) (hw : ‖w‖ ≤ r_q / 4 * Real.exp (-2 * t_q)),
      ∀ t ∈ Set.Icc (0 : ℝ) t_q,
        Φ₀ t (φ_q.symm (insertCoord k (w, s_q))) = φ_q.symm (insertCoord k (expScale4 k t w, Real.exp (-2 * t) * s_q)) ∧
        Φ₀ t (φ_q.symm (insertCoord k (w, s_q))) ∈ W₀ := by
    intro w hw
    have hvec : ∀ t, (WithLp.toLp 2 fun i : Fin 5 =>
        if i.1 < k.1 + 1 then Real.exp (-2 * t) * insertCoord k (w, s_q) i else Real.exp (2 * t) * insertCoord k (w, s_q) i : Euc5) =
        insertCoord k (expScale4 k t w, Real.exp (-2 * t) * s_q) := fun t => by
      ext i; by_cases hik : i = k
      · subst hik; simp [insertCoord_apply_same, Nat.lt_succ_self]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
        simp only [WithLp.ofLp_toLp]; rw [insertCoord_apply_succAbove, insertCoord_apply_succAbove]
        by_cases hlt : j.1 < k.1
        · have hj1 : (k.succAbove j).1 < k.1 + 1 := by rw [Fin.succAbove_of_castSucc_lt k j (by exact hlt)]; change j.1 < k.1 + 1; omega
          simp [hj1, expScale4, projU4, projV4, hlt, not_le.mpr hlt]
        · have hj1 : ¬ (k.succAbove j).1 < k.1 + 1 := by rw [Fin.succAbove_of_le_castSucc k j (by exact not_lt.mp hlt)]; change ¬ (j.1 + 1 < k.1 + 1); omega
          simp [hj1, expScale4, projU4, projV4, hlt, not_lt.mp hlt]
    have hstay : ∀ t ∈ Set.Icc (0 : ℝ) t_q, (WithLp.toLp 2 fun i : Fin 5 =>
        if i.1 < k.1 + 1 then Real.exp (-2 * t) * insertCoord k (w, s_q) i else Real.exp (2 * t) * insertCoord k (w, s_q) i : Euc5) ∈ Metric.closedBall (0 : Euc5) r_q := fun t ht => by
      rw [hvec t, Metric.mem_closedBall, dist_zero_right]
      have hwn : ‖expScale4 k t w‖ ≤ r_q / 2 := by
        have h1 : ‖expScale4 k t w‖ ≤ Real.exp (2 * t) * ‖w‖ := by
          have hsq' := norm_sq_add_projU4_projV4 k (expScale4 k t w)
          have hu : ‖projU4 k (expScale4 k t w)‖ = Real.exp (-2 * t) * ‖projU4 k w‖ := by
            dsimp [expScale4]; rw [map_add, map_smul, map_smul, projU4_projU4, projU4_projV4, smul_zero, add_zero, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          have hv : ‖projV4 k (expScale4 k t w)‖ = Real.exp (2 * t) * ‖projV4 k w‖ := by
            dsimp [expScale4]; rw [map_add, map_smul, map_smul, projV4_projU4, projV4_projV4, smul_zero, zero_add, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          have hle_e : Real.exp (-2 * t) ≤ Real.exp (2 * t) := Real.exp_le_exp.mpr (by linarith only [ht.1])
          have hsum := norm_sq_add_projU4_projV4 k w
          have hsq_le : ‖expScale4 k t w‖ ^ 2 ≤ (Real.exp (2 * t) * ‖w‖) ^ 2 := by
            have hu2 : (Real.exp (-2 * t) * ‖projU4 k w‖) ^ 2 ≤ (Real.exp (2 * t) * ‖projU4 k w‖) ^ 2 := by
              rw [mul_pow, mul_pow]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le hle_e 2) (sq_nonneg _)
            rw [hsq', hu, hv]
            calc (Real.exp (-2 * t) * ‖projU4 k w‖) ^ 2 + (Real.exp (2 * t) * ‖projV4 k w‖) ^ 2
                ≤ (Real.exp (2 * t) * ‖projU4 k w‖) ^ 2 + (Real.exp (2 * t) * ‖projV4 k w‖) ^ 2 := by linarith only [hu2]
              _ = Real.exp (2 * t) ^ 2 * (‖projU4 k w‖ ^ 2 + ‖projV4 k w‖ ^ 2) := by ring
              _ = (Real.exp (2 * t) * ‖w‖) ^ 2 := by rw [← hsum, mul_pow]
          nlinarith only [hsq_le, norm_nonneg (expScale4 k t w), mul_nonneg (Real.exp_pos (2 * t)).le (norm_nonneg w)]
        have he_le : Real.exp (2 * t) ≤ Real.exp (2 * t_q) := Real.exp_le_exp.mpr (by linarith only [ht.2])
        have hprod : Real.exp (2 * t_q) * Real.exp (-2 * t_q) = 1 := by rw [← Real.exp_add]; simp
        calc ‖expScale4 k t w‖ ≤ Real.exp (2 * t) * ‖w‖ := h1
          _ ≤ Real.exp (2 * t_q) * (r_q / 4 * Real.exp (-2 * t_q)) := mul_le_mul he_le hw (norm_nonneg _) (Real.exp_pos _).le
          _ = r_q / 4 := by calc Real.exp (2 * t_q) * (r_q / 4 * Real.exp (-2 * t_q)) = r_q / 4 * (Real.exp (2 * t_q) * Real.exp (-2 * t_q)) := by ring
              _ = r_q / 4 := by rw [hprod, mul_one]
          _ ≤ r_q / 2 := by linarith only [hrq]
      have hzk : |Real.exp (-2 * t) * s_q| ≤ s_q := by
        rw [abs_of_pos (mul_pos (Real.exp_pos _) hsq)]
        exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith only [ht.1])) hsq.le).trans (by rw [one_mul])
      exact (norm_insertCoord_le k _ _).trans (by linarith only [hwn, hzk, hsq_lt, hrq])
    have hf := flow_morseGrad2_chart_5d hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm.continuous hΦ₀_curve
      hrq hφq_ma hcb_q hφq_W₀ hφq_X le_rfl htq_nn hstay
    intro t ht; have h := hf t ht; rwa [hvec t] at h
  have hstep_p0 : Φ₀ t_p (φ_p.symm (insertCoord k (0, s_p'))) = φ_p.symm (insertCoord k (0, s_p)) := by
    have h := (hfp_seg 0 (by rw [norm_zero]; positivity) t_p ⟨htp_nn, le_rfl⟩).1
    rw [show expScale4 k t_p 0 = 0 by simp [expScale4], hexp_tp, div_mul_cancel₀ _ hsp'.ne'] at h; exact h
  have hstep_q0 : Φ₀ t_q (φ_q.symm (insertCoord k (0, s_q))) = φ_q.symm (insertCoord k (0, s_q')) := by
    have h := (hfq_seg 0 (by rw [norm_zero]; positivity) t_q ⟨htq_nn, le_rfl⟩).1
    have hinv : Real.exp (-2 * t_q) = s_q' / s_q := by rw [show -2 * t_q = -(2 * t_q) by ring, Real.exp_neg, hexp_tq, inv_div]
    rw [show expScale4 k t_q 0 = 0 by simp [expScale4], hinv, div_mul_cancel₀ _ hsq.ne'] at h; exact h
  refine ⟨t_p + T₀ + t_q, by linarith only [htp_nn, hT₀, htq_nn], ?_, ?_, ?_, ?_⟩
  · intro t ht
    by_cases c1 : t ≤ t_p
    · exact (hfp_seg 0 (by rw [norm_zero]; positivity) t ⟨ht.1, c1⟩).2
    · by_cases c2 : t ≤ t_p + T₀
      · rw [show t = (t - t_p) + t_p by ring, ← hΦ₀_add, hstep_p0]; exact hγ₀_W₀ (t - t_p) ⟨by linarith only [c1], by linarith only [c2]⟩
      · rw [show t = (t - (t_p + T₀)) + (T₀ + t_p) by ring, ← hΦ₀_add, ← hΦ₀_add, hstep_p0, hγ₀_end]
        exact (hfq_seg 0 (by rw [norm_zero]; positivity) (t - (t_p + T₀)) ⟨by linarith only [c2], by linarith only [ht.2]⟩).2
  · rw [show t_p + T₀ + t_q = t_q + (T₀ + t_p) by ring, ← hΦ₀_add, ← hΦ₀_add, hstep_p0, hγ₀_end]; exact hstep_q0
  · intro t ht
    by_cases c1 : t ≤ t_p
    · have h1 := hfp_seg 0 (by rw [norm_zero]; positivity) t ⟨ht.1, c1⟩
      have hcb1 : insertCoord k (expScale4 k t 0, Real.exp (2 * t) * s_p') ∈ Metric.closedBall (0 : Euc5) r_p := by
        rw [show expScale4 k t 0 = 0 by simp [expScale4], Metric.mem_closedBall, dist_zero_right]
        refine (norm_insertCoord_le k 0 _).trans ?_
        rw [norm_zero, zero_add, abs_of_pos (mul_pos (Real.exp_pos _) hsp')]
        have he : Real.exp (2 * t) ≤ s_p / s_p' := (Real.exp_le_exp.mpr (by linarith only [c1])).trans hexp_tp.le
        have hm : Real.exp (2 * t) * s_p' ≤ s_p := by calc Real.exp (2 * t) * s_p' ≤ (s_p / s_p') * s_p' := mul_le_mul_of_nonneg_right he hsp'.le
          _ = s_p := div_mul_cancel₀ _ hsp'.ne'
        linarith only [hm, hsp_lt, hrp]
      have hne_p : Φ₀ t (φ_p.symm (insertCoord k (0, s_p'))) ≠ p := by
        rw [h1.1, ← hp_zero]; intro hEq
        have hy := φ_p.symm.injOn (hcb_p hcb1) (hcb_p (Metric.mem_closedBall_self hrp.le)) hEq
        have hk := congrArg (fun v : Euc5 => v k) hy
        rw [insertCoord_apply_same] at hk; exact (mul_pos (Real.exp_pos _) hsp').ne' hk
      have hne_q : Φ₀ t (φ_p.symm (insertCoord k (0, s_p'))) ≠ q := by
        rw [h1.1]; intro hEq
        exact Set.disjoint_left.mp hφpq_disj ⟨_, hcb1, rfl⟩ ⟨0, Metric.mem_closedBall_self hrq.le, hq_zero.trans hEq.symm⟩
      exact hX_pos _ h1.2 hne_p hne_q
    · by_cases c2 : t ≤ t_p + T₀
      · rw [show t = (t - t_p) + t_p by ring, ← hΦ₀_add, hstep_p0]; exact hγ₀_pos (t - t_p) ⟨by linarith only [c1], by linarith only [c2]⟩
      · have h1 := hfq_seg 0 (by rw [norm_zero]; positivity) (t - (t_p + T₀)) ⟨by linarith only [c2], by linarith only [ht.2]⟩
        rw [show t = (t - (t_p + T₀)) + (T₀ + t_p) by ring, ← hΦ₀_add, ← hΦ₀_add, hstep_p0, hγ₀_end]
        have hcb1 : insertCoord k (expScale4 k (t - (t_p + T₀)) 0, Real.exp (-2 * (t - (t_p + T₀))) * s_q) ∈ Metric.closedBall (0 : Euc5) r_q := by
          rw [show expScale4 k _ 0 = 0 by simp [expScale4], Metric.mem_closedBall, dist_zero_right]
          refine (norm_insertCoord_le k 0 _).trans ?_
          rw [norm_zero, zero_add, abs_of_pos (mul_pos (Real.exp_pos _) hsq)]
          have he : Real.exp (-2 * (t - (t_p + T₀))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [c2])
          nlinarith only [he, hsq, hsq_lt, hrq]
        have hne_q : Φ₀ (t - (t_p + T₀)) (φ_q.symm (insertCoord k (0, s_q))) ≠ q := by
          rw [h1.1, ← hq_zero]; intro hEq
          have hy := φ_q.symm.injOn (hcb_q hcb1) (hcb_q (Metric.mem_closedBall_self hrq.le)) hEq
          have hk := congrArg (fun v : Euc5 => v k) hy
          rw [insertCoord_apply_same] at hk; exact (mul_pos (Real.exp_pos _) hsq).ne' hk
        have hne_p : Φ₀ (t - (t_p + T₀)) (φ_q.symm (insertCoord k (0, s_q))) ≠ p := by
          rw [h1.1]; intro hEq
          exact Set.disjoint_left.mp hφpq_disj ⟨0, Metric.mem_closedBall_self hrp.le, hp_zero.trans hEq.symm⟩ ⟨_, hcb1, rfl⟩
        exact hX_pos _ h1.2 hne_p hne_q
  · intro P' τ' L_P' r_P' hrP'_pos hP'0 hτ'0 hP'_fd hP'_hit w hwU hwV
    -- Conjugate `(P', τ', L_P')` back to `(s_p, s_q, T₀)` via diagonal `expScale4CLE`!
    let Ep : Euc4 ≃L[ℝ] Euc4 := cancelExpScale4CLE k (-t_p)
    let Eq : Euc4 ≃L[ℝ] Euc4 := cancelExpScale4CLE k (-t_q)
    let P : Euc4 → Euc4 := fun u => Eq (P' (Ep u))
    let τ : Euc4 → ℝ := fun u => τ' (Ep u) - t_p - t_q
    let L_P : Euc4 ≃L[ℝ] Euc4 := (Ep.trans L_P').trans Eq
    have hP0 : P 0 = 0 := by dsimp [P]; rw [map_zero, hP'0, map_zero]
    have hτ0 : τ 0 = T₀ := by dsimp [τ]; rw [map_zero, hτ'0]; ring
    have hP_fd : HasFDerivAt P L_P.toContinuousLinearMap 0 := by
      have h1 : HasFDerivAt (fun u => P' (Ep u)) (L_P'.toContinuousLinearMap.comp Ep.toContinuousLinearMap) 0 := by
        have := hP'_fd; rw [← map_zero Ep] at this; exact this.comp 0 Ep.hasFDerivAt
      have hLP_eq : Eq.toContinuousLinearMap.comp (L_P'.toContinuousLinearMap.comp Ep.toContinuousLinearMap) =
          L_P.toContinuousLinearMap := by ext v; rfl
      rw [← hLP_eq]
      exact Eq.hasFDerivAt.comp 0 h1
    have hP_cont : ContinuousAt (fun u => P' (Ep u)) 0 := by
      have hP'_c : ContinuousAt P' (Ep 0) := by rw [map_zero]; exact hP'_fd.continuousAt
      exact hP'_c.comp Ep.continuous.continuousAt
    have hball_ev : ∀ᶠ u in 𝓝 (0 : Euc4), Ep u ∈ Metric.ball (0 : Euc4) r_P' ∧
        ‖Ep u‖ ≤ r_p / 4 * Real.exp (-2 * t_p) ∧ ‖Eq (P' (Ep u))‖ ≤ r_q / 4 * Real.exp (-2 * t_q) := by
      have h1 : ∀ᶠ u in 𝓝 (0 : Euc4), Ep u ∈ Metric.ball (0 : Euc4) r_P' :=
        Ep.continuous.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrP'_pos))
      have h2 : ∀ᶠ u in 𝓝 (0 : Euc4), ‖Ep u‖ < r_p / 4 * Real.exp (-2 * t_p) :=
        (continuous_norm.continuousAt.comp Ep.continuous.continuousAt).preimage_mem_nhds
          (isOpen_Iio.mem_nhds (by change ‖Ep 0‖ < _; rw [map_zero, norm_zero]; positivity))
      have h3 : ∀ᶠ u in 𝓝 (0 : Euc4), ‖Eq (P' (Ep u))‖ < r_q / 4 * Real.exp (-2 * t_q) :=
        (continuous_norm.continuousAt.comp (Eq.continuous.continuousAt.comp hP_cont)).preimage_mem_nhds
          (isOpen_Iio.mem_nhds (by change ‖Eq (P' (Ep 0))‖ < _; rw [map_zero, hP'0, map_zero, norm_zero]; positivity))
      filter_upwards [h1, h2, h3] with u a1 a2 a3 using ⟨a1, a2.le, a3.le⟩
    obtain ⟨r_P, hrP_pos, hrP_sub⟩ := Metric.eventually_nhds_iff.mp hball_ev
    have hP_hit : ∀ u ∈ Metric.ball (0 : Euc4) r_P,
        Φ₀ (τ u) (φ_p.symm (insertCoord k (u, s_p))) = φ_q.symm (insertCoord k (P u, s_q)) := by
      intro u hu
      obtain ⟨hEp_b, hEp_n, hEq_n⟩ := hrP_sub (by simpa [Metric.mem_ball] using hu)
      have h1 := (hfp_seg (Ep u) hEp_n t_p ⟨htp_nn, le_rfl⟩).1
      rw [show expScale4 k t_p (Ep u) = u by dsimp [Ep]; rw [cancelExpScale4CLE_apply, expScale4_add, add_neg_cancel, expScale4_zero], hexp_tp, div_mul_cancel₀ _ hsp'.ne'] at h1
      have h2 := hP'_hit (Ep u) hEp_b
      have h3 := (hfq_seg (Eq (P' (Ep u))) hEq_n t_q ⟨htq_nn, le_rfl⟩).1
      have hinv : Real.exp (-2 * t_q) = s_q' / s_q := by rw [show -2 * t_q = -(2 * t_q) by ring, Real.exp_neg, hexp_tq, inv_div]
      rw [show expScale4 k t_q (Eq (P' (Ep u))) = P' (Ep u) by dsimp [Eq]; rw [cancelExpScale4CLE_apply, expScale4_add, add_neg_cancel, expScale4_zero], hinv, div_mul_cancel₀ _ hsq.ne'] at h3
      have h4 : Φ₀ (τ u + t_q) (φ_p.symm (insertCoord k (u, s_p))) = φ_q.symm (insertCoord k (P' (Ep u), s_q')) := by
        rw [← h1, hΦ₀_add, show τ u + t_q + t_p = τ' (Ep u) by dsimp [τ]; ring]; exact h2
      rw [← h3] at h4
      have h5 := congrArg (Φ₀ (-t_q)) h4
      rw [hΦ₀_add, hΦ₀_add, show -t_q + (τ u + t_q) = τ u by ring, neg_add_cancel, hΦ₀0] at h5
      exact h5
    have huU : projU4 k (Ep.symm w) = 0 := by
      dsimp [Ep]; rw [cancelExpScale4CLE_symm_apply, neg_neg]
      dsimp [expScale4]; rw [map_add, map_smul, map_smul, projU4_projU4, projU4_projV4, hwU, smul_zero, smul_zero, add_zero]
    have huV : projV4 k (L_P (Ep.symm w)) = 0 := by
      have hL : L_P (Ep.symm w) = Eq (L_P' w) := by dsimp [L_P]; simp
      rw [hL]; dsimp [Eq]; rw [cancelExpScale4CLE_apply]
      dsimp [expScale4]; rw [map_add, map_smul, map_smul, projV4_projU4, projV4_projV4, hwV, smul_zero, smul_zero, add_zero]
    have h0 := htrans P τ L_P r_P hrP_pos hP0 hτ0 hP_fd hP_hit (Ep.symm w) huU huV
    exact (Ep.symm.map_eq_zero_iff).mp h0


end Part4LocalMilnorCancelB

end Poincare4DModern.Outer
