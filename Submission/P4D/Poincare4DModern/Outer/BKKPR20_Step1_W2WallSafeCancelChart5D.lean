import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_CancelLocalPart4A

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Keeping the straightened cancellation chart in a prescribed open set

A smaller transverse radius suffices, even though the isolating neighborhood for
height replacement must be larger.
-/

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace Classical

private abbrev Euc4 := Poincare4DModern.DiffTop.Euc 4
private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

set_option maxHeartbeats 1200000 in
/-- Restrict the full Möbius chart to the open neighborhood V of the old connector
and its end Morse balls.  The straightened vector field and its flow are unchanged. -/
theorem w2_exists_mobius_cancel_chart_of_fourBand_safe_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X X_cut₀ : SmoothVectorField 5 M}
    {W₀ : Set M} (hW₀_open : IsOpen W₀)
    (hXcut₀_eq : ∀ x ∈ W₀, X_cut₀.toFun x = X.toFun x)
    {Φ₀ : ℝ → M → M}
    (hΦ₀0 : ∀ x, Φ₀ 0 x = x)
    (hΦ₀_add : ∀ s t x, Φ₀ s (Φ₀ t x) = Φ₀ (s + t) x)
    (hΦ₀_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ₀))
    (hΦ₀_curve : ∀ x, X_cut₀.IsIntegralCurve (fun t => Φ₀ t x) Set.univ)
    {k : Fin 5} {p q : M} {r_p r_q s_p s_q T₀ : ℝ}
    (hrp : 0 < r_p) (hrq : 0 < r_q)
    (hsp : 0 < s_p) (hsp_lt : s_p < r_p / 4)
    (hsq : 0 < s_q) (hsq_lt : s_q < r_q / 5)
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
    (hφp_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, chartVec φ_p X.toFun y = morseGrad2 k.1 y)
    (hφq_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, chartVec φ_q X.toFun y = morseGrad2 (k.1 + 1) y)
    (hFpq_lt : F p + r_p ^ 2 < F q - r_q ^ 2)
    (hγ₀_pos : ∀ t ∈ Set.Icc (0 : ℝ) T₀, 0 < X.lieDeriv F (Φ₀ t (φ_p.symm (insertCoord k (0, s_p)))))
    (V : Set M) (hV : IsOpen V)
    (hφp_V : φ_p.symm '' Metric.closedBall (0 : Euc5) r_p ⊆ V)
    (hφq_V : φ_q.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ V)
    (hγ₀_V : ∀ t ∈ Set.Icc (0 : ℝ) T₀, Φ₀ t (φ_p.symm (insertCoord k (0, s_p))) ∈ V)
    (hγ₀_end : Φ₀ T₀ (φ_p.symm (insertCoord k (0, s_p))) = φ_q.symm (insertCoord k (0, s_q)))
    (D : FourBandStraightenData F X X_cut₀ W₀ Φ₀ k q r_p r_q s_p s_q T₀ φ_p φ_q) :
    ∃ (ψ_ch : OpenPartialHomeomorph M Euc5) (R_ch δ_x : ℝ),
      0 < R_ch ∧ 0 < δ_x ∧ δ_x < 1 / 4 ∧
      ψ_ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M ∧
      ψ_ch.target = {y : Euc5 | ‖dropCoord k y‖ < R_ch ∧ |y k| < 1 + δ_x} ∧
      ψ_ch.source ⊆ W₀ ∩ V ∧
      ψ_ch.symm (EuclideanSpace.single k (-1 : ℝ)) = p ∧
      ψ_ch.symm (EuclideanSpace.single k (1 : ℝ)) = q ∧
      (∀ y ∈ ψ_ch.target, y k < -Real.tanh ((D.T_base + D.t_in) / 2) →
        ψ_ch.symm y = φ_p.symm (insertCoord k (expScale4 k ((D.T_base + D.t_in) / 2) (dropCoord k y), mobiusSP s_p (D.T_base + D.t_in) (y k)))) ∧
      (∀ y ∈ ψ_ch.target, Real.tanh ((D.T_base + D.t_in) / 2) < y k →
        ψ_ch.symm y = D.φ_q'.symm (insertCoord k (expScale4 k (-(D.T_base + D.t_in) / 2) (dropCoord k y), mobiusSQ (s_q / 5) (D.T_base + D.t_in) (y k)))) ∧
      (∀ y ∈ ψ_ch.target, chartVec ψ_ch D.X_str.toFun y = modelMorseVF k y) := by
  classical
  have hφp_int : φ_p.symm '' Metric.closedBall (0 : Euc5) r_p ⊆ W₀ ∩ V :=
    fun _ hx => ⟨hφp_W₀ hx, hφp_V hx⟩
  have hφq_int : φ_q.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ W₀ ∩ V :=
    fun _ hx => ⟨hφq_W₀ hx, hφq_V hx⟩
  -- Past the old terminal section the central ray remains in the q Morse ball.
  have hcentral : ∀ t ∈ Set.Icc (0 : ℝ) D.T_base,
      Φ₀ t (φ_p.symm (insertCoord k (0, s_p))) ∈ V := by
    intro t ht
    by_cases htle : t ≤ T₀
    · exact hγ₀_V t ⟨ht.1, htle⟩
    · have htq : 0 ≤ t - T₀ := by linarith
      have hvec : ∀ u : ℝ,
          (WithLp.toLp 2 fun i : Fin 5 =>
            if i.1 < k.1 + 1 then Real.exp (-2 * u) * insertCoord k (0, s_q) i
            else Real.exp (2 * u) * insertCoord k (0, s_q) i : Euc5) =
          insertCoord k (0, s_q * Real.exp (-2 * u)) := by
        intro u
        ext i
        by_cases hik : i = k
        · subst i
          simp [insertCoord_apply_same]
          ring
        · simp [insertCoord_apply_ne k hik]
      have hstay : ∀ u ∈ Set.Icc (0 : ℝ) (t - T₀),
          (WithLp.toLp 2 fun i : Fin 5 =>
            if i.1 < k.1 + 1 then Real.exp (-2 * u) * insertCoord k (0, s_q) i
            else Real.exp (2 * u) * insertCoord k (0, s_q) i : Euc5) ∈
              Metric.closedBall (0 : Euc5) r_q := by
        intro u hu
        rw [hvec, Metric.mem_closedBall, dist_zero_right]
        have hexp : Real.exp (-2 * u) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith only [hu.1])
        calc
          ‖insertCoord k (0, s_q * Real.exp (-2 * u))‖
              ≤ ‖(0 : Euc4)‖ + |s_q * Real.exp (-2 * u)| := norm_insertCoord_le k _ _
          _ = s_q * Real.exp (-2 * u) := by
            rw [norm_zero, zero_add, abs_of_pos (mul_pos hsq (Real.exp_pos _))]
          _ ≤ s_q := by nlinarith only [hsq, hexp]
          _ ≤ r_q := by linarith only [hsq_lt, hrq]
      have hflow := flow_morseGrad2_chart_5d
        (W₀ := W₀ ∩ V) (fun x hx => hXcut₀_eq x hx.1)
        hΦ₀0 hΦ₀_add hΦ₀_sm.continuous hΦ₀_curve hrq hφq_ma hcb_q hφq_int hφq_X
        le_rfl htq hstay (t - T₀) ⟨htq, le_rfl⟩
      rw [show t = (t - T₀) + T₀ by ring, ← hΦ₀_add, hγ₀_end]
      exact hflow.2.2
  -- The compact time interval [0,T_base] has a common transverse neighborhood in V.
  let U : Set Euc4 := Metric.ball 0 (r_p / 2)
  have hUopen : IsOpen U := Metric.isOpen_ball
  have h0U : (0 : Euc4) ∈ U := Metric.mem_ball_self (by positivity)
  have hslice : ∀ w ∈ U, insertCoord k (w, s_p) ∈ φ_p.target := by
    intro w hw
    apply hcb_p
    rw [Metric.mem_closedBall, dist_zero_right]
    have hw' : ‖w‖ < r_p / 2 := by
      simpa [U, Metric.mem_ball, dist_zero_right] using hw
    exact (norm_insertCoord_le k w s_p).trans (by rw [abs_of_pos hsp]; linarith only [hw', hsp_lt, hrp])
  have hslice_cont : ContinuousOn (fun w : Euc4 => φ_p.symm (insertCoord k (w, s_p))) U :=
    φ_p.continuousOn_symm.comp
      ((insertCoord k).continuous.comp (continuous_id.prodMk continuous_const)).continuousOn hslice
  let C : ℝ × Euc4 → M := fun z => Φ₀ z.1 (φ_p.symm (insertCoord k (z.2, s_p)))
  have hCcont : ContinuousOn C (Set.univ ×ˢ U) :=
    hΦ₀_sm.continuous.comp_continuousOn
      (continuous_fst.continuousOn.prodMk
        (hslice_cont.comp continuous_snd.continuousOn fun z hz => (by exact hz.2)))
  have hOopen : IsOpen ((Set.univ ×ˢ U) ∩ C ⁻¹' V) :=
    hCcont.isOpen_inter_preimage (isOpen_univ.prod hUopen) hV
  obtain ⟨Ut, Uw, _, hUwopen, hIt, h0Uw, hsub⟩ :=
    generalized_tube_lemma (isCompact_Icc (a := (0 : ℝ)) (b := D.T_base))
      (isCompact_singleton (x := (0 : Euc4))) hOopen (by
        rintro ⟨t, w⟩ ⟨ht, hw⟩
        rw [Set.mem_singleton_iff] at hw
        change w = 0 at hw
        subst w
        exact ⟨⟨Set.mem_univ _, h0U⟩, hcentral t ht⟩)
  obtain ⟨ε, hεpos, hεsub⟩ := Metric.mem_nhds_iff.mp
    (hUwopen.mem_nhds (h0Uw (Set.mem_singleton (0 : Euc4))))
  let r : ℝ := min D.r_eq ε
  have hrpos : 0 < r := lt_min D.hreq_pos hεpos
  have hP_hit_safe : ∀ w ∈ Metric.ball (0 : Euc4) r,
      0 < D.τ₀ w ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (D.τ₀ w), Φ₀ t (φ_p.symm (insertCoord k (w, s_p))) ∈ W₀ ∩ V) ∧
      Φ₀ (D.τ₀ w) (φ_p.symm (insertCoord k (w, s_p))) = φ_q.symm (insertCoord k (D.P₀ w, s_q)) := by
    intro w hw
    obtain ⟨hwP, _, _, hu_cap, _⟩ := D.hreq_sub w (Metric.ball_subset_ball (min_le_left _ _) hw)
    have hΔ := D.hΔ_nn (D.E_in.symm w)
      (Metric.closedBall_subset_ball (by linarith only [D.hreq0_pos]) hu_cap)
    rw [D.hΔ_eq, D.E_in.apply_symm_apply] at hΔ
    obtain ⟨hpos, hpath, hend⟩ := D.hP₀_hit w hwP
    refine ⟨hpos, fun t ht => ⟨hpath t ht, ?_⟩, hend⟩
    have htu : t ∈ Ut := hIt ⟨ht.1, by linarith only [ht.2, hΔ]⟩
    have hwu : w ∈ Uw := hεsub (Metric.ball_subset_ball (min_le_right _ _) hw)
    exact (hsub (Set.mk_mem_prod htu hwu)).2
  -- Re-use every geometric component of D; only the two transverse radii and ambient
  -- membership proofs change.  In particular its straightened field and flow do not change.
  let D' : FourBandStraightenData F X X_cut₀ (W₀ ∩ V) Φ₀ k q r_p r_q s_p s_q T₀ φ_p φ_q :=

    ⟨D.P₀, D.τ₀, r, hrpos, D.hP₀_0, D.hτ₀_0, hP_hit_safe, D.t_in,
      D.htin_pos, D.hetin_pos, D.hetin_neg, D.E_in, D.hEin_eq, D.R_cap, D.hRcap_pos, D.hRcap_rq,
      D.su, D.sv, D.φ_q', D.hφq'_ma, D.hcb_q', D.hφq'_symm, D.hφq'_img_cb, D.hφq'_img_ball,
      D.hφq'_F, D.hφq'_X, D.H₁, D.V₁, D.R₁, D.hR₁_pos, D.hR₁_lt, D.r₁_dom,
      D.hH₁_sm, D.hH₁_deriv, D.hH₁_deriv_raw, D.hH₁_0, D.hH₁_zero, D.M_pad, D.V₂, D.R₂,
      D.hR₂_pos, D.hR₂_lt, D.r₂_core, D.hMpad_cont, D.hMpad_0, D.hMpad_start, D.hMpad_deriv_V₂, D.P₂,
      D.hP₂_eq, D.hP₂_0, D.H₃, D.V₃, D.R₃, D.hR₃_pos, D.hR₃_lt, D.r₃_lin,
      D.hH₃_sm, D.hH₃_deriv_V₃, D.hH₃_0, D.hH₃_zero, D.hH₃_cancel, D.r_eq0, D.hreq0_pos, D.hreq0_cap,
      D.T_base, D.hTbase_pos, D.Δ, D.hΔ_eq, D.hΔ_nn, D.X₁, D.X₂, D.X₃,
      D.X₄, D.X_str, D.X_str_cut, D.K₁, D.K₂, D.K₃, D.K₄, D.K_str,
      D.hK₁_eq, D.hK₁_eq', D.hK₂_eq, D.hK₃_eq, D.hK₄_eq, D.hKstr_eq, D.hKstr_cpt, D.hK₁_ball,
      D.hK₂_ball, D.hK₃_ball, D.hK₄_ball, D.hKstr_ball, D.hKstr_disj_inner, D.h12, D.h13, D.h14,
      D.h23, D.h24, D.h34, D.hXstr_out, D.hXstr_1, D.hXstr_2, D.hXstr_3, D.hXstr_4,
      D.hXstr_pos, D.hXstr_zero, fun x hx => D.hXstrcut_eq x hx.1, D.hX₁_ic, D.hX₂_ic, D.hX₃_ic, D.hX₄_ic, D.hγq_tgt_of_band,
      D.hS4_cb, D.Φ_str, D.hΦs0, D.hΦs_add, D.hΦs_sm, D.hΦs_curve, r, hrpos,
      fun w hw => ⟨hw, (D.hreq_sub w (Metric.ball_subset_ball (min_le_left _ _) hw)).2⟩⟩
  exact exists_mobius_cancel_chart_of_fourBand_5d hF (hW₀_open.inter hV)
    (fun x hx => hXcut₀_eq x hx.1) hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve hrp hrq hsp hsp_lt hsq hsq_lt
    hφp_ma hφq_ma hcb_p hcb_q hp_zero hq_zero hφp_int hφq_int hφpq_disj hφp_F hφp_X hφq_X
    hFpq_lt hγ₀_pos D'

end Poincare4DModern.Outer
