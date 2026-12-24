import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_CancelLocalPart4B

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR20 Step 1 — Local 5D Milnor Cancellation Setup (`Part 4C`)

Modular setup structures and Steps 1–3 + Möbius middle-flow + compact exit sets `B_fwd`/`B_bwd`
used by `Part 4D` (forward transit), `Part 4E` (backward transit), and
`BKKPR20_Step1_HandleTradingCancelLocal5D.lean`.
-/

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace Classical

private abbrev Euc4 := Poincare4DModern.DiffTop.Euc 4
private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

section Part4CLocalCancelSetup

/-- Explicit 1D solution of `x' = 1 - x^2` on `(-1, 1)` starting at `x₀`. -/
noncomputable abbrev mobiusRK (x₀ t : ℝ) : ℝ :=
  ((1 + x₀) * Real.exp (2 * t) - (1 - x₀)) / ((1 + x₀) * Real.exp (2 * t) + (1 - x₀))

/-- Compact forward-exit face/wall set `B_fwd` in the Möbius chart `ψ_ch`. -/
abbrev cancelBfwd (k : Fin 5) (R_out δ_box : ℝ) : Set Euc5 :=
  {y : Euc5 | projU4 k (dropCoord k y) = 0 ∧
    ((y k = -(1 + 3 * δ_box / 4) ∧ ‖projV4 k (dropCoord k y)‖ ≤ R_out) ∨
     (‖projV4 k (dropCoord k y)‖ = R_out ∧ |y k| ≤ 1 + 3 * δ_box / 4))}

/-- Compact backward-exit face/wall set `B_bwd` in the Möbius chart `ψ_ch`. -/
abbrev cancelBbwd (k : Fin 5) (R_out δ_box : ℝ) : Set Euc5 :=
  {y : Euc5 | projV4 k (dropCoord k y) = 0 ∧
    ((y k = 1 + 3 * δ_box / 4 ∧ ‖projU4 k (dropCoord k y)‖ ≤ R_out) ∨
     (‖projU4 k (dropCoord k y)‖ = R_out ∧ |y k| ≤ 1 + 3 * δ_box / 4))}

/-- Compact connecting spine segment `S_core` in the Möbius chart `ψ_ch`. -/
abbrev cancelScore {M : Type*} [TopologicalSpace M] (k : Fin 5) (ψ_ch : OpenPartialHomeomorph M Euc5) (δ_box : ℝ) : Set M :=
  ψ_ch.symm '' {y : Euc5 | dropCoord k y = 0 ∧ |y k| ≤ 1 + 2 * δ_box / 3}

/-- Bundled input hypotheses for `exists_local_milnor_cancellation_5d`. -/
structure CancelLocalInput5D (M : Type*) [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M] where
  F : M → ℝ
  hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F
  X : SmoothVectorField 5 M
  X_cut₀ : SmoothVectorField 5 M
  W₀ : Set M
  K_cut₀ : Set M
  hW₀_open : IsOpen W₀
  hKcut₀_cpt : IsCompact K_cut₀
  hXcut₀_eq : ∀ x ∈ W₀, X_cut₀.toFun x = X.toFun x
  hXcut₀_van : ∀ x ∉ K_cut₀, X_cut₀.toFun x = 0
  Φ₀ : ℝ → M → M
  hΦ₀0 : ∀ x, Φ₀ 0 x = x
  hΦ₀_add : ∀ s t x, Φ₀ s (Φ₀ t x) = Φ₀ (s + t) x
  hΦ₀_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ₀)
  hΦ₀_curve : ∀ x, X_cut₀.IsIntegralCurve (fun t => Φ₀ t x) Set.univ
  k : Fin 5
  p : M
  q : M
  a : ℝ
  b : ℝ
  r_p : ℝ
  r_q : ℝ
  s_p : ℝ
  s_q : ℝ
  T₀ : ℝ
  hrp : 0 < r_p
  hrq : 0 < r_q
  hsp : 0 < s_p
  hsp_lt : s_p < r_p / 4
  hsq : 0 < s_q
  hsq_lt : s_q < r_q / 5
  hT₀ : 0 < T₀
  hFa_p : a < F p - r_p ^ 2
  hFpq_lt : F p + r_p ^ 2 < F q - r_q ^ 2
  hFq_b : F q + r_q ^ 2 < b
  hX_nn : ∀ x ∈ W₀, 0 ≤ X.lieDeriv F x
  hX_pos : ∀ x ∈ W₀, x ≠ p → x ≠ q → 0 < X.lieDeriv F x
  φ_p : OpenPartialHomeomorph M Euc5
  φ_q : OpenPartialHomeomorph M Euc5
  hφp_ma : φ_p ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M
  hφq_ma : φ_q ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M
  hcb_p : Metric.closedBall (0 : Euc5) r_p ⊆ φ_p.target
  hcb_q : Metric.closedBall (0 : Euc5) r_q ⊆ φ_q.target
  hp_zero : φ_p.symm 0 = p
  hq_zero : φ_q.symm 0 = q
  hφp_W₀ : φ_p.symm '' Metric.closedBall (0 : Euc5) r_p ⊆ W₀
  hφq_W₀ : φ_q.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ W₀
  hφpq_disj : Disjoint (φ_p.symm '' Metric.closedBall (0 : Euc5) r_p)
    (φ_q.symm '' Metric.closedBall (0 : Euc5) r_q)
  hφp_F : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, F (φ_p.symm y) = F p + morseQuad k.1 5 y
  hφq_F : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, F (φ_q.symm y) = F q + morseQuad (k.1 + 1) 5 y
  hφp_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, chartVec φ_p X.toFun y = morseGrad2 k.1 y
  hφq_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, chartVec φ_q X.toFun y = morseGrad2 (k.1 + 1) y
  hγ₀_W₀ : ∀ t ∈ Set.Icc (0 : ℝ) T₀, Φ₀ t (φ_p.symm (insertCoord k (0, s_p))) ∈ W₀
  hγ₀_end : Φ₀ T₀ (φ_p.symm (insertCoord k (0, s_p))) = φ_q.symm (insertCoord k (0, s_q))
  hγ₀_pos : ∀ t ∈ Set.Icc (0 : ℝ) T₀, 0 < X.lieDeriv F (Φ₀ t (φ_p.symm (insertCoord k (0, s_p))))
  htrans : ∀ (P : Euc4 → Euc4) (τ : Euc4 → ℝ) (L_P : Euc4 ≃L[ℝ] Euc4) (r_P : ℝ),
    0 < r_P → P 0 = 0 → τ 0 = T₀ → HasFDerivAt P L_P.toContinuousLinearMap 0 →
    (∀ w ∈ Metric.ball (0 : Euc4) r_P,
      Φ₀ (τ w) (φ_p.symm (insertCoord k (w, s_p))) = φ_q.symm (insertCoord k (P w, s_q))) →
    ∀ w : Euc4, projU4 k w = 0 → projV4 k (L_P w) = 0 → w = 0
  hSu_p_transit : ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_p / 4),
    projU4 k (dropCoord k y) = 0 → ¬ (dropCoord k y = 0 ∧ 0 < y k) →
    ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ t (φ_p.symm y) ∈ W₀) ∧ b < F (Φ₀ T (φ_p.symm y))
  hSu_q_transit : ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q / 4),
    projU4 k (dropCoord k y) = 0 → y k = 0 →
    ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ t (φ_q.symm y) ∈ W₀) ∧ b < F (Φ₀ T (φ_q.symm y))
  hSs_q_transit : ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q / 4),
    projV4 k (dropCoord k y) = 0 → ¬ (dropCoord k y = 0 ∧ 0 < y k) →
    ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ t (φ_q.symm y) ∈ W₀) ∧ F (Φ₀ (-T) (φ_q.symm y)) < a
  hSs_p_transit : ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_p / 4),
    projV4 k (dropCoord k y) = 0 → y k = 0 →
    ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ t (φ_p.symm y) ∈ W₀) ∧ F (Φ₀ (-T) (φ_p.symm y)) < a

/-- Bundled outputs of Steps 1–3 + Möbius middle-flow + compact boundary sets `B_fwd`, `B_bwd`. -/
structure CancelLocalSetup5D {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M] (I : CancelLocalInput5D M) where
  s_p' : ℝ
  s_q' : ℝ
  T₀' : ℝ
  hsp'_pos : 0 < s_p'
  hsq'_pos : 0 < s_q'
  hsp'_lt : s_p' < I.r_p / 4
  hsq'_lt : s_q' < I.r_q / 5
  hT₀'_pos : 0 < T₀'
  D : FourBandStraightenData I.F I.X I.X_cut₀ I.W₀ I.Φ₀ I.k I.q I.r_p I.r_q s_p' s_q' T₀' I.φ_p I.φ_q
  B : FourBandBackData D
  ψ_ch : OpenPartialHomeomorph M Euc5
  R_ch : ℝ
  δ_x : ℝ
  hRch_pos : 0 < R_ch
  hδx_pos : 0 < δ_x
  hδx_lt : δ_x < 1 / 4
  hψ_ma : ψ_ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M
  hψ_tgt : ψ_ch.target = {y : Euc5 | ‖dropCoord I.k y‖ < R_ch ∧ |y I.k| < 1 + δ_x}
  hψ_W₀ : ψ_ch.source ⊆ I.W₀
  hp_ch : ψ_ch.symm (EuclideanSpace.single I.k (-1 : ℝ)) = I.p
  hq_ch : ψ_ch.symm (EuclideanSpace.single I.k (1 : ℝ)) = I.q
  hψ_P : ∀ y ∈ ψ_ch.target, y I.k < -Real.tanh ((D.T_base + D.t_in) / 2) →
    ψ_ch.symm y = I.φ_p.symm (insertCoord I.k (expScale4 I.k ((D.T_base + D.t_in) / 2) (dropCoord I.k y),
      mobiusSP s_p' (D.T_base + D.t_in) (y I.k)))
  hψ_Q : ∀ y ∈ ψ_ch.target, Real.tanh ((D.T_base + D.t_in) / 2) < y I.k →
    ψ_ch.symm y = D.φ_q'.symm (insertCoord I.k (expScale4 I.k (-(D.T_base + D.t_in) / 2) (dropCoord I.k y),
      mobiusSQ (s_q' / 5) (D.T_base + D.t_in) (y I.k)))
  hψ_X : ∀ y ∈ ψ_ch.target, chartVec ψ_ch D.X_str.toFun y = modelMorseVF I.k y
  hXstr_nn : ∀ x ∈ I.W₀, 0 ≤ D.X_str.lieDeriv I.F x
  hU_uq_transit : ∀ y ∈ Metric.closedBall (0 : Euc5) (7 * I.r_q / 8),
    ‖projV4 I.k (dropCoord I.k y)‖ = 3 * I.r_q / 4 →
    ‖projU4 I.k (dropCoord I.k y)‖ ≤ D.R_cap → |y I.k| ≤ s_q' →
    ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, I.Φ₀ t (D.φ_q'.symm y) ∈ I.W₀) ∧ I.b < I.F (I.Φ₀ T (D.φ_q'.symm y))
  hU_sp_transit : ∀ y ∈ Metric.closedBall (0 : Euc5) (7 * I.r_p / 8),
    ‖projU4 I.k (dropCoord I.k y)‖ = 3 * I.r_p / 4 →
    ‖projV4 I.k (dropCoord I.k y)‖ ≤ s_p' → |y I.k| ≤ s_p' →
    ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), I.Φ₀ t (I.φ_p.symm y) ∈ I.W₀) ∧ I.F (I.Φ₀ (-T) (I.φ_p.symm y)) < I.a
  η : ℝ
  hη_pos : 0 < η
  hba_4η : 4 * η < I.b - I.a
  hFp_gt : I.a + 2 * η < I.F I.p
  hFq_lt : I.F I.q < I.b - 2 * η
  δ_hi : ℝ
  hδhi_pos : 0 < δ_hi
  hδhi_le : δ_hi ≤ δ_x / 2
  hmobSP_hi : ∀ x ∈ Set.Icc (-(1 + δ_hi)) (-1 : ℝ), |mobiusSP s_p' (D.T_base + D.t_in) x| < s_p' / 2
  hmobSQ_hi : ∀ x ∈ Set.Icc (1 : ℝ) (1 + δ_hi), |mobiusSQ (s_q' / 5) (D.T_base + D.t_in) x| < s_q' / 10
  hγ₀'_str : D.Φ_str (-D.T_base) (D.φ_q'.symm (insertCoord I.k (0, s_q'))) = I.φ_p.symm (insertCoord I.k (0, s_p'))
  hspine_le_Fq : ∀ x ∈ Set.Ioc (-1 : ℝ) (1 + 2 * δ_hi / 3), ∀ t ≥ 0,
    I.F (D.Φ_str t (ψ_ch.symm (EuclideanSpace.single I.k x))) ≤ I.F I.q
  hspine_ge_Fp : ∀ x ∈ Set.Ico (-(1 + 2 * δ_hi / 3)) (1 : ℝ), ∀ t ≤ 0,
    I.F I.p ≤ I.F (D.Φ_str t (ψ_ch.symm (EuclideanSpace.single I.k x)))
  R_out : ℝ
  hRout_pos : 0 < R_out
  hRout_lt_Rch : 2 * R_out < R_ch
  hRout_rp : Real.exp (D.T_base + D.t_in) * R_out ≤ I.r_p / 8
  hRout_rq : Real.exp (D.T_base + D.t_in) * R_out ≤ I.r_q / 8
  hRout_props : ∀ w : Euc4, ‖w‖ ≤ R_out →
    (∀ x ∈ Set.Icc (-(1 + δ_hi)) (1 + δ_hi),
      I.a + 2 * η < I.F (ψ_ch.symm (insertCoord I.k (w, x))) ∧ I.F (ψ_ch.symm (insertCoord I.k (w, x))) < I.b - 2 * η) ∧
    (∀ x ∈ Set.Icc (-Real.tanh ((D.T_base + D.t_in) / 2)) (1 + δ_hi),
      I.F I.p + s_p' ^ 2 / 2 < I.F (ψ_ch.symm (insertCoord I.k (w, x)))) ∧
    (∀ x ∈ Set.Icc (-(1 + δ_hi)) (Real.tanh ((D.T_base + D.t_in) / 2)),
      I.F (ψ_ch.symm (insertCoord I.k (w, x))) < I.F I.q - (s_q' / 5) ^ 2 / 2)
  c_mob : ℝ
  δ_box : ℝ
  hcmob_pos : 0 < c_mob
  hcmob_sp : c_mob ≤ s_p' / 2
  hcmob_sq : c_mob ≤ s_q' / 10
  hcmob_R : c_mob ≤ Real.exp (D.T_base + D.t_in) * R_out / 2
  hδbox_pos : 0 < δ_box
  hδbox_le_hi : δ_box ≤ δ_hi
  hδbox_le_x : δ_box ≤ δ_x
  hmobSP_box : |mobiusSP s_p' (D.T_base + D.t_in) (-(1 + 3 * δ_box / 4))| < c_mob
  hmobSQ_box : |mobiusSQ (s_q' / 5) (D.T_base + D.t_in) (1 + 3 * δ_box / 4)| < c_mob
  hflow_ψ_mid : ∀ (w : Euc4) (x₀ a_t b_t : ℝ), x₀ ∈ Set.Ioo (-1 : ℝ) 1 → a_t ≤ 0 → 0 ≤ b_t →
    (∀ s ∈ Set.Icc a_t b_t, ‖expScale4 I.k s w‖ ≤ R_out) →
    ∀ t ∈ Set.Icc a_t b_t,
      D.Φ_str t (ψ_ch.symm (insertCoord I.k (w, x₀))) = ψ_ch.symm (insertCoord I.k (expScale4 I.k t w, mobiusRK x₀ t)) ∧
      D.Φ_str t (ψ_ch.symm (insertCoord I.k (w, x₀))) ∈ I.W₀ ∧ mobiusRK x₀ t ∈ Set.Ioo (-1 : ℝ) 1
  hBfwd_sub : cancelBfwd I.k R_out δ_box ⊆ ψ_ch.target
  hBbwd_sub : cancelBbwd I.k R_out δ_box ⊆ ψ_ch.target
  hBfwd_cpt : IsCompact (cancelBfwd I.k R_out δ_box)
  hBbwd_cpt : IsCompact (cancelBbwd I.k R_out δ_box)
  hCfwd_cpt : IsCompact (ψ_ch.symm '' cancelBfwd I.k R_out δ_box)
  hCbwd_cpt : IsCompact (ψ_ch.symm '' cancelBbwd I.k R_out δ_box)

/-- Explicit flow formula along `modelMorseVF k` inside the Möbius chart `ψ_ch` on `(-1, 1)`. -/
lemma mobius_mid_flow_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} {X X_cut₀ : SmoothVectorField 5 M} {W₀ : Set M}
    {Φ₀ : ℝ → M → M} {k : Fin 5} {q : M} {r_p r_q s_p' s_q' T₀' : ℝ}
    {φ_p φ_q : OpenPartialHomeomorph M Euc5}
    (D : FourBandStraightenData F X X_cut₀ W₀ Φ₀ k q r_p r_q s_p' s_q' T₀' φ_p φ_q)
    {ψ_ch : OpenPartialHomeomorph M Euc5} {R_ch δ_x R_out : ℝ}
    (hδx_pos : 0 < δ_x) (hRout_pos : 0 < R_out) (hRout_lt_Rch : 2 * R_out < R_ch)
    (hψ_ma : ψ_ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hψ_tgt : ψ_ch.target = {y : Euc5 | ‖dropCoord k y‖ < R_ch ∧ |y k| < 1 + δ_x})
    (hψ_W₀ : ψ_ch.source ⊆ W₀)
    (hψ_X : ∀ y ∈ ψ_ch.target, chartVec ψ_ch D.X_str.toFun y = modelMorseVF k y) :
    ∀ (w : Euc4) (x₀ a_t b_t : ℝ), x₀ ∈ Set.Ioo (-1 : ℝ) 1 → a_t ≤ 0 → 0 ≤ b_t →
      (∀ s ∈ Set.Icc a_t b_t, ‖expScale4 k s w‖ ≤ R_out) →
      ∀ t ∈ Set.Icc a_t b_t,
        D.Φ_str t (ψ_ch.symm (insertCoord k (w, x₀))) = ψ_ch.symm (insertCoord k (expScale4 k t w, mobiusRK x₀ t)) ∧
        D.Φ_str t (ψ_ch.symm (insertCoord k (w, x₀))) ∈ W₀ ∧ mobiusRK x₀ t ∈ Set.Ioo (-1 : ℝ) 1 := by
  let rk : ℝ → ℝ → ℝ := mobiusRK
  have hflow_ψ_mid : ∀ (w : Euc4) (x₀ a_t b_t : ℝ), x₀ ∈ Set.Ioo (-1 : ℝ) 1 → a_t ≤ 0 → 0 ≤ b_t →
      (∀ s ∈ Set.Icc a_t b_t, ‖expScale4 k s w‖ ≤ R_out) →
      ∀ t ∈ Set.Icc a_t b_t,
        D.Φ_str t (ψ_ch.symm (insertCoord k (w, x₀))) = ψ_ch.symm (insertCoord k (expScale4 k t w, rk x₀ t)) ∧
        D.Φ_str t (ψ_ch.symm (insertCoord k (w, x₀))) ∈ W₀ ∧ rk x₀ t ∈ Set.Ioo (-1 : ℝ) 1 := by
    intro w x₀ a_t b_t hx₀ ha hb hw_bd
    have hden_pos : ∀ s : ℝ, 0 < (1 + x₀) * Real.exp (2 * s) + (1 - x₀) := fun s => by
      nlinarith only [hx₀.1, hx₀.2, Real.exp_pos (2 * s)]
    have hrk_Ioo : ∀ s : ℝ, rk x₀ s ∈ Set.Ioo (-1 : ℝ) 1 := fun s => by
      have hd := hden_pos s; dsimp [rk, mobiusRK]; rw [Set.mem_Ioo, lt_div_iff₀ hd, div_lt_iff₀ hd]
      exact ⟨by nlinarith only [hx₀.1, Real.exp_pos (2 * s)], by nlinarith only [hx₀.2]⟩
    let γ : ℝ → Euc5 := fun s => insertCoord k (expScale4 k s w, rk x₀ s)
    have hγ0 : γ 0 = insertCoord k (w, x₀) := by
      dsimp [γ, rk, mobiusRK]; rw [expScale4_zero, mul_zero, Real.exp_zero, mul_one]; congr 1; congr 1; ring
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
        exact hd.congr_deriv (by dsimp [rk, mobiusRK]; field_simp [(hden_pos s).ne']; ring)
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
      subst this; rw [D.hΦs0, expScale4_zero, show rk x₀ 0 = x₀ by dsimp [rk, mobiusRK]; rw [mul_zero, Real.exp_zero, mul_one]; ring]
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
  exact hflow_ψ_mid

set_option maxHeartbeats 600000 in
/-- Build the Steps 1–3 setup `CancelLocalSetup5D I` from `I : CancelLocalInput5D M`. -/
lemma build_cancelLocalSetup_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    (I : CancelLocalInput5D M) :
    Nonempty (CancelLocalSetup5D I) := by
  rcases I with ⟨F, hF, X, X_cut₀, W₀, K_cut₀, hW₀_open, hKcut₀_cpt, hXcut₀_eq, hXcut₀_van, Φ₀, hΦ₀0, hΦ₀_add, hΦ₀_sm, hΦ₀_curve, k, p, q, a, b, r_p, r_q, s_p, s_q, T₀, hrp, hrq, hsp, hsp_lt, hsq, hsq_lt, hT₀, hFa_p, hFpq_lt, hFq_b, hX_nn, hX_pos, φ_p, φ_q, hφp_ma, hφq_ma, hcb_p, hcb_q, hp_zero, hq_zero, hφp_W₀, hφq_W₀, hφpq_disj, hφp_F, hφq_F, hφp_X, hφq_X, hγ₀_W₀, hγ₀_end, hγ₀_pos, htrans, hSu_p_transit, hSu_q_transit, hSs_q_transit, hSs_p_transit⟩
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
        · rw [hik]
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
        · rw [hik]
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
  obtain ⟨s_p', s_q', hsp'_pos, hsq'_pos, hsp'_lt, hsq'_lt, hsp'_le_sp, hsq'_le_sq, hsp'_eps, hsq'_eps⟩ :
      ∃ s_p' s_q' : ℝ, 0 < s_p' ∧ 0 < s_q' ∧ s_p' < r_p / 4 ∧ s_q' < r_q / 5 ∧
        s_p' ≤ s_p ∧ s_q' ≤ s_q ∧ s_p' ≤ ε_sp / 2 ∧ s_q' ≤ ε_uq / 2 :=
    ⟨min s_p (ε_sp / 2), min s_q (ε_uq / 2), lt_min hsp (half_pos hεsp_pos), lt_min hsq (half_pos hεuq_pos),
      (min_le_left _ _).trans_lt hsp_lt, (min_le_left _ _).trans_lt hsq_lt,
      min_le_left _ _, min_le_left _ _, min_le_right _ _, min_le_right _ _⟩
  obtain ⟨T₀', hT₀'_pos, hγ₀'_W₀, hγ₀'_end, hγ₀'_pos, htrans'⟩ :=
    shrink_connect_sections_5d hXcut₀_eq hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve hrp hrq
      hsp hsp_lt hsp'_pos hsp'_le_sp hsq hsq_lt hsq'_pos hsq'_le_sq hT₀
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
      have h1 : s_q' ≤ ε_uq / 2 := hsq'_eps
      linarith only [hu, B.hRcap_bounds.1, h1, hεuq_pos]
    have hy'_k : |y' k| ≤ ε_uq := by
      have hEq : y' k = y k := by
        have h1 : ¬ (k.1 = 0 ∧ D.su ∧ 0 < k.1) := fun h => by omega
        have h2 : ¬ (k.1 = 4 ∧ D.sv ∧ k.1 < 4) := fun h => by omega
        change (if k.1 = 0 ∧ D.su ∧ 0 < k.1 then -y k else if k.1 = 4 ∧ D.sv ∧ k.1 < 4 then -y k else y k) = y k
        simp only [h1, h2, ↓reduceIte]
      rw [hEq]; have h1 : s_q' ≤ ε_uq / 2 := hsq'_eps; linarith only [hk, h1, hεuq_pos]
    rw [D.hφq'_symm]
    exact hεuq_tr y' (by rw [Metric.mem_closedBall, dist_zero_right, hy'_norm]; rwa [Metric.mem_closedBall, dist_zero_right] at hy) hy'_V hy'_U hy'_k
  have hU_sp_transit : ∀ y ∈ Metric.closedBall (0 : Euc5) (7 * r_p / 8),
      ‖projU4 k (dropCoord k y)‖ = 3 * r_p / 4 →
      ‖projV4 k (dropCoord k y)‖ ≤ s_p' → |y k| ≤ s_p' →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ t (φ_p.symm y) ∈ W₀) ∧ F (Φ₀ (-T) (φ_p.symm y)) < a := fun y hy hu hv hk =>
    hεsp_tr y hy hu (hv.trans (hsp'_eps.trans (by linarith only [hεsp_pos])))
      (hk.trans (hsp'_eps.trans (by linarith only [hεsp_pos])))
  -- Step 3: Choose `η`, then `δ_hi ≤ δ_x / 2`, then `R_out`, then `δ_box ≤ δ_hi`!
  obtain ⟨η, hη_pos, hba_4η, hFp_gt, hFq_lt⟩ :
      ∃ η : ℝ, 0 < η ∧ 4 * η < b - a ∧ a + 2 * η < F p ∧ F q < b - 2 * η := by
    let η : ℝ := min (r_p ^ 2 / 4) (r_q ^ 2 / 4)
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    have hba_4η : 4 * η < b - a := by
      have h1 : η ≤ r_p ^ 2 / 4 := min_le_left _ _
      have h2 : η ≤ r_q ^ 2 / 4 := min_le_right _ _
      nlinarith only [h1, h2, hFa_p, hFpq_lt, hFq_b, hrp, hrq]
    have hFp_gt : a + 2 * η < F p := by have : η ≤ r_p ^ 2 / 4 := min_le_left _ _; nlinarith only [this, hFa_p, hrp]
    have hFq_lt : F q < b - 2 * η := by have : η ≤ r_q ^ 2 / 4 := min_le_right _ _; nlinarith only [this, hFq_b, hrq]
    exact ⟨η, hη_pos, hba_4η, hFp_gt, hFq_lt⟩
  -- Pick `δ_hi ∈ (0, δ_x / 2]` so `|mobiusSP (-(1+δ_hi))| < s_p' / 2` and `|mobiusSQ (1+δ_hi)| < s_q' / 10`!
  obtain ⟨δ_hi, hδhi_pos, hδhi_le, hmobSP_hi, hmobSQ_hi⟩ :
      ∃ δ_hi : ℝ, 0 < δ_hi ∧ δ_hi ≤ δ_x / 2 ∧
        (∀ x ∈ Set.Icc (-(1 + δ_hi)) (-1 : ℝ), |mobiusSP s_p' T_big x| < s_p' / 2) ∧
        (∀ x ∈ Set.Icc (1 : ℝ) (1 + δ_hi), |mobiusSQ (s_q' / 5) T_big x| < s_q' / 10) := by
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
    exact ⟨δ_hi, hδhi_pos, hδhi_le, hmobSP_hi, hmobSQ_hi⟩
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
  obtain ⟨R_out, hRout_pos, hRout_lt_Rch, hRout_rp, hRout_rq, hRout_props⟩ :
      ∃ R_out : ℝ, 0 < R_out ∧ 2 * R_out < R_ch ∧ Real.exp T_big * R_out ≤ r_p / 8 ∧ Real.exp T_big * R_out ≤ r_q / 8 ∧
        ∀ w : Euc4, ‖w‖ ≤ R_out →
          (∀ x ∈ Set.Icc (-(1 + δ_hi)) (1 + δ_hi), a + 2 * η < F (ψ_ch.symm (insertCoord k (w, x))) ∧ F (ψ_ch.symm (insertCoord k (w, x))) < b - 2 * η) ∧
          (∀ x ∈ Set.Icc (-Real.tanh (T_big / 2)) (1 + δ_hi), F p + s_p' ^ 2 / 2 < F (ψ_ch.symm (insertCoord k (w, x)))) ∧
          (∀ x ∈ Set.Icc (-(1 + δ_hi)) (Real.tanh (T_big / 2)), F (ψ_ch.symm (insertCoord k (w, x))) < F q - (s_q' / 5) ^ 2 / 2) := by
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
    exact ⟨R_out, hRout_pos, hRout_lt_Rch, hRout_rp, hRout_rq, hRout_props⟩
  -- Now choose `δ_box ∈ (0, δ_hi]` TINY so `|mobiusSP (-(1+3δ/4))| < min (s_p'/2) (e^{T_big} R_out / 2)`
  -- and `|mobiusSQ (1+3δ/4)| < min (s_q'/10) (e^{T_big} R_out / 2)`!
  obtain ⟨c_mob, δ_box, hcmob_pos, hcmob_sp, hcmob_sq, hcmob_R, hδbox_pos, hδbox_le_hi, hδbox_le_x, hmobSP_box, hmobSQ_box⟩ :
      ∃ c_mob δ_box : ℝ, 0 < c_mob ∧ c_mob ≤ s_p' / 2 ∧ c_mob ≤ s_q' / 10 ∧ c_mob ≤ Real.exp T_big * R_out / 2 ∧
        0 < δ_box ∧ δ_box ≤ δ_hi ∧ δ_box ≤ δ_x ∧
        |mobiusSP s_p' T_big (-(1 + 3 * δ_box / 4))| < c_mob ∧
        |mobiusSQ (s_q' / 5) T_big (1 + 3 * δ_box / 4)| < c_mob := by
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
    exact ⟨c_mob, δ_box, hcmob_pos, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _,
      hδbox_pos, hδbox_le_hi, hδbox_le_x, hmobSP_box, hmobSQ_box⟩
  have hflow_ψ_mid := mobius_mid_flow_5d D hδx_pos hRout_pos hRout_lt_Rch hψ_ma hψ_tgt hψ_W₀ hψ_X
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
  exact ⟨⟨s_p', s_q', T₀', hsp'_pos, hsq'_pos, hsp'_lt, hsq'_lt, hT₀'_pos, D, B, ψ_ch, R_ch, δ_x, hRch_pos, hδx_pos, hδx_lt, hψ_ma, hψ_tgt, hψ_W₀, hp_ch, hq_ch, hψ_P, hψ_Q, hψ_X, hXstr_nn, hU_uq_transit, hU_sp_transit, η, hη_pos, hba_4η, hFp_gt, hFq_lt, δ_hi, hδhi_pos, hδhi_le, hmobSP_hi, hmobSQ_hi, hγ₀'_str, hspine_le_Fq, hspine_ge_Fp, R_out, hRout_pos, hRout_lt_Rch, hRout_rp, hRout_rq, hRout_props, c_mob, δ_box, hcmob_pos, hcmob_sp, hcmob_sq, hcmob_R, hδbox_pos, hδbox_le_hi, hδbox_le_x, hmobSP_box, hmobSQ_box, hflow_ψ_mid, hBfwd_sub, hBbwd_sub, hBfwd_cpt, hBbwd_cpt, hCfwd_cpt, hCbwd_cpt⟩⟩

end Part4CLocalCancelSetup

end Poincare4DModern.Outer
