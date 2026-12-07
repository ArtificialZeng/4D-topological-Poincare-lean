-- Close6 snapshot of Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade04B_LowerAndCancel.lean (sha256 5f3cb021d9742ffa050d318523d9bdc7c5588f31a3dfd69bceaea59ad7c88c0b), taken 2026-12-06T10:04Z.
-- Copied (not imported) to avoid build races with the live SwarmTrade lane; only the
-- namespace (Poincare4DModern.Outer -> Poincare4DModern.Outer.Close6) and module names
-- (BKKPR20_Step1_SwarmTrade* -> BKKPR20_Step1_Close6_*) were changed.
-- Maintained by the Close6 worker that owns Accept/Close6_Step1B.lean; this is a stable,
-- import-safe snapshot: please do not edit (add new Close6_* files instead).
import Poincare4DModern.Outer.BKKPR20_Step1_Close6_04A_CancelCore
import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeRadialSchedule5D

/-!
# Step 1B Swarm Trade 04B — Directed Lower-and-Cancel Engine

Builds the reusable directed lower-and-cancel engine for Stages 3 (forward `(1, 2)` elimination)
and 4 (reversed `(4, 3)` elimination) on top of `SwarmTrade04A_CancelCore`:

1. `w2_swarm_flow_agrees_ray_5d`: forward-ray agreement between complete cutoff flows agreeing
   with `X` on open domains, plus extraction of an open `X`-integral curve on an open interval
   containing `[0, ∞)` (used for pairwise disjointness of attaching skeletons and `K_avoid`
   disjointness).
2. `w2_swarm_stepA_lower_p_5d`: simultaneously lowers all index-1 critical points `p i` from
   `F (p i) = 1` to target heights `lp i ∈ (0.55, 0.99)` keeping `X` identically unchanged,
   preserving `F` on `{F ≤ 0.45} ∪ {1.05 ≤ F}` and near `K_avoid`.
3. `w2_swarm_stepB_lower_q_5d`: simultaneously lowers all index-2 critical points `q i` from
   `F₁ (q i) ∈ (2.35, 2.49)` to target heights `lq i ∈ (aq i, b_b i)` strictly above `lp i`,
   keeping `X` identically unchanged and preserving `F₁` near every `p j`, every other critical
   point, `K_avoid`, and `{F ≤ 0.45} ∪ {2.50 ≤ F}`.
4. `w2_swarm_directed_lower_and_cancel_5d`: combines explicit radial block coloring, Step A,
   Step B, simultaneous single-pair cancellation via `w2_swarm_single_pair_cancel_5d`, and global
   uniform radial spread via `w2_spread_of_height_scheduled_gap_blocks`!
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer.Close6

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace Classical

private abbrev Euc4 := Poincare4DModern.DiffTop.Euc 4
private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

section DirectedLowerAndCancel

private lemma swarm_cross_vec_norm_sq (d : ℝ) (v : Euc4) (hv : ‖v‖ = 1) (s : ℝ) :
    ‖w2TradeCrossVec d v s‖ ^ 2 = d ^ 2 + 2 * s ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp only [Real.norm_eq_abs, sq_abs]
  have h0 : w2TradeCrossVec d v s 0 = s := insertCoord_apply_same (0 : Fin 5) _ _
  have hsum : ∑ j : Fin 4, (w2TradeCrossVec d v s j.succ) ^ 2 =
      (d ^ 2 + s ^ 2) * ∑ j : Fin 4, (v j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold w2TradeCrossVec
    rw [show j.succ = (0 : Fin 5).succAbove j by simp, insertCoord_apply_succAbove]
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow]
    rw [Real.sq_sqrt (by positivity : 0 ≤ d ^ 2 + s ^ 2)]
  have hv2 : ∑ j : Fin 4, (v j) ^ 2 = 1 := by
    have hh := EuclideanSpace.norm_sq_eq v
    rw [hv] at hh
    simpa [Real.norm_eq_abs, sq_abs] using hh.symm
  rw [h0, hsum, hv2]
  ring


/-- Backward escape of a complete nonnegative-rescaling cutoff flow `(Y, Φ)` to a target level
`a_lo < F x₀` inside a critical-free compact radial slab. -/
private lemma exists_backward_hit_below_one_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F r_sm : M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (_hr_sm : Continuous r_sm)
    {X Y : SmoothVectorField 5 M}
    (hX_nn : ∀ x : M, 0 ≤ X.lieDeriv F x)
    (hX_pos : ∀ x : M, 0 < X.lieDeriv F x ↔ ¬ IsCriticalPt 5 F x)
    {R_old : ℝ} (hR_old : 0 ≤ R_old)
    (hX_spread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r_sm (γ b) - r_sm (γ a)| ≤ R_old)
    {U_big : Set M}
    (hY_eq : ∀ x ∈ U_big, Y.toFun x = X.toFun x)
    {η : M → ℝ} (_hη_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ η)
    (hη_rng : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hY_smul : ∀ x, Y.toFun x = η x • X.toFun x)
    {Φ : ℝ → M → M}
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ))
    (hΦcurve : ∀ x, Y.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {a_lo c_hi : ℝ} {x₀ : M}
    (ha_lo : a_lo < F x₀) (hx₀_hi : F x₀ ≤ c_hi)
    (hK_cpt : IsCompact {x : M | a_lo ≤ F x ∧ F x ≤ c_hi ∧ r_sm x ≤ r_sm x₀ + R_old})
    (hK_Ubig : {x : M | a_lo ≤ F x ∧ F x ≤ c_hi ∧ r_sm x ≤ r_sm x₀ + R_old} ⊆ U_big)
    (hnocrit : ∀ x, a_lo ≤ F x → F x ≤ c_hi → ¬ IsCriticalPt 5 F x) :
    ∃ T < 0, F (Φ T x₀) = a_lo ∧
      ∀ t ∈ Set.Icc T 0, a_lo ≤ F (Φ t x₀) ∧ F (Φ t x₀) ≤ F x₀ ∧
        |r_sm (Φ t x₀) - r_sm x₀| ≤ R_old ∧ Φ t x₀ ∈ U_big := by
  have hY_nn : ∀ x, 0 ≤ Y.lieDeriv F x := fun x => by
    unfold SmoothVectorField.lieDeriv; rw [hY_smul x, map_smul, smul_eq_mul]
    exact mul_nonneg (hη_rng x).1 (hX_nn x)
  have hmono : ∀ x, Monotone (fun t => F (Φ t x)) := fun x =>
    monotone_of_deriv_nonneg
      (fun t => ((hΦcurve x).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)).differentiableAt)
      (fun t => by rw [((hΦcurve x).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)).deriv]; exact hY_nn _)
  have hspread : ∀ t ≤ 0, |r_sm (Φ t x₀) - r_sm x₀| ≤ R_old := fun t ht => by
    have h := w2_nonnegative_smul_flow_spread_5d η (fun z => (hη_rng z).1) hY_smul r_sm R_old hR_old hX_spread Φ hΦ0 hΦadd hΦcurve x₀ t 0 ht
    rw [hΦ0, abs_sub_comm] at h; exact h
  have hex_below : ∃ t < 0, F (Φ t x₀) < a_lo := by
    by_contra hall; push Not at hall
    let Y_neg : SmoothVectorField 5 M := SmoothVectorField.neg Y
    let Φ_neg : ℝ → M → M := fun t z => Φ (-t) z
    have hYneg_lie : ∀ z, Y_neg.lieDeriv (fun w => -F w) z = Y.lieDeriv F z :=
      fun z => neg_vf_lieDeriv_neg (m := 4) Y hF z
    have hΦneg_curv : ∀ z, Y_neg.IsIntegralCurve (fun t => Φ_neg t z) Set.univ := fun z => by
      refine ⟨(hΦsm.continuous.comp ((continuous_neg).prodMk continuous_const)).continuousOn, fun t _ e he hmem => ?_⟩
      have hd := (hΦcurve z).2 (-t) (Set.mem_univ (-t)) e he hmem
      have hcomp := hd.scomp t (hasDerivAt_neg t)
      have hcv : chartVec e Y_neg.toFun (e (Φ (-t) z)) = -(chartVec e Y.toFun (e (Φ (-t) z))) := by
        unfold chartVec Y_neg SmoothVectorField.neg
        rw [e.left_inv hmem]
        change tangentSpaceCastModel (𝓘(ℝ, Euc5)) _
          ((mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e (Φ (-t) z)) ((-1 : ℝ) • Y.toFun (Φ (-t) z))) = _
        rw [map_smul, map_smul, neg_one_smul]
      rw [hcv]; exact hcomp.congr_deriv (by simp)
    have htrap_all : ∀ t ≥ 0, Φ_neg t x₀ ∈ {x : M | a_lo ≤ F x ∧ F x ≤ c_hi ∧ r_sm x ≤ r_sm x₀ + R_old} := fun t ht => by
      have hlo : a_lo ≤ F (Φ (-t) x₀) := by
        rcases eq_or_lt_of_le ht with rfl | hpos
        · simp [hΦ0]; linarith
        · exact hall (-t) (by linarith)
      have hhi : F (Φ (-t) x₀) ≤ c_hi := le_trans (by simpa [hΦ0] using hmono x₀ (show -t ≤ 0 by linarith)) hx₀_hi
      have hrad : r_sm (Φ (-t) x₀) ≤ r_sm x₀ + R_old := by linarith [(abs_le.mp (hspread (-t) (by linarith))).2]
      exact ⟨hlo, hhi, hrad⟩
    have he : ∀ᶠ t : ℝ in atTop, Φ_neg t x₀ ∈ {x : M | a_lo ≤ F x ∧ F x ≤ c_hi ∧ r_sm x ≤ r_sm x₀ + R_old} :=
      (eventually_ge_atTop 0).mono htrap_all
    obtain ⟨p, hpK, hp⟩ := hK_cpt.exists_mapClusterPt_of_frequently he.frequently
    have hneg_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (fun w => -F w) :=
      ((contMDiff_const (c := (0 : ℝ))).sub hF).congr fun w => by simp
    have hzero := w2_flow_cluster_lieDeriv_zero_5d Y_neg (fun w => -F w) hneg_sm
      (fun z => by rw [hYneg_lie]; exact hY_nn z) Φ_neg
      (fun z => by simp [Φ_neg, hΦ0]) (fun s t z => by simp only [Φ_neg, hΦadd]; congr 1; ring)
      (fun t => hΦsm.continuous.comp (continuous_const.prodMk continuous_id)) hΦneg_curv
      x₀ (-a_lo) (fun t ht => neg_le_neg (htrap_all t ht).1) p hp
    rw [hYneg_lie] at hzero
    have hXp : X.lieDeriv F p = 0 := by
      unfold SmoothVectorField.lieDeriv at hzero ⊢; rwa [hY_eq p (hK_Ubig hpK)] at hzero
    exact hnocrit p hpK.1 hpK.2.1 ((not_iff_not.mpr (hX_pos p)).mp (by linarith) |> not_not.mp)
  obtain ⟨t₁, ht₁_neg, ht₁_lt⟩ := hex_below
  have hcont_t : Continuous (fun t => F (Φ t x₀)) :=
    hF.continuous.comp (hΦsm.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨T, hT_Icc, hT_eq⟩ := intermediate_value_Icc ht₁_neg.le hcont_t.continuousOn
    ⟨ht₁_lt.le, by rw [hΦ0]; exact ha_lo.le⟩
  change F (Φ T x₀) = a_lo at hT_eq
  have hT_neg : T < 0 := lt_of_le_of_ne hT_Icc.2 fun h0 => by rw [h0, hΦ0] at hT_eq; linarith
  refine ⟨T, hT_neg, hT_eq, fun t ht => ?_⟩
  have hlo : a_lo ≤ F (Φ t x₀) := by rw [← hT_eq]; exact hmono x₀ ht.1
  have hhi : F (Φ t x₀) ≤ F x₀ := by simpa [hΦ0] using hmono x₀ ht.2
  have hrad := hspread t ht.2
  exact ⟨hlo, hhi, hrad, hK_Ubig ⟨hlo, le_trans hhi hx₀_hi, by linarith [(abs_le.mp hrad).2]⟩⟩

/-- If a complete cutoff flow `(Y₁, Φ₁)` stays in `U₁` (where `Y₁ = X`) for all `t ≥ 0`, then:
1. `t ↦ Φ₁ t w` is an `X`-integral curve on an open set `I ⊇ Set.Ici 0`;
2. for any other complete cutoff flow `(Y₂, Φ₂)` agreeing with `X` on open `U₂`, if `Φ₁ t w ∈ U₂`
   for all `t ≥ 0`, then `Φ₁ t w = Φ₂ t w` for all `t ≥ 0`. -/
private lemma w2_swarm_flow_ray_X_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X Y₁ : SmoothVectorField 5 M} {U₁ : Set M} (hU₁_open : IsOpen U₁)
    (hY₁_eq : ∀ x ∈ U₁, Y₁.toFun x = X.toFun x)
    {Φ₁ : ℝ → M → M}
    (hΦ₁_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ₁))
    (hΦ₁_curv : ∀ x, Y₁.IsIntegralCurve (fun t => Φ₁ t x) Set.univ)
    {w : M} (hstay₁ : ∀ t : ℝ, 0 ≤ t → Φ₁ t w ∈ U₁) :
    ∃ I : Set ℝ, IsOpen I ∧ Set.Ici (0 : ℝ) ⊆ I ∧ X.IsIntegralCurve (fun t => Φ₁ t w) I := by
  let I : Set ℝ := (fun t => Φ₁ t w) ⁻¹' U₁
  have hcont : Continuous (fun t => Φ₁ t w) :=
    hΦ₁_sm.continuous.comp (continuous_id.prodMk continuous_const)
  refine ⟨I, hU₁_open.preimage hcont, fun t ht => hstay₁ t ht, hcont.continuousOn, fun t ht e he hmem => ?_⟩
  have hd := (hΦ₁_curv w).2 t (Set.mem_univ t) e he hmem
  have hcv : chartVec e X.toFun (e (Φ₁ t w)) = chartVec e Y₁.toFun (e (Φ₁ t w)) := by
    unfold chartVec; rw [e.left_inv hmem, hY₁_eq (Φ₁ t w) ht]
  rwa [hcv]

private lemma w2_swarm_flow_agrees_ray_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X Y₁ Y₂ : SmoothVectorField 5 M} {U₁ U₂ : Set M}
    (hU₁_open : IsOpen U₁) (hU₂_open : IsOpen U₂)
    (hY₁_eq : ∀ x ∈ U₁, Y₁.toFun x = X.toFun x)
    (hY₂_eq : ∀ x ∈ U₂, Y₂.toFun x = X.toFun x)
    {Φ₁ Φ₂ : ℝ → M → M}
    (hΦ₁_0 : ∀ x, Φ₁ 0 x = x) (hΦ₂_0 : ∀ x, Φ₂ 0 x = x)
    (hΦ₁_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ₁))
    (hΦ₁_curv : ∀ x, Y₁.IsIntegralCurve (fun t => Φ₁ t x) Set.univ)
    (hΦ₂_curv : ∀ x, Y₂.IsIntegralCurve (fun t => Φ₂ t x) Set.univ)
    {w : M} (hstay₁ : ∀ t : ℝ, 0 ≤ t → Φ₁ t w ∈ U₁)
    (hstay₂ : ∀ t : ℝ, 0 ≤ t → Φ₁ t w ∈ U₂) :
    ∀ t : ℝ, 0 ≤ t → Φ₁ t w = Φ₂ t w := by
  obtain ⟨I, hI_open, hIci_I, hcurvX⟩ := w2_swarm_flow_ray_X_5d hU₁_open hY₁_eq hΦ₁_sm hΦ₁_curv hstay₁
  intro t ht
  have hag := w2_flow_agrees_on_segment_5d hU₂_open hY₂_eq Φ₂ hΦ₂_0 hΦ₂_curv hI_open hcurvX
    (by rw [Set.uIcc_of_le ht]; exact fun s hs => hIci_I hs.1)
    (by rw [Set.uIcc_of_le ht]; exact fun s hs => hstay₂ s hs.1)
    t Set.right_mem_uIcc
  rw [hΦ₁_0] at hag
  exact hag.symm

set_option maxHeartbeats 1600000 in
/-- **Step A (`w2_swarm_stepA_lower_p_5d`)**: Simultaneously lowers every index-1 critical point
`p i` from `F (p i) = 1` to `lp i ∈ (0.55, 0.99)`, keeping `X` identically unchanged and
preserving `F` on `{F ≤ 0.45} ∪ {1.05 ≤ F}` and near `K_avoid`. -/
private lemma w2_swarm_stepA_lower_p_5d
    {M ι : Type*} [MetricSpace M] [SecondCountableTopology M] [LocallyCompactSpace M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F r_sm : M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hMorse : IsMorse 5 F)
    (hr_sm : Continuous r_sm)
    (hF_bounds : ∀ x : M, -(1 / 2 : ℝ) < F x ∧ F x < 11 / 2)
    (hSlab_cpt : ∀ a b s : ℝ, (0.25 : ℝ) ≤ a → b ≤ 2.75 → IsCompact {x : M | a ≤ F x ∧ F x ≤ b ∧ r_sm x ≤ s})
    {X : SmoothVectorField 5 M}
    (hX_nn : ∀ x : M, 0 ≤ X.lieDeriv F x)
    (hX_pos : ∀ x : M, 0 < X.lieDeriv F x ↔ ¬ IsCriticalPt 5 F x)
    {R_old : ℝ} (hR_old : 0 ≤ R_old)
    (hX_spread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r_sm (γ b) - r_sm (γ a)| ≤ R_old)
    (p q : ι → M)
    (hp_inj : Function.Injective p)
    (hp_crit : ∀ i, IsCriticalPt 5 F (p i))
    (hp_F : ∀ i, F (p i) = 1)
    (hq_F : ∀ i, F (q i) ∈ Set.Ioo (2.35 : ℝ) (2.49 : ℝ))
    (hother_crit : ∀ w : M, IsCriticalPt 5 F w → (∀ i, w ≠ p i) → (∀ i, w ≠ q i) → (1.5 : ℝ) ≤ F w)
    (ha_fin : ∀ s : ℝ, {i : ι | r_sm (p i) ≤ s}.Finite)
    {D_q : ℝ} (_hDq_nn : 0 ≤ D_q)
    (φ_p : ι → OpenPartialHomeomorph M Euc5)
    (hφp_ma : ∀ i, φ_p i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (R_p : ι → ℝ) (hRp_pos : ∀ i, 0 < R_p i)
    (hcb_Rp : ∀ i, Metric.closedBall (0 : Euc5) (R_p i) ⊆ (φ_p i).target)
    (hp_zero : ∀ i, (φ_p i).symm 0 = p i)
    (hφp_F : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (R_p i), F ((φ_p i).symm y) = F (p i) + morseQuad 1 5 y)
    (hφp_X : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (R_p i), chartVec (φ_p i) X.toFun y = morseGrad2 1 y)
    (hφp_box : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (R_p i),
      (0.45 : ℝ) < F ((φ_p i).symm y) ∧ F ((φ_p i).symm y) < 1.55 ∧ |r_sm ((φ_p i).symm y) - r_sm (p i)| ≤ D_q + 1 / 2)
    (Y_i : ι → SmoothVectorField 5 M) (U_big_i : ι → Set M) (Φ_i : ι → ℝ → M → M)
    (hUbig_open : ∀ i, IsOpen (U_big_i i))
    (hSlab_sub_Ubig : ∀ i,
      {x : M | (0.35 : ℝ) ≤ F x ∧ F x ≤ 2.65 ∧ r_sm x ≤ r_sm (p i) + (D_q + R_old + 1) + 2 * R_old + 6} ⊆ U_big_i i)
    (hYi_eq : ∀ i, ∀ x ∈ U_big_i i, (Y_i i).toFun x = X.toFun x)
    (hYi_smul : ∀ i, ∃ η : M → ℝ, ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ η ∧
      (∀ x, η x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x, (Y_i i).toFun x = η x • X.toFun x))
    (hΦi_0 : ∀ i x, Φ_i i 0 x = x)
    (hΦi_add : ∀ i s t x, Φ_i i s (Φ_i i t x) = Φ_i i (s + t) x)
    (hΦi_sm : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry (Φ_i i)))
    (hΦi_curv : ∀ i x, (Y_i i).IsIntegralCurve (fun t => Φ_i i t x) Set.univ)
    (hΦi_mono_F : ∀ i x, Monotone (fun t => F (Φ_i i t x)))
    (hΦi_spread : ∀ i x t, |r_sm (Φ_i i t x) - r_sm x| ≤ R_old)
    {K_avoid : Set M} (hKavoid_cl : IsClosed K_avoid)
    (hKavoid_p : ∀ i, Disjoint K_avoid ((φ_p i).symm '' Metric.closedBall (0 : Euc5) (R_p i)) ∧
      ∀ (α : ℝ → M) (I : Set ℝ), IsOpen I → Set.Ici (0 : ℝ) ⊆ I → X.IsIntegralCurve α I →
        α 0 ∈ K_avoid → ¬ Tendsto α atTop (𝓝 (p i)))
    (lp : ι → ℝ) (hlp_rng : ∀ i, (0.55 : ℝ) < lp i ∧ lp i < 0.99) :
    ∃ (F₁ : M → ℝ) (T_p : ι → Set M),
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F₁ ∧
      IsMorse 5 F₁ ∧
      (∀ x, -(1 / 2 : ℝ) < F₁ x ∧ F₁ x < 11 / 2) ∧
      (∀ x, 0 ≤ X.lieDeriv F₁ x) ∧
      (∀ x, 0 < X.lieDeriv F₁ x ↔ ¬ IsCriticalPt 5 F₁ x) ∧
      (∀ x, IsCriticalPt 5 F₁ x ↔ IsCriticalPt 5 F x) ∧
      (∀ i, F₁ (p i) = lp i) ∧
      (∀ i, F₁ =ᶠ[𝓝 (p i)] fun w => F w + (lp i - F (p i))) ∧
      (∀ x, IsCriticalPt 5 F x → (∀ i, x ≠ p i) → F₁ =ᶠ[𝓝 x] F) ∧
      (∀ i, IsCompact (T_p i)) ∧
      LocallyFinite T_p ∧
      (∀ i, T_p i ⊆ {x : M | (0.45 : ℝ) ≤ F x ∧ F x ≤ 1.05}) ∧
      (∀ i, Disjoint (T_p i) K_avoid) ∧
      (∀ x, (∀ i, x ∉ T_p i) → F₁ x = F x) ∧
      (∀ x, F x ≤ (0.45 : ℝ) → F₁ x = F x) ∧
      (∀ x, (1.05 : ℝ) ≤ F x → F₁ x = F x) ∧
      (∀ x, (0.48 : ℝ) ≤ F₁ x → F₁ x ≤ 1.05 → (0.45 : ℝ) ≤ F x ∧ F x ≤ 1.05) := by
  classical
  let a : ι → ℝ := fun i => r_sm (p i)
  let d_canc : ℝ := D_q + R_old + 1
  have hφp_Ubig : ∀ i, (φ_p i).symm '' Metric.closedBall (0 : Euc5) (R_p i) ⊆ U_big_i i := by
    intro i
    rintro _ ⟨y, hy, rfl⟩
    have hb := hφp_box i y hy
    exact hSlab_sub_Ubig i ⟨by linarith, by linarith, by linarith [(abs_le.mp hb.2.2).2]⟩
  -- Build compact 1D backward skeletons `L_p i` from `p i` down to `F = 0.43`:
  have hp_skel_ex : ∀ i : ι, ∃ (η_p0 : ℝ) (T_p_b : Bool → ℝ),
      0 < η_p0 ∧ 4 * η_p0 < (R_p i) ^ 2 / 4 ∧ η_p0 < 0.02 ∧
      ∀ b : Bool, T_p_b b < 0 ∧
        F (Φ_i i (T_p_b b) ((φ_p i).symm (mkEuc5 (if b then Real.sqrt η_p0 else -Real.sqrt η_p0) 0 0 0 0))) = 0.43 ∧
        ∀ t ∈ Set.Icc (T_p_b b) 0,
          0.43 ≤ F (Φ_i i t ((φ_p i).symm (mkEuc5 (if b then Real.sqrt η_p0 else -Real.sqrt η_p0) 0 0 0 0))) ∧
          F (Φ_i i t ((φ_p i).symm (mkEuc5 (if b then Real.sqrt η_p0 else -Real.sqrt η_p0) 0 0 0 0))) ≤ 1 - η_p0 ∧
          |r_sm (Φ_i i t ((φ_p i).symm (mkEuc5 (if b then Real.sqrt η_p0 else -Real.sqrt η_p0) 0 0 0 0))) - a i| ≤ d_canc ∧
          Φ_i i t ((φ_p i).symm (mkEuc5 (if b then Real.sqrt η_p0 else -Real.sqrt η_p0) 0 0 0 0)) ∈ U_big_i i := by
    intro i
    let η0 : ℝ := min 0.01 ((R_p i) ^ 2 / 32)
    have hη0_pos : 0 < η0 := lt_min (by norm_num) (div_pos (sq_pos_of_pos (hRp_pos i)) (by norm_num))
    have hη0_sm : 4 * η0 < (R_p i) ^ 2 / 4 := by have : η0 ≤ (R_p i) ^ 2 / 32 := min_le_right _ _; nlinarith
    have hη0_02 : η0 < 0.02 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hboth : ∀ b : Bool, ∃ T < 0,
        F (Φ_i i T ((φ_p i).symm (mkEuc5 (if b then Real.sqrt η0 else -Real.sqrt η0) 0 0 0 0))) = 0.43 ∧
        ∀ t ∈ Set.Icc T 0,
          0.43 ≤ F (Φ_i i t ((φ_p i).symm (mkEuc5 (if b then Real.sqrt η0 else -Real.sqrt η0) 0 0 0 0))) ∧
          F (Φ_i i t ((φ_p i).symm (mkEuc5 (if b then Real.sqrt η0 else -Real.sqrt η0) 0 0 0 0))) ≤ 1 - η0 ∧
          |r_sm (Φ_i i t ((φ_p i).symm (mkEuc5 (if b then Real.sqrt η0 else -Real.sqrt η0) 0 0 0 0))) - a i| ≤ d_canc ∧
          Φ_i i t ((φ_p i).symm (mkEuc5 (if b then Real.sqrt η0 else -Real.sqrt η0) 0 0 0 0)) ∈ U_big_i i := by
      intro b
      set z_b : Euc5 := mkEuc5 (if b then Real.sqrt η0 else -Real.sqrt η0) 0 0 0 0
      have hzb_cb : z_b ∈ Metric.closedBall (0 : Euc5) (R_p i) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hsq : ‖z_b‖ ^ 2 = η0 := by
          rw [norm_sq_euc5]; dsimp [z_b]; cases b <;> simp [Real.sq_sqrt hη0_pos.le]
        nlinarith [norm_nonneg z_b, hRp_pos i]
      have hF_zb : F ((φ_p i).symm z_b) = 1 - η0 := by
        rw [hφp_F i z_b hzb_cb, hp_F i]
        unfold morseQuad; simp only [Finset.sum_filter, Fin.sum_univ_five, z_b,
          mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
        cases b <;> simp [Real.sq_sqrt hη0_pos.le] <;> ring
      have hrad_zb : |r_sm ((φ_p i).symm z_b) - a i| ≤ D_q + 1 / 2 := (hφp_box i z_b hzb_cb).2.2
      rcases hYi_smul i with ⟨ηc, hηc_sm, hηc_rng, hYc_smul⟩
      obtain ⟨T, hT_neg, hTF, hT_all⟩ := exists_backward_hit_below_one_5d hF hr_sm hX_nn hX_pos hR_old hX_spread
        (hYi_eq i) hηc_sm hηc_rng hYc_smul (hΦi_0 i) (hΦi_add i) (hΦi_sm i) (hΦi_curv i)
        (a_lo := 0.43) (c_hi := 1 - η0) (x₀ := (φ_p i).symm z_b) (by linarith) hF_zb.le
        (hSlab_cpt 0.43 (1 - η0) (r_sm ((φ_p i).symm z_b) + R_old) (by norm_num) (by linarith))
        (fun x hx => hSlab_sub_Ubig i ⟨by linarith [hx.1], by linarith [hx.2.1],
          by linarith [hx.2.2, (abs_le.mp hrad_zb).2]⟩)
        (fun x hxlo hxhi hcr => by
          by_cases hexp : ∃ k, x = p k
          · rcases hexp with ⟨k, rfl⟩; linarith [hp_F k]
          · by_cases hexq : ∃ k, x = q k
            · rcases hexq with ⟨k, rfl⟩; linarith [(hq_F k).1]
            · push Not at hexp hexq; linarith [hother_crit x hcr hexp hexq])
      refine ⟨T, hT_neg, hTF, fun t ht => ?_⟩
      have ha := hT_all t ht
      have hrad_t : |r_sm (Φ_i i t ((φ_p i).symm z_b)) - a i| ≤ d_canc := by
        have h1 := abs_le.mp ha.2.2.1; have h2 := abs_le.mp hrad_zb
        rw [abs_le]; dsimp [d_canc]; exact ⟨by linarith, by linarith⟩
      exact ⟨ha.1, by linarith [ha.2.1], hrad_t, ha.2.2.2⟩
    choose T_p_b hTpb using hboth
    exact ⟨η0, T_p_b, hη0_pos, hη0_sm, hη0_02, hTpb⟩
  choose η_p0 T_p_b hηp0_pos hηp0_sm hηp0_02 hTpb using hp_skel_ex
  let L_p_core : ι → Set M := fun i =>
    (φ_p i).symm '' ((fun s : ℝ => mkEuc5 s 0 0 0 0) '' Set.Icc (-Real.sqrt (η_p0 i)) (Real.sqrt (η_p0 i)))
  let L_p_arm : ι → Bool → Set M := fun i b =>
    (fun t => Φ_i i t ((φ_p i).symm (mkEuc5 (if b then Real.sqrt (η_p0 i) else -Real.sqrt (η_p0 i)) 0 0 0 0))) ''
      Set.Icc (T_p_b i b) 0
  let L_p : ι → Set M := fun i => L_p_core i ∪ L_p_arm i true ∪ L_p_arm i false
  have hmk_cont : Continuous (fun s : ℝ => mkEuc5 s 0 0 0 0) :=
    ((WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv).continuous.comp
      (continuous_pi fun j => by fin_cases j <;> continuity)
  have hcore_cb : ∀ i, ∀ s ∈ Set.Icc (-Real.sqrt (η_p0 i)) (Real.sqrt (η_p0 i)),
      mkEuc5 s 0 0 0 0 ∈ Metric.closedBall (0 : Euc5) (R_p i) := fun i s hs => by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖mkEuc5 s 0 0 0 0‖ ^ 2 = s ^ 2 := by rw [norm_sq_euc5]; simp
    have hs2 : s ^ 2 ≤ η_p0 i := by have := Real.sq_sqrt (hηp0_pos i).le; nlinarith [hs.1, hs.2]
    nlinarith [norm_nonneg (mkEuc5 s 0 0 0 0), hηp0_sm i, hRp_pos i]
  have hLp_cpt : ∀ i, IsCompact (L_p i) := fun i => by
    have hcore_cpt : IsCompact (L_p_core i) :=
      (isCompact_Icc.image hmk_cont).image_of_continuousOn
        ((φ_p i).continuousOn_symm.mono (by rintro _ ⟨s, hs, rfl⟩; exact hcb_Rp i (hcore_cb i s hs)))
    have harm_cpt : ∀ b, IsCompact (L_p_arm i b) := fun b =>
      isCompact_Icc.image ((hΦi_sm i).continuous.comp (continuous_id.prodMk continuous_const))
    exact (hcore_cpt.union (harm_cpt true)).union (harm_cpt false)
  have hLp_props : ∀ i, ∀ w ∈ L_p i,
      (0.43 : ℝ) ≤ F w ∧ F w ≤ 1 ∧ |r_sm w - a i| ≤ d_canc ∧
      (∀ t : ℝ, 0 ≤ t → F (Φ_i i t w) ≤ 1 ∧ Φ_i i t w ∈ U_big_i i) ∧
      Tendsto (fun t => Φ_i i t w) atTop (𝓝 (p i)) := by
    intro i w hw
    have hcore_flow : ∀ s ∈ Set.Icc (-Real.sqrt (η_p0 i)) (Real.sqrt (η_p0 i)),
        (∀ t ≥ 0, Φ_i i t ((φ_p i).symm (mkEuc5 s 0 0 0 0)) =
          (φ_p i).symm (mkEuc5 (Real.exp (-2 * t) * s) 0 0 0 0) ∧
          F (Φ_i i t ((φ_p i).symm (mkEuc5 s 0 0 0 0))) ≤ 1 ∧
          Φ_i i t ((φ_p i).symm (mkEuc5 s 0 0 0 0)) ∈ U_big_i i) ∧
        Tendsto (fun t => Φ_i i t ((φ_p i).symm (mkEuc5 s 0 0 0 0))) atTop (𝓝 (p i)) := fun s hs => by
      have hcb_s : ∀ t ≥ 0, (WithLp.toLp 2 fun j : Fin 5 =>
          if j.1 < 1 then Real.exp (-2 * t) * (mkEuc5 s 0 0 0 0) j else Real.exp (2 * t) * (mkEuc5 s 0 0 0 0) j : Euc5)
          ∈ Metric.closedBall (0 : Euc5) (R_p i) := fun t ht => by
        have hEq : (WithLp.toLp 2 fun j : Fin 5 =>
            if j.1 < 1 then Real.exp (-2 * t) * (mkEuc5 s 0 0 0 0) j else Real.exp (2 * t) * (mkEuc5 s 0 0 0 0) j : Euc5) =
            mkEuc5 (Real.exp (-2 * t) * s) 0 0 0 0 := by apply euc5_ext <;> simp
        rw [hEq]
        have hexp : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hexp_nn : 0 ≤ Real.exp (-2 * t) := (Real.exp_pos _).le
        exact hcore_cb i (Real.exp (-2 * t) * s) ⟨by nlinarith [hs.1, Real.sqrt_nonneg (η_p0 i)],
          by nlinarith [hs.2, Real.sqrt_nonneg (η_p0 i)]⟩
      have hfl : ∀ t ≥ 0, Φ_i i t ((φ_p i).symm (mkEuc5 s 0 0 0 0)) =
          (φ_p i).symm (mkEuc5 (Real.exp (-2 * t) * s) 0 0 0 0) ∧
          F (Φ_i i t ((φ_p i).symm (mkEuc5 s 0 0 0 0))) ≤ 1 ∧
          Φ_i i t ((φ_p i).symm (mkEuc5 s 0 0 0 0)) ∈ U_big_i i := fun t ht => by
        have h := flow_morseGrad2_chart_5d (hYi_eq i) (hΦi_0 i) (hΦi_add i) (hΦi_sm i).continuous (hΦi_curv i)
          (hRp_pos i) (hφp_ma i) (hcb_Rp i) (hφp_Ubig i) (hφp_X i) le_rfl ht
          (fun u hu => hcb_s u hu.1) t ⟨ht, le_rfl⟩
        have hEq : (WithLp.toLp 2 fun j : Fin 5 =>
            if j.1 < 1 then Real.exp (-2 * t) * (mkEuc5 s 0 0 0 0) j else Real.exp (2 * t) * (mkEuc5 s 0 0 0 0) j : Euc5) =
            mkEuc5 (Real.exp (-2 * t) * s) 0 0 0 0 := by apply euc5_ext <;> simp
        rw [hEq] at h
        refine ⟨h.1, ?_, h.2⟩
        rw [h.1, hφp_F i _ (by rw [← hEq]; exact hcb_s t ht), hp_F i]
        unfold morseQuad; simp only [Finset.sum_filter, Fin.sum_univ_five, mkEuc5_zero, mkEuc5_one,
          mkEuc5_two, mkEuc5_three, mkEuc5_four]; norm_num; nlinarith [sq_nonneg (Real.exp (-2 * t) * s)]
      refine ⟨hfl, ?_⟩
      have hcont0 : ContinuousAt (φ_p i).symm 0 :=
        (φ_p i).continuousOn_symm.continuousAt ((φ_p i).open_target.mem_nhds (hcb_Rp i (Metric.mem_closedBall_self (hRp_pos i).le)))
      have hlim_z : Tendsto (fun t : ℝ => mkEuc5 (Real.exp (-2 * t) * s) 0 0 0 0) atTop (𝓝 0) := by
        have h0 : Tendsto (fun t : ℝ => Real.exp (-2 * t) * s) atTop (𝓝 0) := by
          have h1 : Tendsto (fun t : ℝ => -2 * t) atTop atBot :=
            Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id
          simpa using (Real.tendsto_exp_atBot.comp h1).mul_const s
        have hmk0 : mkEuc5 0 0 0 0 0 = (0 : Euc5) := by apply euc5_ext <;> simp
        exact hmk0 ▸ hmk_cont.continuousAt.tendsto.comp h0
      exact (hp_zero i ▸ hcont0.tendsto.comp hlim_z).congr'
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (hfl t ht).1.symm)
    rcases hw with (⟨_, ⟨s, hs, rfl⟩, rfl⟩ | ⟨t₀, ht₀, rfl⟩) | ⟨t₀, ht₀, rfl⟩
    · have hcb := hcore_cb i s hs
      have hFs : F ((φ_p i).symm (mkEuc5 s 0 0 0 0)) = 1 - s ^ 2 := by
        rw [hφp_F i _ hcb, hp_F i]; unfold morseQuad; simp only [Finset.sum_filter, Fin.sum_univ_five,
          mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]; norm_num; ring
      have hs2 : s ^ 2 ≤ η_p0 i := by have := Real.sq_sqrt (hηp0_pos i).le; nlinarith [hs.1, hs.2]
      have hcf := hcore_flow s hs
      exact ⟨by linarith [hηp0_02 i], by linarith [sq_nonneg s],
        by dsimp [d_canc]; have h := abs_le.mp (hφp_box i _ hcb).2.2; exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩,
        fun t ht => ⟨(hcf.1 t ht).2.1, (hcf.1 t ht).2.2⟩, hcf.2⟩
    · have h1 := (hTpb i true).2.2 t₀ ht₀
      have hcf := hcore_flow (Real.sqrt (η_p0 i)) ⟨by linarith [Real.sqrt_nonneg (η_p0 i)], le_rfl⟩
      refine ⟨h1.1, by linarith [hηp0_pos i, h1.2.1], h1.2.2.1, fun t ht => ?_, ?_⟩
      · rw [hΦi_add]
        by_cases hle : t + t₀ ≤ 0
        · have h2 := (hTpb i true).2.2 (t + t₀) ⟨by linarith [ht₀.1], hle⟩
          exact ⟨by linarith [hηp0_pos i, h2.2.1], h2.2.2.2⟩
        · push Not at hle
          exact ⟨(hcf.1 (t + t₀) hle.le).2.1, (hcf.1 (t + t₀) hle.le).2.2⟩
      · exact (hcf.2.comp (tendsto_atTop_add_const_right atTop t₀ tendsto_id)).congr fun t => (hΦi_add i t t₀ _).symm
    · have h1 := (hTpb i false).2.2 t₀ ht₀
      have hcf := hcore_flow (-Real.sqrt (η_p0 i)) ⟨le_rfl, by linarith [Real.sqrt_nonneg (η_p0 i)]⟩
      refine ⟨h1.1, by linarith [hηp0_pos i, h1.2.1], h1.2.2.1, fun t ht => ?_, ?_⟩
      · rw [hΦi_add]
        by_cases hle : t + t₀ ≤ 0
        · have h2 := (hTpb i false).2.2 (t + t₀) ⟨by linarith [ht₀.1], hle⟩
          exact ⟨by linarith [hηp0_pos i, h2.2.1], h2.2.2.2⟩
        · push Not at hle
          exact ⟨(hcf.1 (t + t₀) hle.le).2.1, (hcf.1 (t + t₀) hle.le).2.2⟩
      · exact (hcf.2.comp (tendsto_atTop_add_const_right atTop t₀ tendsto_id)).congr fun t => (hΦi_add i t t₀ _).symm
  have hLp_lf : LocallyFinite L_p :=
    w2_swarm_locallyFinite_of_radial_bound hr_sm ha_fin fun i w hw => (hLp_props i w hw).2.2.1
  have hLp_pw : Pairwise (Disjoint on L_p) := fun i j hij => Set.disjoint_left.mpr fun w hwi hwj => by
    have hi := hLp_props i w hwi
    have hj := hLp_props j w hwj
    have hstay_j : ∀ t : ℝ, 0 ≤ t → Φ_i i t w ∈ U_big_i j := fun t ht => by
      have hFlo : (0.35 : ℝ) ≤ F (Φ_i i t w) := le_trans (show (0.35 : ℝ) ≤ F w by linarith [hi.1]) (by simpa [hΦi_0] using hΦi_mono_F i w ht)
      have hFhi : F (Φ_i i t w) ≤ 2.65 := le_trans (hi.2.2.2.1 t ht).1 (by norm_num)
      have hrad : r_sm (Φ_i i t w) ≤ a j + d_canc + 2 * R_old + 6 := by
        have h1 := (abs_le.mp (hΦi_spread i w t)).2
        have h2 := (abs_le.mp hj.2.2.1).2
        linarith
      exact hSlab_sub_Ubig j ⟨hFlo, hFhi, hrad⟩
    have hag := w2_swarm_flow_agrees_ray_5d (hUbig_open i) (hUbig_open j) (hYi_eq i) (hYi_eq j)
      (hΦi_0 i) (hΦi_0 j) (hΦi_sm i) (hΦi_curv i) (hΦi_curv j) (fun t ht => (hi.2.2.2.1 t ht).2) hstay_j
    have hlim_j : Tendsto (fun t => Φ_i i t w) atTop (𝓝 (p j)) :=
      hj.2.2.2.2.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (hag t ht).symm)
    exact hij (hp_inj (tendsto_nhds_unique hi.2.2.2.2 hlim_j))
  let U_p : ι → Set M := fun i =>
    U_big_i i ∩ {x : M | (0.425 : ℝ) < F x ∧ F x < 1.05 ∧ |r_sm x - a i| < d_canc + 1} ∩ K_avoidᶜ
  have hUp_open : ∀ i, IsOpen (U_p i) := fun i =>
    ((hUbig_open i).inter
      ((isOpen_lt continuous_const hF.continuous).inter
        ((isOpen_lt hF.continuous continuous_const).inter
          (isOpen_lt (hr_sm.sub continuous_const).abs continuous_const)))).inter hKavoid_cl.isOpen_compl
  have hLp_sub_Up : ∀ i, L_p i ⊆ U_p i := fun i w hw => by
    have h := hLp_props i w hw
    refine ⟨⟨by simpa [hΦi_0] using (h.2.2.2.1 0 le_rfl).2,
      by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1]⟩,
      fun hK => by
        obtain ⟨I, hIo, hIci, hcurv⟩ := w2_swarm_flow_ray_X_5d
          (hUbig_open i) (hYi_eq i) (hΦi_sm i) (hΦi_curv i)
          (fun t ht => (h.2.2.2.1 t ht).2)
        exact (hKavoid_p i).2 _ I hIo hIci hcurv (by rwa [hΦi_0]) h.2.2.2.2⟩
  obtain ⟨Ω_p, hΩp_open, hLp_Ωp, hΩp_Up, hΩp_pw⟩ :=
    w2_swarm_disjoint_open_nhds_of_compact_lf hLp_cpt hLp_pw hLp_lf hUp_open hLp_sub_Up
  have hp_in_Lp : ∀ i, p i ∈ L_p i := fun i => Or.inl (Or.inl ⟨0, ⟨0, ⟨by linarith [Real.sqrt_nonneg (η_p0 i)],
    Real.sqrt_nonneg (η_p0 i)⟩, by apply euc5_ext <;> simp⟩, hp_zero i⟩)
  have hΩp_uniq_crit : ∀ i, ∀ w ∈ Ω_p i, IsCriticalPt 5 F w → w = p i := fun i w hw hc => by
    by_cases hexp : ∃ j, w = p j
    · rcases hexp with ⟨j, rfl⟩
      by_contra hne
      have hj : j ≠ i := fun h => hne (h ▸ rfl)
      exact Set.disjoint_left.mp (hΩp_pw hj) (hLp_Ωp j (hp_in_Lp j)) hw
    · by_cases hexq : ∃ j, w = q j
      · rcases hexq with ⟨j, rfl⟩; linarith [(hq_F j).1, (hΩp_Up i hw).1.2.2.1]
      · push Not at hexp hexq; linarith [hother_crit w hc hexp hexq, (hΩp_Up i hw).1.2.2.1]
  -- Build per-`i` invariant tube `(T_p i, ρ_p i)` via `w2_swarm_exists_invariant_tube_bump_idx1_5d`!
  have htube_p : ∀ i : ι, ∃ (η_p : ℝ) (T_p : Set M) (ρ_p : M → ℝ),
      0 < η_p ∧ η_p < 0.02 ∧ IsCompact T_p ∧ p i ∈ T_p ∧
      T_p ⊆ Ω_p i ∧ T_p ⊆ {w : M | (0.45 : ℝ) ≤ F w ∧ F w ≤ 1 + 2 * η_p} ∧
      (∀ w ∈ T_p, IsCriticalPt 5 F w → w = p i) ∧
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ ρ_p ∧
      (∀ w, ρ_p w ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ w ∉ T_p, ρ_p w = 0) ∧
      (ρ_p =ᶠ[𝓝 (p i)] fun _ => 1) ∧
      (∀ w ∈ T_p, F w ∈ Set.Ioo (0.46 : ℝ) (1 + η_p) → X.lieDeriv ρ_p w = 0) := by
    intro i
    have hcont0 : ContinuousAt (φ_p i).symm 0 :=
      (φ_p i).continuousOn_symm.continuousAt ((φ_p i).open_target.mem_nhds (hcb_Rp i (Metric.mem_closedBall_self (hRp_pos i).le)))
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp
      (hcont0.preimage_mem_nhds ((hΩp_open i).mem_nhds (by rw [hp_zero i]; exact hLp_Ωp i (hp_in_Lp i))))
    let r_mp : ℝ := min (R_p i) (r₁ / 2)
    have hrmp_pos : 0 < r_mp := lt_min (hRp_pos i) (half_pos hr₁_pos)
    have hrmp_le_Rp : r_mp ≤ R_p i := min_le_left _ _
    have hball_Ωp : (φ_p i).symm '' Metric.closedBall (0 : Euc5) r_mp ⊆ Ω_p i := by
      rintro _ ⟨z, hz, rfl⟩
      exact hr₁_sub (Metric.mem_ball.mpr (by
        have h1 : dist z 0 ≤ r_mp := Metric.mem_closedBall.mp hz
        have h2 : r_mp ≤ r₁ / 2 := min_le_right _ _
        linarith))
    let η_p : ℝ := min (η_p0 i) (r_mp ^ 2 / 32)
    have hηp_pos : 0 < η_p := lt_min (hηp0_pos i) (by positivity)
    have hηp_le0 : η_p ≤ η_p0 i := min_le_left _ _
    have hηp_sm : 4 * η_p < r_mp ^ 2 / 4 := by have : η_p ≤ r_mp ^ 2 / 32 := min_le_right _ _; nlinarith
    have hηp_02 : η_p < 0.02 := lt_of_le_of_lt hηp_le0 (hηp0_02 i)
    let Ω_reg : Set M := Ω_p i \ {p i}
    have hΩreg_open : IsOpen Ω_reg := (hΩp_open i).sdiff isClosed_singleton
    have hΩreg_eq : ∀ x ∈ Ω_reg, (Y_i i).toFun x = X.toFun x := fun x hx => hYi_eq i x (hΩp_Up i hx.1).1.1
    have hΩreg_pos : ∀ x ∈ Ω_reg, 0 < X.lieDeriv F x := fun x hx =>
      (hX_pos x).mpr fun hc => hx.2 (hΩp_uniq_crit i x hx.1 hc)
    have hS_down : ∀ b : Bool, ∃ T < 0,
        F (Φ_i i T ((φ_p i).symm (mkEuc5 (if b then Real.sqrt η_p else -Real.sqrt η_p) 0 0 0 0))) = 0.45 ∧
        ∀ t ∈ Set.Icc T 0,
          Φ_i i t ((φ_p i).symm (mkEuc5 (if b then Real.sqrt η_p else -Real.sqrt η_p) 0 0 0 0)) ∈ Ω_reg := by
      intro b
      set s_sm : ℝ := if b then Real.sqrt η_p else -Real.sqrt η_p
      set s_bg : ℝ := if b then Real.sqrt (η_p0 i) else -Real.sqrt (η_p0 i)
      set z_sm : Euc5 := mkEuc5 s_sm 0 0 0 0
      set z_bg : Euc5 := mkEuc5 s_bg 0 0 0 0
      have hr_pos : 0 < Real.sqrt (η_p0 i) / Real.sqrt η_p :=
        div_pos (Real.sqrt_pos.mpr (hηp0_pos i)) (Real.sqrt_pos.mpr hηp_pos)
      have hr_ge1 : 1 ≤ Real.sqrt (η_p0 i) / Real.sqrt η_p :=
        (one_le_div (Real.sqrt_pos.mpr hηp_pos)).mpr (Real.sqrt_le_sqrt hηp_le0)
      let t_lk : ℝ := -(1 / 2) * Real.log (Real.sqrt (η_p0 i) / Real.sqrt η_p)
      have htlk_le : t_lk ≤ 0 := by
        have hlog : 0 ≤ Real.log (Real.sqrt (η_p0 i) / Real.sqrt η_p) := Real.log_nonneg hr_ge1
        dsimp [t_lk]; linarith
      have hexp_lk : Real.exp (-2 * t_lk) = Real.sqrt (η_p0 i) / Real.sqrt η_p := by
        have h : -2 * t_lk = Real.log (Real.sqrt (η_p0 i) / Real.sqrt η_p) := by dsimp [t_lk]; ring
        rw [h, Real.exp_log hr_pos]
      have hstay_lk : ∀ t ∈ Set.Icc t_lk 0,
          (WithLp.toLp 2 fun j : Fin 5 =>
            if j.1 < 1 then Real.exp (-2 * t) * z_sm j else Real.exp (2 * t) * z_sm j : Euc5)
            ∈ Metric.closedBall (0 : Euc5) (R_p i) := fun t ht => by
        have hEq : (WithLp.toLp 2 fun j : Fin 5 =>
            if j.1 < 1 then Real.exp (-2 * t) * z_sm j else Real.exp (2 * t) * z_sm j : Euc5) =
            mkEuc5 (Real.exp (-2 * t) * s_sm) 0 0 0 0 := by apply euc5_ext <;> simp [z_sm]
        rw [hEq]
        have hexp_hi : Real.exp (-2 * t) ≤ Real.sqrt (η_p0 i) / Real.sqrt η_p := by
          rw [← hexp_lk]; exact Real.exp_le_exp.mpr (by linarith [ht.1])
        have hprod : Real.exp (-2 * t) * Real.sqrt η_p ≤ Real.sqrt (η_p0 i) := by
          have := mul_le_mul_of_nonneg_right hexp_hi (Real.sqrt_nonneg η_p)
          rwa [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hηp_pos).ne'] at this
        have hexp_nn : 0 ≤ Real.exp (-2 * t) := (Real.exp_pos _).le
        exact hcore_cb i (Real.exp (-2 * t) * s_sm) (by
          dsimp [s_sm]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, mul_neg]
            exact ⟨by linarith, by nlinarith [Real.sqrt_nonneg η_p, Real.sqrt_nonneg (η_p0 i)]⟩
          · simp only [↓reduceIte]
            exact ⟨by nlinarith [Real.sqrt_nonneg η_p, Real.sqrt_nonneg (η_p0 i)], hprod⟩)
      have hfl_lk := flow_morseGrad2_chart_5d (hYi_eq i) (hΦi_0 i) (hΦi_add i) (hΦi_sm i).continuous (hΦi_curv i)
        (hRp_pos i) (hφp_ma i) (hcb_Rp i) (hφp_Ubig i) (hφp_X i) htlk_le le_rfl hstay_lk
      have hreach_bg : Φ_i i t_lk ((φ_p i).symm z_sm) = (φ_p i).symm z_bg := by
        have h1 := (hfl_lk t_lk ⟨le_rfl, htlk_le⟩).1
        have hEq : (WithLp.toLp 2 fun j : Fin 5 =>
            if j.1 < 1 then Real.exp (-2 * t_lk) * z_sm j else Real.exp (2 * t_lk) * z_sm j : Euc5) = z_bg := by
          rw [hexp_lk]
          apply euc5_ext <;> simp [z_sm, z_bg, s_sm, s_bg]
          all_goals cases b <;> simp [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hηp_pos).ne']
        rwa [hEq] at h1
      let T_tot : ℝ := T_p_b i b + t_lk
      have hTtot_neg : T_tot < 0 := by linarith [(hTpb i b).1, htlk_le]
      have hF_tot : F (Φ_i i T_tot ((φ_p i).symm z_sm)) = 0.43 := by
        dsimp [T_tot]; rw [← hΦi_add, hreach_bg]; exact (hTpb i b).2.1
      have hF_0 : F (Φ_i i 0 ((φ_p i).symm z_sm)) = 1 - η_p := by
        rw [hΦi_0, hφp_F i _ (by
          have h := hstay_lk 0 ⟨htlk_le, le_rfl⟩
          have hEq : (WithLp.toLp 2 fun j : Fin 5 =>
              if j.1 < 1 then Real.exp (-2 * 0) * z_sm j else Real.exp (2 * 0) * z_sm j : Euc5) = z_sm := by
            apply euc5_ext <;> simp [z_sm]
          rwa [hEq] at h), hp_F i]
        unfold morseQuad; simp only [Finset.sum_filter, Fin.sum_univ_five, z_sm, s_sm,
          mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
        cases b <;> simp [Real.sq_sqrt hηp_pos.le] <;> ring
      have hcont_t : Continuous (fun t => F (Φ_i i t ((φ_p i).symm z_sm))) :=
        hF.continuous.comp ((hΦi_sm i).continuous.comp (continuous_id.prodMk continuous_const))
      obtain ⟨T_hit, hThit_Icc, hThit_eq⟩ := intermediate_value_Icc hTtot_neg.le hcont_t.continuousOn
        (show (0.45 : ℝ) ∈ Set.Icc (F (Φ_i i T_tot ((φ_p i).symm z_sm))) (F (Φ_i i 0 ((φ_p i).symm z_sm))) from ⟨by linarith [hF_tot], by linarith [hF_0, hηp_02]⟩)
      change F (Φ_i i T_hit ((φ_p i).symm z_sm)) = 0.45 at hThit_eq
      have hThit_neg : T_hit < 0 := lt_of_le_of_ne hThit_Icc.2 fun h0 => by
        rw [h0] at hThit_eq; linarith [hF_0, hηp_02]
      refine ⟨T_hit, hThit_neg, hThit_eq, fun t ht => ?_⟩
      have hFt_lt1 : F (Φ_i i t ((φ_p i).symm z_sm)) < 1 := by
        have hm := hΦi_mono_F i ((φ_p i).symm z_sm) ht.2
        linarith [hF_0, hηp_pos]
      have hne_p : Φ_i i t ((φ_p i).symm z_sm) ≠ p i := fun hEq => by rw [hEq, hp_F i] at hFt_lt1; linarith
      refine ⟨hLp_Ωp i ?_, hne_p⟩
      by_cases hge : t_lk ≤ t
      · have h1 := (hfl_lk t ⟨hge, ht.2⟩).1
        have hEq : (WithLp.toLp 2 fun j : Fin 5 =>
            if j.1 < 1 then Real.exp (-2 * t) * z_sm j else Real.exp (2 * t) * z_sm j : Euc5) =
            mkEuc5 (Real.exp (-2 * t) * s_sm) 0 0 0 0 := by apply euc5_ext <;> simp [z_sm]
        rw [hEq] at h1
        rw [h1]
        have hexp_hi : Real.exp (-2 * t) ≤ Real.sqrt (η_p0 i) / Real.sqrt η_p := by
          rw [← hexp_lk]; exact Real.exp_le_exp.mpr (by linarith)
        have hprod : Real.exp (-2 * t) * Real.sqrt η_p ≤ Real.sqrt (η_p0 i) := by
          have := mul_le_mul_of_nonneg_right hexp_hi (Real.sqrt_nonneg η_p)
          rwa [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hηp_pos).ne'] at this
        have hexp_nn : 0 ≤ Real.exp (-2 * t) := (Real.exp_pos _).le
        exact Or.inl (Or.inl ⟨_, ⟨Real.exp (-2 * t) * s_sm, by
          dsimp [s_sm]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, mul_neg]
            exact ⟨by linarith, by nlinarith [Real.sqrt_nonneg η_p, Real.sqrt_nonneg (η_p0 i)]⟩
          · simp only [↓reduceIte]
            exact ⟨by nlinarith [Real.sqrt_nonneg η_p, Real.sqrt_nonneg (η_p0 i)], hprod⟩, rfl⟩, rfl⟩)
      · push Not at hge
        have hsub : Φ_i i t ((φ_p i).symm z_sm) = Φ_i i (t - t_lk) ((φ_p i).symm z_bg) := by
          rw [← hreach_bg, hΦi_add]; congr 1; ring
        rw [hsub]
        have ht_arm : t - t_lk ∈ Set.Icc (T_p_b i b) 0 := ⟨by linarith [hThit_Icc.1, ht.1], by linarith⟩
        cases b
        · exact Or.inr ⟨t - t_lk, ht_arm, rfl⟩
        · exact Or.inl (Or.inr ⟨t - t_lk, ht_arm, rfl⟩)
    have hp_src : p i ∈ (φ_p i).source := by
      rw [← hp_zero i]; exact (φ_p i).map_target (hcb_Rp i (Metric.mem_closedBall_self (hRp_pos i).le))
    have hp_0 : φ_p i (p i) = 0 := by
      rw [← hp_zero i]; exact (φ_p i).right_inv (hcb_Rp i (Metric.mem_closedBall_self (hRp_pos i).le))
    obtain ⟨T_p, ρ_p, hTp_cpt, hp_Tp, hTp_sub, hTp_F, hTp_crit, hρp_sm, hρp_mem, hρp_van, hρp_one, hρp_inv⟩ :=
      w2_swarm_exists_invariant_tube_bump_idx1_5d hF hX_nn hX_pos (hp_crit i) (hφp_ma i) hp_src hp_0
        hrmp_pos ((Metric.closedBall_subset_closedBall hrmp_le_Rp).trans (hcb_Rp i))
        (fun z hz => hφp_F i z (Metric.closedBall_subset_closedBall hrmp_le_Rp hz))
        (fun z hz => hφp_X i z (Metric.closedBall_subset_closedBall hrmp_le_Rp hz))
        (a := 0.46) (a_ext := 0.45) (η := η_p) (by norm_num) hηp_pos hηp_sm
        (by rw [hp_F i]; linarith) (hΦi_0 i) (hΦi_add i) (hΦi_sm i) (hΦi_curv i) (hΦi_mono_F i)
        hΩreg_open hΩreg_eq hΩreg_pos hS_down
    have hTp_Ωp : T_p ⊆ Ω_p i := hTp_sub.trans (Set.union_subset Set.sdiff_subset
      ((Set.image_mono (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (half_le_self hrmp_pos.le)))).trans hball_Ωp))
    rw [hp_F i] at hTp_F hρp_inv
    exact ⟨η_p, T_p, ρ_p, hηp_pos, hηp_02, hTp_cpt, hp_Tp, hTp_Ωp, hTp_F, hTp_crit,
      hρp_sm, hρp_mem, hρp_van, hρp_one, hρp_inv⟩
  choose η_p T_p ρ_p hηp_pos hηp_02 hTp_cpt hp_Tp hTp_Ωp hTp_F hTp_crit
    hρp_sm hρp_mem hρp_van hρp_one hρp_inv using htube_p
  have hTp_pw : Pairwise (Disjoint on T_p) := fun i j hij => (hΩp_pw hij).mono (hTp_Ωp i) (hTp_Ωp j)
  have hTp_lf : LocallyFinite T_p := w2_swarm_locallyFinite_of_radial_bound hr_sm ha_fin fun i w hw =>
    (hΩp_Up i (hTp_Ωp i hw)).1.2.2.2.le
  obtain ⟨F₁, hF₁_sm, hF₁_morse, hF₁_out, hF₁_p, hF₁_evp, hF₁_crit, hF₁_evother, hF₁_nn, hF₁_pos, hF₁_outIoo⟩ :=
    w2_swarm_simultaneous_height_shift_5d hF hMorse X hX_nn hX_pos p hp_crit
      (fun _ => (0.46 : ℝ)) (fun i => 1 + η_p i) lp
      (fun i => by rw [hp_F i]; exact ⟨by norm_num, by linarith [hηp_pos i]⟩)
      (fun i => ⟨by linarith [(hlp_rng i).1], by linarith [(hlp_rng i).2, hηp_pos i]⟩)
      T_p hTp_cpt hp_Tp hTp_pw hTp_lf hTp_crit ρ_p hρp_sm hρp_mem hρp_van hρp_one hρp_inv
  have hF₁_Tp_bd : ∀ i, ∀ w ∈ T_p i, (0.45 : ℝ) ≤ F₁ w ∧ F₁ w ≤ 1.05 := fun i => by
    have hF₁_ev_out : ∀ w ∈ T_p i, w ∉ T_p i → F₁ w = F w := fun _ _ h => h.elim ‹_›
    -- Restrict to the single tube `T_p i` using `w2_swarm_compact_tube_height_bounds` on the per-tube function
    -- matching `F₁` on `T_p i` and `F` outside `T_p i`!
    have hT_other_cl : IsClosed (⋃ (j : {j : ι // j ≠ i}), T_p j.1) :=
      (hTp_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun j => (hTp_cpt j.1).isClosed
    let g_i : M → ℝ := fun w => if w ∈ Ω_p i then F₁ w else F w
    have hgi_ev_Ω : ∀ w ∈ Ω_p i, g_i =ᶠ[𝓝 w] F₁ := fun w hw =>
      Filter.eventually_of_mem ((hΩp_open i).mem_nhds hw) fun z hz => ite_eq_left hz
    have hgi_out : ∀ w ∉ T_p i, g_i w = F w := fun w hw => by
      dsimp only [g_i]; split_ifs with hΩ
      · exact hF₁_out w fun j hj => by
          by_cases hji : j = i
          · exact hw (hji ▸ hj)
          · exact Set.disjoint_left.mp (hΩp_pw hji) (hTp_Ωp j hj) hΩ
      · rfl
    have hgi_ev_out : ∀ w ∉ T_p i, g_i =ᶠ[𝓝 w] F := fun w hw =>
      Filter.eventually_of_mem ((hTp_cpt i).isClosed.isOpen_compl.mem_nhds hw) fun z hz => hgi_out z hz
    have hgi_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g_i := fun w => by
      by_cases hT : w ∈ T_p i
      · exact (hF₁_sm w).congr_of_eventuallyEq (hgi_ev_Ω w (hTp_Ωp i hT))
      · exact (hF w).congr_of_eventuallyEq (hgi_ev_out w hT)
    have hgi_nn : ∀ w, 0 ≤ X.lieDeriv g_i w := fun w => by
      by_cases hT : w ∈ T_p i
      · unfold SmoothVectorField.lieDeriv; rw [mfderivReal_congr_of_eventuallyEq (hgi_ev_Ω w (hTp_Ωp i hT))]; exact hF₁_nn w
      · unfold SmoothVectorField.lieDeriv; rw [mfderivReal_congr_of_eventuallyEq (hgi_ev_out w hT)]; exact hX_nn w
    have hbd := w2_swarm_compact_tube_height_bounds hF.continuous hgi_sm hgi_nn (hTp_cpt i)
      (a_lo := 0.45) (b_hi := 1.05)
      (fun w hw => ⟨(hTp_F i hw).1, by linarith [(hTp_F i hw).2, hηp_02 i]⟩)
      hgi_out (some (p i))
      (fun p' hp' => by
        injection hp' with hEq; subst hEq
        rw [show g_i (p i) = F₁ (p i) from ite_eq_left (hTp_Ωp i (hp_Tp i)), hF₁_p i]
        exact ⟨by linarith [(hlp_rng i).1], by linarith [(hlp_rng i).2]⟩)
      (fun w hw hne => by
        unfold SmoothVectorField.lieDeriv; rw [mfderivReal_congr_of_eventuallyEq (hgi_ev_Ω w (hTp_Ωp i hw))]
        exact (hF₁_pos w).mpr fun hc => hne (p i) rfl (hTp_crit i w hw ((hF₁_crit w).mp hc)))
    intro w hw
    simpa only [g_i, ite_eq_left (hTp_Ωp i hw)] using hbd w hw
  have hF₁_lo : ∀ x, F x ≤ 0.45 → F₁ x = F x := fun x hx =>
    hF₁_outIoo x fun i _ hIoo => by linarith [hIoo.1]
  have hF₁_hi : ∀ x, 1.05 ≤ F x → F₁ x = F x := fun x hx =>
    hF₁_out x fun i hi => by linarith [(hTp_F i hi).2, hηp_02 i]
  refine ⟨F₁, T_p, hF₁_sm, hF₁_morse, fun x => ?_, hF₁_nn, hF₁_pos, hF₁_crit, hF₁_p, hF₁_evp, hF₁_evother,
    hTp_cpt, hTp_lf, fun i w hw => ⟨(hTp_F i hw).1, by linarith [(hTp_F i hw).2, hηp_02 i]⟩,
    fun i => Set.disjoint_left.mpr fun w hw hK => (hΩp_Up i (hTp_Ωp i hw)).2 hK,
    hF₁_out, hF₁_lo, hF₁_hi, fun x hlo hhi => ?_⟩
  · by_cases hex : ∃ i, x ∈ T_p i
    · rcases hex with ⟨i, hi⟩; have h := hF₁_Tp_bd i x hi; exact ⟨by linarith, by linarith⟩
    · push Not at hex; rw [hF₁_out x hex]; exact hF_bounds x
  · constructor
    · by_contra hlt; push Not at hlt; rw [hF₁_lo x hlt.le] at hlo; linarith
    · by_contra hgt; push Not at hgt; rw [hF₁_hi x hgt.le] at hhi; linarith

set_option maxHeartbeats 1600000 in
/-- **Step B (`w2_swarm_stepB_lower_q_5d`)**: Simultaneously lowers every index-2 critical point
`q i` from `F₁ (q i) = F (q i) ∈ (2.35, 2.49)` to `lq i ∈ (aq i, b_b i)` strictly above
`lp i < aeq i < aq i < lq i < 0.99`, keeping `X` identically unchanged and preserving `F₁` near
every `p j`, every other critical point, `K_avoid`, and `{F ≤ 0.45} ∪ {2.50 ≤ F}`! -/
private lemma w2_swarm_stepB_lower_q_5d
    {M ι : Type*} [MetricSpace M] [SecondCountableTopology M] [LocallyCompactSpace M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F F₁ r_sm : M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hF₁ : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F₁)
    (hF₁_morse : IsMorse 5 F₁)
    (hr_sm : Continuous r_sm)
    (hF₁_bounds : ∀ x : M, -(1 / 2 : ℝ) < F₁ x ∧ F₁ x < 11 / 2)
    {X : SmoothVectorField 5 M}
    (hX_nn : ∀ x : M, 0 ≤ X.lieDeriv F x)
    (hX_pos : ∀ x : M, 0 < X.lieDeriv F x ↔ ¬ IsCriticalPt 5 F x)
    (hX_nn₁ : ∀ x : M, 0 ≤ X.lieDeriv F₁ x)
    (hX_pos₁ : ∀ x : M, 0 < X.lieDeriv F₁ x ↔ ¬ IsCriticalPt 5 F₁ x)
    (hF₁_crit : ∀ x : M, IsCriticalPt 5 F₁ x ↔ IsCriticalPt 5 F x)
    (hF₁_lo : ∀ x : M, F x ≤ (0.45 : ℝ) → F₁ x = F x)
    (hF₁_hi : ∀ x : M, (1.05 : ℝ) ≤ F x → F₁ x = F x)
    {R_old : ℝ} (hR_old : 0 ≤ R_old)
    (p q : ι → M)
    (hq_inj : Function.Injective q)
    (_hp_crit : ∀ i, IsCriticalPt 5 F (p i))
    (hq_crit : ∀ i, IsCriticalPt 5 F (q i))
    (hq_F : ∀ i, F (q i) ∈ Set.Ioo (2.35 : ℝ) (2.49 : ℝ))
    (ha_fin : ∀ s : ℝ, {i : ι | r_sm (p i) ≤ s}.Finite)
    {D_q : ℝ} (_hDq_nn : 0 ≤ D_q)
    (φ_p φ_q : ι → OpenPartialHomeomorph M Euc5)
    (hφp_ma : ∀ i, φ_p i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hφq_ma : ∀ i, φ_q i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (R_p R_q : ι → ℝ) (hRp_pos : ∀ i, 0 < R_p i) (hRq_pos : ∀ i, 0 < R_q i)
    (hcb_Rp : ∀ i, Metric.closedBall (0 : Euc5) (R_p i) ⊆ (φ_p i).target)
    (hcb_Rq : ∀ i, Metric.closedBall (0 : Euc5) (R_q i) ⊆ (φ_q i).target)
    (hp_zero : ∀ i, (φ_p i).symm 0 = p i) (hq_zero : ∀ i, (φ_q i).symm 0 = q i)
    (hφp_F : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (R_p i), F ((φ_p i).symm y) = F (p i) + morseQuad 1 5 y)
    (hφp_X : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (R_p i), chartVec (φ_p i) X.toFun y = morseGrad2 1 y)
    (hφq_F : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (R_q i), F ((φ_q i).symm y) = F (q i) + morseQuad 2 5 y)
    (hφq_X : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (R_q i), chartVec (φ_q i) X.toFun y = morseGrad2 2 y)
    (v : ι → Euc4) (hv_norm : ∀ i, ‖v i‖ = 1)
    (d_arc r_0 δ_arc : ι → ℝ)
    (hd_pos : ∀ i, 0 < d_arc i) (hd_lt : ∀ i, (11 / 5 : ℝ) * d_arc i ≤ R_p i)
    (hr0_pos : ∀ i, 0 < r_0 i) (hr0_lt : ∀ i, 4 * r_0 i < R_q i)
    (hδarc_pos : ∀ i, 0 < δ_arc i)
    (hφp_box : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (R_p i),
      (0.45 : ℝ) < F ((φ_p i).symm y) ∧ F ((φ_p i).symm y) < 1.55 ∧ |r_sm ((φ_p i).symm y) - r_sm (p i)| ≤ D_q + 1 / 2)
    (hφq_box : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (R_q i),
      (2.30 : ℝ) < F ((φ_q i).symm y) ∧ F ((φ_q i).symm y) < 2.50 ∧ |r_sm ((φ_q i).symm y) - r_sm (p i)| ≤ D_q + 1 / 2)
    (Y_i : ι → SmoothVectorField 5 M) (U_big_i : ι → Set M) (Φ_i : ι → ℝ → M → M)
    (hUbig_open : ∀ i, IsOpen (U_big_i i))
    (hSlab_sub_Ubig : ∀ i,
      {x : M | (0.35 : ℝ) ≤ F x ∧ F x ≤ 2.65 ∧ r_sm x ≤ r_sm (p i) + (D_q + R_old + 1) + 2 * R_old + 6} ⊆ U_big_i i)
    (hYi_eq : ∀ i, ∀ x ∈ U_big_i i, (Y_i i).toFun x = X.toFun x)
    (hYi_smul : ∀ i, ∃ η : M → ℝ, ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ η ∧
      (∀ x, η x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x, (Y_i i).toFun x = η x • X.toFun x))
    (hΦi_0 : ∀ i x, Φ_i i 0 x = x)
    (hΦi_add : ∀ i s t x, Φ_i i s (Φ_i i t x) = Φ_i i (s + t) x)
    (hΦi_sm : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry (Φ_i i)))
    (hΦi_curv : ∀ i x, (Y_i i).IsIntegralCurve (fun t => Φ_i i t x) Set.univ)
    (_hΦi_mono_F : ∀ i x, Monotone (fun t => F (Φ_i i t x)))
    (hΦi_spread : ∀ i x t, |r_sm (Φ_i i t x) - r_sm x| ≤ R_old)
    (harc_Φ : ∀ i, ∀ s ∈ Set.Ioo (-(δ_arc i)) (δ_arc i), ∃ τ_s > 0,
      Φ_i i τ_s ((φ_p i).symm (w2TradeCrossVec (d_arc i) (v i) s)) =
        (φ_q i).symm (mkEuc5 (-(r_0 i) * Real.sin s) (r_0 i * Real.cos s) 0 0 0) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) τ_s,
        (0.40 : ℝ) ≤ F (Φ_i i t ((φ_p i).symm (w2TradeCrossVec (d_arc i) (v i) s))) ∧
        F (Φ_i i t ((φ_p i).symm (w2TradeCrossVec (d_arc i) (v i) s))) ≤ 2.55 ∧
        ¬ IsCriticalPt 5 F (Φ_i i t ((φ_p i).symm (w2TradeCrossVec (d_arc i) (v i) s))) ∧
        Φ_i i t ((φ_p i).symm (w2TradeCrossVec (d_arc i) (v i) s)) ∈ U_big_i i)
    (hcirc_Φ : ∀ i, ∀ θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), ∃ T_esc > 0,
      F (Φ_i i (-T_esc) ((φ_q i).symm (mkEuc5 (-(r_0 i) * Real.sin θ) (r_0 i * Real.cos θ) 0 0 0))) = (0.40 : ℝ) ∧
      ∀ t ∈ Set.Icc (-T_esc) (0 : ℝ),
        (0.40 : ℝ) ≤ F (Φ_i i t ((φ_q i).symm (mkEuc5 (-(r_0 i) * Real.sin θ) (r_0 i * Real.cos θ) 0 0 0))) ∧
        F (Φ_i i t ((φ_q i).symm (mkEuc5 (-(r_0 i) * Real.sin θ) (r_0 i * Real.cos θ) 0 0 0))) ≤ 2.55 ∧
        ¬ IsCriticalPt 5 F (Φ_i i t ((φ_q i).symm (mkEuc5 (-(r_0 i) * Real.sin θ) (r_0 i * Real.cos θ) 0 0 0))) ∧
        Φ_i i t ((φ_q i).symm (mkEuc5 (-(r_0 i) * Real.sin θ) (r_0 i * Real.cos θ) 0 0 0)) ∈ U_big_i i)
    {K_avoid : Set M} (hKavoid_cl : IsClosed K_avoid)
    (hKavoid_disj : ∀ i, Disjoint K_avoid ((φ_q i).symm '' Metric.closedBall (0 : Euc5) (R_q i)) ∧
      ∀ (α : ℝ → M) (I : Set ℝ), IsOpen I → Set.Ici (0 : ℝ) ⊆ I → X.IsIntegralCurve α I →
        α 0 ∈ K_avoid → ¬ Tendsto α atTop (𝓝 (q i)))
    (lp aeq aq lq : ι → ℝ)
    (hF₁_p : ∀ i, F₁ (p i) = lp i)
    (hhts : ∀ i, (0.55 : ℝ) < lp i ∧ lp i < aeq i ∧ aeq i < aq i ∧ aq i < lq i ∧ lq i < 0.99) :
    ∃ (F₂ : M → ℝ) (T_q : ι → Set M),
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F₂ ∧
      IsMorse 5 F₂ ∧
      (∀ x, -(1 / 2 : ℝ) < F₂ x ∧ F₂ x < 11 / 2) ∧
      (∀ x, 0 ≤ X.lieDeriv F₂ x) ∧
      (∀ x, 0 < X.lieDeriv F₂ x ↔ ¬ IsCriticalPt 5 F₂ x) ∧
      (∀ x, IsCriticalPt 5 F₂ x ↔ IsCriticalPt 5 F₁ x) ∧
      (∀ i, F₂ (q i) = lq i) ∧
      (∀ i, F₂ =ᶠ[𝓝 (q i)] fun w => F w + (lq i - F (q i))) ∧
      (∀ x, IsCriticalPt 5 F₁ x → (∀ i, x ≠ q i) → F₂ =ᶠ[𝓝 x] F₁) ∧
      (∀ i, IsCompact (T_q i)) ∧
      LocallyFinite T_q ∧
      (∀ i, Disjoint (T_q i) K_avoid) ∧
      (∀ x, (∀ i, x ∉ T_q i) → F₂ x = F₁ x) ∧
      (∀ x, F x ≤ (0.45 : ℝ) → F₂ x = F x) ∧
      (∀ x, (2.50 : ℝ) ≤ F x → F₂ x = F x) ∧
      (∀ x, (0.48 : ℝ) ≤ F₂ x → F₂ x ≤ 1.00 → (0.45 : ℝ) ≤ F x ∧ F x ≤ 2.50) := by
  classical
  let a : ι → ℝ := fun i => r_sm (p i)
  let d_canc : ℝ := D_q + R_old + 1
  have hΦi_mono_F₁ : ∀ i x, Monotone (fun t => F₁ (Φ_i i t x)) := fun i x => by
    rcases hYi_smul i with ⟨η, _, hηr, hYs⟩
    exact monotone_of_deriv_nonneg
      (fun t => ((hΦi_curv i x).hasDerivAt_comp isOpen_univ hF₁ (Set.mem_univ t)).differentiableAt)
      (fun t => by
        rw [((hΦi_curv i x).hasDerivAt_comp isOpen_univ hF₁ (Set.mem_univ t)).deriv]
        unfold SmoothVectorField.lieDeriv; rw [hYs, map_smul, smul_eq_mul]
        exact mul_nonneg (hηr _).1 (hX_nn₁ _))
  have hφp_Ubig : ∀ i, (φ_p i).symm '' Metric.closedBall (0 : Euc5) (R_p i) ⊆ U_big_i i := by
    intro i
    rintro _ ⟨y, hy, rfl⟩
    have hb := hφp_box i y hy
    exact hSlab_sub_Ubig i ⟨by linarith, by linarith, by linarith [(abs_le.mp hb.2.2).2]⟩
  have hφq_Ubig : ∀ i, (φ_q i).symm '' Metric.closedBall (0 : Euc5) (R_q i) ⊆ U_big_i i := by
    intro i
    rintro _ ⟨y, hy, rfl⟩
    have hb := hφq_box i y hy
    exact hSlab_sub_Ubig i ⟨by linarith, by linarith, by linarith [(abs_le.mp hb.2.2).2]⟩
  have hF₁_on_φq : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (R_q i),
      F₁ ((φ_q i).symm y) = F ((φ_q i).symm y) := fun i y hy =>
    hF₁_hi _ (by linarith [(hφq_box i y hy).1])
  have hF₁_q : ∀ i, F₁ (q i) = F (q i) := fun i => hF₁_hi _ (by linarith [(hq_F i).1])
  -- Angle-shifted parametrization `z_q i θ := (φ_q i).symm (mkEuc5 (-r_0 i * sin θ) (r_0 i * cos θ) 0 0 0)`:
  let z_q_vec : ι → ℝ → Euc5 := fun i θ => mkEuc5 (-(r_0 i) * Real.sin θ) (r_0 i * Real.cos θ) 0 0 0
  let z_q : ι → ℝ → M := fun i θ => (φ_q i).symm (z_q_vec i θ)
  have hzq_cb : ∀ i θ, z_q_vec i θ ∈ Metric.closedBall (0 : Euc5) (R_q i) := fun i θ => by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖z_q_vec i θ‖ ^ 2 = (r_0 i) ^ 2 := by
      rw [norm_sq_euc5]; simp only [z_q_vec, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
      have hsc := congrArg (fun x : ℝ => (r_0 i) ^ 2 * x) (Real.sin_sq_add_cos_sq θ); nlinarith
    nlinarith [norm_nonneg (z_q_vec i θ), hr0_pos i, hr0_lt i]
  have hzq_cont : ∀ i, Continuous (z_q_vec i) := fun i =>
    ((WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv).continuous.comp
      (continuous_pi fun j => by fin_cases j <;> continuity)
  -- Smooth hitting time `τ_aeq i` for `F₁ = aeq i` along `Φ_i i`, defined on every `z_q i θ` (`θ : ℝ`)!
  have hτ_aeq_ex : ∀ i : ι, ∃ (G_aeq : Set M) (τ_aeq : M → ℝ),
      IsOpen G_aeq ∧ ContMDiffOn (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ τ_aeq G_aeq ∧
      (∀ x ∈ G_aeq, F₁ (Φ_i i (τ_aeq x) x) = aeq i ∧ 0 < (Y_i i).lieDeriv F₁ (Φ_i i (τ_aeq x) x)) ∧
      (∀ θ : ℝ, z_q i θ ∈ G_aeq ∧ τ_aeq (z_q i θ) < 0 ∧
        ∀ t ∈ Set.Icc (τ_aeq (z_q i θ)) 0,
          aeq i ≤ F₁ (Φ_i i t (z_q i θ)) ∧ F₁ (Φ_i i t (z_q i θ)) ≤ F (q i) ∧
          (0.40 : ℝ) ≤ F (Φ_i i t (z_q i θ)) ∧ F (Φ_i i t (z_q i θ)) ≤ 2.55 ∧
          |r_sm (Φ_i i t (z_q i θ)) - a i| ≤ d_canc ∧
          Φ_i i t (z_q i θ) ∈ U_big_i i ∧
          ¬ IsCriticalPt 5 F₁ (Φ_i i t (z_q i θ))) := by
    intro i
    obtain ⟨hG_open, τ, hτ_sm, hτ_hit, hτ_uniq, _⟩ :=
      w2_swarm_regular_hit_time_smooth_5d (Y_i i) (Φ_i i) (hΦi_0 i) (hΦi_add i) (hΦi_sm i) (hΦi_curv i)
        F₁ hF₁ (hΦi_mono_F₁ i) (aeq i)
    refine ⟨_, τ, hG_open, hτ_sm, hτ_hit, fun θ => ?_⟩
    -- Reduce `θ` modulo `2π` to `θ' ∈ [0, 2π)`!
    let k : ℤ := ⌊θ / (2 * Real.pi)⌋
    let θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hθ'_Ico : θ' ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
      have h1 := Int.floor_le (θ / (2 * Real.pi))
      have h2 := Int.lt_floor_add_one (θ / (2 * Real.pi))
      have h1' := (le_div_iff₀ h2pi_pos).mp h1
      have h2' := (div_lt_iff₀ h2pi_pos).mp h2
      dsimp [θ', k]; exact ⟨by linarith, by linarith⟩
    have hzq_eq : z_q i θ = z_q i θ' := by
      change (φ_q i).symm (z_q_vec i θ) = (φ_q i).symm (z_q_vec i θ')
      apply congrArg (φ_q i).symm
      apply euc5_ext <;> simp [z_q_vec]
      · have : θ = θ' + (k : ℝ) * (2 * Real.pi) := by dsimp [θ']; ring
        rw [this, Real.sin_add_int_mul_two_pi]; simp
      · have : θ = θ' + (k : ℝ) * (2 * Real.pi) := by dsimp [θ']; ring
        rw [this, Real.cos_add_int_mul_two_pi]; simp
    rw [hzq_eq]
    have hF_zq : F (z_q i θ') = F (q i) - (r_0 i) ^ 2 := by
      rw [hφq_F i _ (hzq_cb i θ')]; unfold morseQuad
      simp only [Finset.sum_filter, Fin.sum_univ_five, z_q_vec,
        mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
      norm_num
      have hsc := congrArg (fun x : ℝ => (r_0 i) ^ 2 * x) (Real.sin_sq_add_cos_sq θ'); nlinarith
    have hF₁_zq : F₁ (z_q i θ') = F (z_q i θ') := hF₁_on_φq i _ (hzq_cb i θ')
    have hF₁_zq_gt : aeq i < F₁ (z_q i θ') := by
      have hbox := (hφq_box i _ (hzq_cb i θ')).1
      change (2.30 : ℝ) < F (z_q i θ') at hbox
      linarith [(hhts i).2.2.1, (hhts i).2.2.2.1, (hhts i).2.2.2.2]
    have hrad_zq : |r_sm (z_q i θ') - a i| ≤ D_q + 1 / 2 := (hφq_box i _ (hzq_cb i θ')).2.2
    have hcont_F₁ : Continuous (fun t => F₁ (Φ_i i t (z_q i θ'))) :=
      hF₁.continuous.comp ((hΦi_sm i).continuous.comp (continuous_id.prodMk continuous_const))
    -- Find `T_hit < 0` with `F₁ (Φ_i i T_hit (z_q i θ')) = aeq i` and clean segment `[T_hit, 0]`:
    have hex_seg : ∃ T_hit < 0, F₁ (Φ_i i T_hit (z_q i θ')) = aeq i ∧
        ∀ t ∈ Set.Icc T_hit 0,
          (0.40 : ℝ) ≤ F (Φ_i i t (z_q i θ')) ∧ F (Φ_i i t (z_q i θ')) ≤ 2.55 ∧
          Φ_i i t (z_q i θ') ∈ U_big_i i ∧ ¬ IsCriticalPt 5 F (Φ_i i t (z_q i θ')) := by
      by_cases hθ0 : θ' = 0
      · -- `θ' = 0`: follows crossing arc backward from `z_q i 0` to `w2TradeCrossVec (d_arc i) (v i) 0` and then to `p i`!
        rw [hθ0] at hF_zq hF₁_zq hF₁_zq_gt hrad_zq hcont_F₁ ⊢
        obtain ⟨τ₀, hτ₀_pos, hτ₀_eq, hτ₀_seg⟩ := harc_Φ i 0 ⟨by linarith [hδarc_pos i], hδarc_pos i⟩
        set z_p0 : Euc5 := w2TradeCrossVec (d_arc i) (v i) 0
        have hzp0_0 : z_p0 0 = 0 := insertCoord_apply_same (0 : Fin 5) _ _
        have hzp0_norm : ‖z_p0‖ = d_arc i := by
          have hh := swarm_cross_vec_norm_sq (d_arc i) (v i) (hv_norm i) 0
          change ‖z_p0‖ ^ 2 = d_arc i ^ 2 + 2 * (0 : ℝ) ^ 2 at hh
          nlinarith [norm_nonneg z_p0, hd_pos i]
        have hstay_neg : ∀ u ≤ 0,
            (WithLp.toLp 2 fun j : Fin 5 =>
              if j.1 < 1 then Real.exp (-2 * u) * z_p0 j else Real.exp (2 * u) * z_p0 j : Euc5)
              ∈ Metric.closedBall (0 : Euc5) (R_p i) := fun u hu => by
          rw [Metric.mem_closedBall, dist_zero_right]
          have hEq : (WithLp.toLp 2 fun j : Fin 5 =>
              if j.1 < 1 then Real.exp (-2 * u) * z_p0 j else Real.exp (2 * u) * z_p0 j : Euc5) =
              Real.exp (2 * u) • z_p0 := by
            ext j; by_cases hj : j = 0
            · subst hj; simp [hzp0_0]
            · have hgt : ¬ j.1 < 1 := by omega
              simp [hgt]
          rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hzp0_norm]
          have hexp : Real.exp (2 * u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          nlinarith [hd_lt i, hd_pos i]
        have hfl_neg : ∀ u ≤ 0, Φ_i i u ((φ_p i).symm z_p0) = (φ_p i).symm (Real.exp (2 * u) • z_p0) ∧
            Φ_i i u ((φ_p i).symm z_p0) ∈ U_big_i i := fun u hu => by
          have h := flow_morseGrad2_chart_5d (hYi_eq i) (hΦi_0 i) (hΦi_add i) (hΦi_sm i).continuous (hΦi_curv i)
            (hRp_pos i) (hφp_ma i) (hcb_Rp i) (hφp_Ubig i) (hφp_X i) hu le_rfl
            (fun s hs => hstay_neg s hs.2) u ⟨le_rfl, hu⟩
          have hEq : (WithLp.toLp 2 fun j : Fin 5 =>
              if j.1 < 1 then Real.exp (-2 * u) * z_p0 j else Real.exp (2 * u) * z_p0 j : Euc5) =
              Real.exp (2 * u) • z_p0 := by
            ext j; by_cases hj : j = 0
            · subst hj; simp [hzp0_0]
            · have hgt : ¬ j.1 < 1 := by omega
              simp [hgt]
          rwa [hEq] at h
        have hlim_p : Tendsto (fun s : ℝ => Φ_i i (-s) ((φ_p i).symm z_p0)) atTop (𝓝 (p i)) := by
          have hcont0 : ContinuousAt (φ_p i).symm 0 :=
            (φ_p i).continuousOn_symm.continuousAt ((φ_p i).open_target.mem_nhds (hcb_Rp i (Metric.mem_closedBall_self (hRp_pos i).le)))
          have h0 : Tendsto (fun s : ℝ => Real.exp (2 * (-s)) • z_p0) atTop (𝓝 (0 : Euc5)) := by
            have h1 : Tendsto (fun s : ℝ => 2 * (-s)) atTop atBot :=
              Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id |>.congr fun s => by dsimp [id]; ring
            simpa using (Real.tendsto_exp_atBot.comp h1).smul_const z_p0
          exact (hp_zero i ▸ hcont0.tendsto.comp h0).congr'
            ((eventually_ge_atTop (0 : ℝ)).mono fun s hs => (hfl_neg (-s) (by linarith)).1.symm)
        have hlim_F₁ : Tendsto (fun s : ℝ => F₁ (Φ_i i (-s) ((φ_p i).symm z_p0))) atTop (𝓝 (lp i)) :=
          hF₁_p i ▸ hF₁.continuous.continuousAt.tendsto.comp hlim_p
        obtain ⟨S_big, hS_all⟩ := Filter.eventually_atTop.mp (hlim_F₁.eventually (isOpen_Iio.mem_nhds (hhts i).2.1))
        let S₀ : ℝ := max S_big 1
        have hS₀_pos : 0 < S₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        have hF₁_S₀ : F₁ (Φ_i i (-S₀ - τ₀) (z_q i 0)) < aeq i := by
          have hEq : Φ_i i (-S₀ - τ₀) (z_q i 0) = Φ_i i (-S₀) ((φ_p i).symm z_p0) := by
            change Φ_i i (-S₀ - τ₀) ((φ_q i).symm (mkEuc5 (-(r_0 i) * Real.sin 0) (r_0 i * Real.cos 0) 0 0 0)) = _
            rw [← hτ₀_eq, hΦi_add]; congr 1; ring
          rw [hEq]; exact hS_all S₀ (le_max_left _ _)
        obtain ⟨T_hit, hThit_Icc, hThit_eq⟩ := intermediate_value_Icc (show -S₀ - τ₀ ≤ 0 by linarith) hcont_F₁.continuousOn
          (show aeq i ∈ Set.Icc (F₁ (Φ_i i (-S₀ - τ₀) (z_q i 0))) (F₁ (Φ_i i 0 (z_q i 0))) from
            ⟨hF₁_S₀.le, by rw [hΦi_0]; exact hF₁_zq_gt.le⟩)
        have hThit_neg : T_hit < 0 := lt_of_le_of_ne hThit_Icc.2 fun h0 => by
          rw [h0] at hThit_eq; change F₁ (Φ_i i 0 _) = _ at hThit_eq; rw [hΦi_0] at hThit_eq; linarith
        refine ⟨T_hit, hThit_neg, hThit_eq, fun t ht => ?_⟩
        by_cases hge : -τ₀ ≤ t
        · have hEq : Φ_i i t (z_q i 0) = Φ_i i (t + τ₀) ((φ_p i).symm z_p0) := by
            change Φ_i i t ((φ_q i).symm (mkEuc5 (-(r_0 i) * Real.sin 0) (r_0 i * Real.cos 0) 0 0 0)) = _
            rw [← hτ₀_eq, hΦi_add]
          rw [hEq]
          have hs := hτ₀_seg (t + τ₀) ⟨by linarith, by linarith [ht.2]⟩
          exact ⟨hs.1, hs.2.1, hs.2.2.2, hs.2.2.1⟩
        · push Not at hge
          have hEq : Φ_i i t (z_q i 0) = Φ_i i (t + τ₀) ((φ_p i).symm z_p0) := by
            change Φ_i i t ((φ_q i).symm (mkEuc5 (-(r_0 i) * Real.sin 0) (r_0 i * Real.cos 0) 0 0 0)) = _
            rw [← hτ₀_eq, hΦi_add]
          rw [hEq]
          have hfn := hfl_neg (t + τ₀) (by linarith)
          set y_t : Euc5 := Real.exp (2 * (t + τ₀)) • z_p0
          have hy_ball : y_t ∈ Metric.ball (0 : Euc5) (R_p i) := by
            rw [Metric.mem_ball, dist_zero_right]
            dsimp only [y_t]
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hzp0_norm]
            have : Real.exp (2 * (t + τ₀)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            nlinarith [hd_lt i, hd_pos i]
          have hcb : y_t ∈ Metric.closedBall (0 : Euc5) (R_p i) := Metric.ball_subset_closedBall hy_ball
          have hbx := hφp_box i y_t hcb
          refine ⟨by rw [hfn.1]; linarith [hbx.1], by rw [hfn.1]; linarith [hbx.2.1], hfn.2, ?_⟩
          rw [hfn.1]
          have hne0 : y_t ≠ 0 := by
            intro h0; have := congrArg norm h0
            dsimp only [y_t] at this
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hzp0_norm, norm_zero] at this
            exact (mul_pos (Real.exp_pos _) (hd_pos i)).ne' this
          have hchart := X.lieDeriv_chart hF (hφp_ma i) (hcb_Rp i hcb)
          have hev : (F ∘ (φ_p i).symm) =ᶠ[𝓝 y_t] fun u => F (p i) + morseQuad 1 5 u :=
            Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy_ball) fun u hu =>
              hφp_F i u (Metric.ball_subset_closedBall hu)
          rw [hev.fderiv_eq, fderiv_const_add, hφp_X i y_t hcb, fderiv_morseQuad_morseGrad2] at hchart
          exact (hX_pos _).mp (by rw [hchart]; positivity)
      · -- `θ' ∈ (0, 2π)`: uses `hcirc_Φ`!
        have hθ'_Ioo : θ' ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := ⟨lt_of_le_of_ne hθ'_Ico.1 (Ne.symm hθ0), hθ'_Ico.2⟩
        obtain ⟨T_esc, hTesc_pos, hTesc_F, hTesc_seg⟩ := hcirc_Φ i θ' hθ'_Ioo
        have hF₁_esc : F₁ (Φ_i i (-T_esc) (z_q i θ')) = 0.40 := by
          rw [hF₁_lo _ (by linarith [hTesc_F]), hTesc_F]
        obtain ⟨T_hit, hThit_Icc, hThit_eq⟩ := intermediate_value_Icc (show -T_esc ≤ 0 by linarith) hcont_F₁.continuousOn
          (show aeq i ∈ Set.Icc (F₁ (Φ_i i (-T_esc) (z_q i θ'))) (F₁ (Φ_i i 0 (z_q i θ'))) from
            ⟨by linarith [hF₁_esc, (hhts i).1, (hhts i).2.1], by rw [hΦi_0]; exact hF₁_zq_gt.le⟩)
        have hThit_neg : T_hit < 0 := lt_of_le_of_ne hThit_Icc.2 fun h0 => by
          rw [h0] at hThit_eq; change F₁ (Φ_i i 0 _) = _ at hThit_eq; rw [hΦi_0] at hThit_eq; linarith
        refine ⟨T_hit, hThit_neg, hThit_eq, fun t ht => ?_⟩
        have hs := hTesc_seg t ⟨le_trans hThit_Icc.1 ht.1, ht.2⟩
        exact ⟨hs.1, hs.2.1, hs.2.2.2, hs.2.2.1⟩
    obtain ⟨T_hit, hThit_neg, hThit_eq, hThit_seg⟩ := hex_seg
    have hhit_pos : 0 < (Y_i i).lieDeriv F₁ (Φ_i i T_hit (z_q i θ')) := by
      have hs := hThit_seg T_hit ⟨le_rfl, hThit_neg.le⟩
      unfold SmoothVectorField.lieDeriv; rw [hYi_eq i _ hs.2.2.1]
      exact (hX_pos₁ _).mpr fun hc => hs.2.2.2 ((hF₁_crit _).mp hc)
    have hmemG : z_q i θ' ∈ {x : M | ∃ t : ℝ, F₁ (Φ_i i t x) = aeq i ∧ 0 < (Y_i i).lieDeriv F₁ (Φ_i i t x)} :=
      ⟨T_hit, hThit_eq, hhit_pos⟩
    have hτ_eq : T_hit = τ (z_q i θ') := hτ_uniq (z_q i θ') hmemG T_hit hThit_eq
    refine ⟨hmemG, hτ_eq ▸ hThit_neg, fun t ht => ?_⟩
    rw [← hτ_eq] at ht
    have hs := hThit_seg t ht
    have hrad_t : |r_sm (Φ_i i t (z_q i θ')) - a i| ≤ d_canc := by
      have h1 := abs_le.mp (hΦi_spread i (z_q i θ') t); have h2 := abs_le.mp hrad_zq
      rw [abs_le]; dsimp [d_canc]; exact ⟨by linarith, by linarith⟩
    exact ⟨by rw [← hThit_eq]; exact hΦi_mono_F₁ i _ ht.1,
      le_trans (by simpa [hΦi_0, hF₁_zq, hF_zq] using hΦi_mono_F₁ i _ ht.2) (by nlinarith [hr0_pos i]),
      hs.1, hs.2.1, hrad_t, hs.2.2.1, fun hc => hs.2.2.2 ((hF₁_crit _).mp hc)⟩
  choose G_aeq τ_aeq hGaeq_open hτaeq_sm hτaeq_hit hτaeq_zq using hτ_aeq_ex
  -- Forward-flow law inside `closedBall 0 (r_0 i)` on the descending 2-disk `{y 2 = y 3 = y 4 = 0}`:
  let D_q_z : ι → Set Euc5 := fun i =>
    {z ∈ Metric.closedBall (0 : Euc5) (r_0 i) | z 2 = 0 ∧ z 3 = 0 ∧ z 4 = 0}
  have hDq_cb : ∀ i, D_q_z i ⊆ Metric.closedBall (0 : Euc5) (R_q i) := fun i z hz =>
    Metric.closedBall_subset_closedBall (by linarith [hr0_pos i, hr0_lt i]) hz.1
  have hDq_cpt : ∀ i, IsCompact (D_q_z i) := fun i =>
    (isCompact_closedBall (0 : Euc5) (r_0 i)).of_isClosed_subset
      (Metric.isClosed_closedBall.inter
        ((isClosed_eq (EuclideanSpace.proj (2 : Fin 5)).continuous continuous_const).inter
          ((isClosed_eq (EuclideanSpace.proj (3 : Fin 5)).continuous continuous_const).inter
            (isClosed_eq (EuclideanSpace.proj (4 : Fin 5)).continuous continuous_const))))
      (fun _ hz => hz.1)
  have hDq_fl_pos : ∀ i, ∀ z ∈ D_q_z i, ∀ u ≥ 0,
      Φ_i i u ((φ_q i).symm z) = (φ_q i).symm (Real.exp (-2 * u) • z) ∧
      Real.exp (-2 * u) • z ∈ D_q_z i ∧
      Φ_i i u ((φ_q i).symm z) ∈ U_big_i i := fun i z hz u hu => by
    have hstay : ∀ s ∈ Set.Icc (0 : ℝ) u,
        (WithLp.toLp 2 fun j : Fin 5 =>
          if j.1 < 2 then Real.exp (-2 * s) * z j else Real.exp (2 * s) * z j : Euc5)
          ∈ Metric.closedBall (0 : Euc5) (R_q i) := fun s hs => by
      have hEq : (WithLp.toLp 2 fun j : Fin 5 =>
          if j.1 < 2 then Real.exp (-2 * s) * z j else Real.exp (2 * s) * z j : Euc5) =
          Real.exp (-2 * s) • z := by
        ext j; fin_cases j <;> simp [hz.2.1, hz.2.2.1, hz.2.2.2]
      rw [hEq, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      have hle1 : Real.exp (-2 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
      have hzn : ‖z‖ ≤ r_0 i := by simpa [Metric.mem_closedBall, dist_zero_right] using hz.1
      nlinarith [norm_nonneg z, hr0_pos i, hr0_lt i]
    have hfl := flow_morseGrad2_chart_5d (hYi_eq i) (hΦi_0 i) (hΦi_add i) (hΦi_sm i).continuous (hΦi_curv i)
      (hRq_pos i) (hφq_ma i) (hcb_Rq i) (hφq_Ubig i) (hφq_X i) le_rfl hu hstay u ⟨hu, le_rfl⟩
    have hEq : (WithLp.toLp 2 fun j : Fin 5 =>
        if j.1 < 2 then Real.exp (-2 * u) * z j else Real.exp (2 * u) * z j : Euc5) =
        Real.exp (-2 * u) • z := by
      ext j; fin_cases j <;> simp [hz.2.1, hz.2.2.1, hz.2.2.2]
    rw [hEq] at hfl
    have hmemD : Real.exp (-2 * u) • z ∈ D_q_z i := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hle1 : Real.exp (-2 * u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hzn : ‖z‖ ≤ r_0 i := by simpa [Metric.mem_closedBall, dist_zero_right] using hz.1
        nlinarith [norm_nonneg z]
      · simp [hz.2.1]
      · simp [hz.2.2.1]
      · simp [hz.2.2.2]
    exact ⟨hfl.1, hmemD, hfl.2⟩
  -- Compact 2D skeleton `L_q i := L_q_core i ∪ L_q_skirt i`:
  let L_q_core : ι → Set M := fun i => (φ_q i).symm '' D_q_z i
  let L_q_skirt : ι → Set M := fun i =>
    (fun p : ℝ × ℝ => Φ_i i (p.2 * τ_aeq i (z_q i p.1)) (z_q i p.1)) ''
      (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) 1)
  let L_q : ι → Set M := fun i => L_q_core i ∪ L_q_skirt i
  have hLq_cpt : ∀ i, IsCompact (L_q i) := fun i => by
    have hc1 : IsCompact (L_q_core i) :=
      (hDq_cpt i).image_of_continuousOn ((φ_q i).continuousOn_symm.mono ((hDq_cb i).trans (hcb_Rq i)))
    have hzq_M_cont : Continuous (z_q i) :=
      ((φ_q i).continuousOn_symm.comp_continuous (hzq_cont i) fun θ => hcb_Rq i (hzq_cb i θ))
    have hτ_cont : Continuous (fun θ : ℝ => τ_aeq i (z_q i θ)) :=
      (hτaeq_sm i).continuousOn.comp_continuous hzq_M_cont fun θ => (hτaeq_zq i θ).1
    have hmap_cont : Continuous (fun p : ℝ × ℝ => Φ_i i (p.2 * τ_aeq i (z_q i p.1)) (z_q i p.1)) :=
      (hΦi_sm i).continuous.comp
        ((continuous_snd.mul (hτ_cont.comp continuous_fst)).prodMk (hzq_M_cont.comp continuous_fst))
    exact hc1.union ((isCompact_Icc.prod isCompact_Icc).image hmap_cont)
  have hq_in_Lq : ∀ i, q i ∈ L_q i := fun i => Or.inl ⟨0,
    ⟨Metric.mem_closedBall_self (hr0_pos i).le, by simp, by simp, by simp⟩, hq_zero i⟩
  have hLq_rad : ∀ i, ∀ w ∈ L_q i, |r_sm w - a i| ≤ d_canc := by
    intro i w hw
    rcases hw with ⟨z, hz, rfl⟩ | ⟨⟨θ, s⟩, ⟨_, hs⟩, rfl⟩
    · have hb := (hφq_box i z (hDq_cb i hz)).2.2
      dsimp [d_canc]; linarith
    · have ht_Icc : s * τ_aeq i (z_q i θ) ∈ Set.Icc (τ_aeq i (z_q i θ)) 0 := by
        have hneg := (hτaeq_zq i θ).2.1
        exact ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩
      exact ((hτaeq_zq i θ).2.2 _ ht_Icc).2.2.2.2.1
  have hLq_lf : LocallyFinite L_q := w2_swarm_locallyFinite_of_radial_bound hr_sm ha_fin hLq_rad
  -- Every `w ∈ L_q i` flows forward under `Φ_i i` inside `U_big_i i ∩ {0.35 ≤ F ≤ 2.65}` to `q i`!
  have hLq_ray : ∀ i, ∀ w ∈ L_q i,
      (∀ u ≥ 0, Φ_i i u w ∈ U_big_i i ∧ (0.35 : ℝ) ≤ F (Φ_i i u w) ∧ F (Φ_i i u w) ≤ 2.65) ∧
      Tendsto (fun u : ℝ => Φ_i i u w) atTop (𝓝 (q i)) := by
    intro i w hw
    have hcore_ray : ∀ z ∈ D_q_z i,
        (∀ u ≥ 0, Φ_i i u ((φ_q i).symm z) ∈ U_big_i i ∧
          (0.35 : ℝ) ≤ F (Φ_i i u ((φ_q i).symm z)) ∧ F (Φ_i i u ((φ_q i).symm z)) ≤ 2.65) ∧
        Tendsto (fun u : ℝ => Φ_i i u ((φ_q i).symm z)) atTop (𝓝 (q i)) := fun z hz => by
      refine ⟨fun u hu => ?_, ?_⟩
      · have hfl := hDq_fl_pos i z hz u hu
        have hbx := hφq_box i _ (hDq_cb i hfl.2.1)
        exact ⟨hfl.2.2, by rw [hfl.1]; linarith [hbx.1], by rw [hfl.1]; linarith [hbx.2.1]⟩
      · have hcont0 : ContinuousAt (φ_q i).symm 0 :=
          (φ_q i).continuousOn_symm.continuousAt ((φ_q i).open_target.mem_nhds
            (hcb_Rq i (Metric.mem_closedBall_self (hRq_pos i).le)))
        have h0 : Tendsto (fun u : ℝ => Real.exp (-2 * u) • z) atTop (𝓝 (0 : Euc5)) := by
          have h1 : Tendsto (fun u : ℝ => -2 * u) atTop atBot :=
            Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id
          simpa using (Real.tendsto_exp_atBot.comp h1).smul_const z
        exact (hq_zero i ▸ hcont0.tendsto.comp h0).congr'
          ((eventually_ge_atTop (0 : ℝ)).mono fun u hu => (hDq_fl_pos i z hz u hu).1.symm)
    rcases hw with ⟨z, hz, rfl⟩ | ⟨⟨θ, s⟩, ⟨_, hs⟩, rfl⟩
    · exact hcore_ray z hz
    · set t₀ : ℝ := s * τ_aeq i (z_q i θ)
      have ht₀_Icc : t₀ ∈ Set.Icc (τ_aeq i (z_q i θ)) 0 := by
        have hneg := (hτaeq_zq i θ).2.1
        exact ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩
      have hzq_D : z_q_vec i θ ∈ D_q_z i := by
        refine ⟨?_, by simp [z_q_vec], by simp [z_q_vec], by simp [z_q_vec]⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have hsq : ‖z_q_vec i θ‖ ^ 2 = (r_0 i) ^ 2 := by
          rw [norm_sq_euc5]; simp only [z_q_vec, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
          have hsc := congrArg (fun x : ℝ => (r_0 i) ^ 2 * x) (Real.sin_sq_add_cos_sq θ); nlinarith
        nlinarith [norm_nonneg (z_q_vec i θ), hr0_pos i]
      have hbase := hcore_ray (z_q_vec i θ) hzq_D
      refine ⟨fun u hu => ?_, ?_⟩
      · rw [hΦi_add]
        by_cases hle0 : u + t₀ ≤ 0
        · have hseg := (hτaeq_zq i θ).2.2 (u + t₀) ⟨by linarith [ht₀_Icc.1], hle0⟩
          exact ⟨hseg.2.2.2.2.2.1, by linarith [hseg.2.2.1], by linarith [hseg.2.2.2.1]⟩
        · exact hbase.1 (u + t₀) (by linarith)
      · have hshift : Tendsto (fun u : ℝ => u + t₀) atTop atTop := tendsto_atTop_add_const_right atTop t₀ tendsto_id
        exact (hbase.2.comp hshift).congr fun u => (hΦi_add i u t₀ (z_q i θ)).symm
  -- `L_q` is pairwise disjoint!
  have hLq_pw : Pairwise (Disjoint on L_q) := by
    intro i j hij
    change Disjoint (L_q i) (L_q j)
    rw [Set.disjoint_left]
    intro w hwi hwj
    have hri := hLq_ray i w hwi
    have hrj := hLq_ray j w hwj
    have hrad_wj : |r_sm w - a j| ≤ d_canc := hLq_rad j w hwj
    have hUij : ∀ u ≥ 0, Φ_i i u w ∈ U_big_i i ∩ U_big_i j := fun u hu => by
      have hi_u := hri.1 u hu
      have hsp := (abs_le.mp (hΦi_spread i w u)).2
      have hwj_le := (abs_le.mp hrad_wj).2
      exact ⟨hi_u.1, hSlab_sub_Ubig j ⟨hi_u.2.1, hi_u.2.2, by linarith⟩⟩
    have hag := w2_swarm_flow_agrees_ray_5d (hUbig_open i) (hUbig_open j) (hYi_eq i) (hYi_eq j)
      (hΦi_0 i) (hΦi_0 j) (hΦi_sm i) (hΦi_curv i) (hΦi_curv j) (fun t ht => (hUij t ht).1) (fun t ht => (hUij t ht).2)
    have hlim_eq : q i = q j := tendsto_nhds_unique hri.2
      (hrj.2.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun u hu => (hag u hu).symm))
    exact hij (hq_inj hlim_eq)
  -- `L_q i` is disjoint from `K_avoid`!
  have hLq_Kavoid : ∀ i, Disjoint (L_q i) K_avoid := fun i => by
    rw [Set.disjoint_left]
    intro w hw hK
    rcases hw with ⟨z, hz, rfl⟩ | hsk
    · exact Set.disjoint_left.mp (hKavoid_disj i).1 hK ⟨z, hDq_cb i hz, rfl⟩
    · have hray := hLq_ray i w (Or.inr hsk)
      obtain ⟨I, hI_open, hI_sub, hI_curv⟩ :=
        w2_swarm_flow_ray_X_5d (hUbig_open i) (hYi_eq i) (hΦi_sm i) (hΦi_curv i)
          (fun u hu => (hray.1 u hu).1)
      exact (hKavoid_disj i).2 (fun u => Φ_i i u w) I hI_open hI_sub hI_curv (by rwa [hΦi_0]) hray.2
  -- Open neighborhood `U_q i` around `L_q i` excluding `K_avoid` and every critical point of `F₁` except `q i`:
  have hphiq_ball_open : ∀ i, IsOpen ((φ_q i).symm '' Metric.ball (0 : Euc5) (R_q i)) := fun i => by
    have hEq : (φ_q i).symm '' Metric.ball (0 : Euc5) (R_q i) =
        (φ_q i).source ∩ (φ_q i) ⁻¹' Metric.ball (0 : Euc5) (R_q i) := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(φ_q i).map_target (hcb_Rq i (Metric.ball_subset_closedBall hy)),
          by simpa [(φ_q i).right_inv (hcb_Rq i (Metric.ball_subset_closedBall hy))] using hy⟩
      · rintro ⟨hx_src, hx_b⟩
        exact ⟨φ_q i x, hx_b, (φ_q i).left_inv hx_src⟩
    rw [hEq]
    exact (φ_q i).continuousOn.isOpen_inter_preimage (φ_q i).open_source Metric.isOpen_ball
  let BadCrit : ι → Set M := fun i =>
    {x : M | X.lieDeriv F₁ x = 0} \ ((φ_q i).symm '' Metric.ball (0 : Euc5) (R_q i))
  have hBadCrit_cl : ∀ i, IsClosed (BadCrit i) := fun i =>
    (isClosed_eq (X.contMDiff_lieDeriv hF₁).continuous continuous_const).sdiff (hphiq_ball_open i)
  let U_q : ι → Set M := fun i =>
    (U_big_i i ∩ {x : M | lp i < F₁ x ∧ F₁ x < 2.50 ∧ |r_sm x - a i| < d_canc + 1}) ∩
      (K_avoidᶜ ∩ (BadCrit i)ᶜ)
  have hUq_open : ∀ i, IsOpen (U_q i) := fun i =>
    ((hUbig_open i).inter ((isOpen_lt continuous_const hF₁.continuous).inter
      ((isOpen_lt hF₁.continuous continuous_const).inter
        (isOpen_lt (continuous_abs.comp (hr_sm.sub continuous_const)) continuous_const)))).inter
      (hKavoid_cl.isOpen_compl.inter (hBadCrit_cl i).isOpen_compl)
  have hLq_sub_Uq : ∀ i, L_q i ⊆ U_q i := fun i w hw => by
    have hrad := hLq_rad i w hw
    have hnotK : w ∉ K_avoid := Set.disjoint_left.mp (hLq_Kavoid i) hw
    rcases hw with ⟨z, hz, rfl⟩ | ⟨⟨θ, s⟩, ⟨_, hs⟩, rfl⟩
    · have hcbz := hDq_cb i hz
      have hbx := hφq_box i z hcbz
      have hF₁z := hF₁_on_φq i z hcbz
      have hball : z ∈ Metric.ball (0 : Euc5) (R_q i) := by
        rw [Metric.mem_ball, dist_zero_right]
        have hzn : ‖z‖ ≤ r_0 i := by simpa [Metric.mem_closedBall, dist_zero_right] using hz.1
        linarith [hr0_pos i, hr0_lt i]
      refine ⟨⟨hφq_Ubig i ⟨z, hcbz, rfl⟩, by rw [hF₁z]; linarith [(hhts i).2.1, (hhts i).2.2.1, (hhts i).2.2.2.1, (hhts i).2.2.2.2, hbx.1],
        by rw [hF₁z]; exact hbx.2.1, by linarith⟩, hnotK, fun hbad => hbad.2 ⟨z, hball, rfl⟩⟩
    · have ht_Icc : s * τ_aeq i (z_q i θ) ∈ Set.Icc (τ_aeq i (z_q i θ)) 0 := by
        have hneg := (hτaeq_zq i θ).2.1
        exact ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩
      have hseg := (hτaeq_zq i θ).2.2 _ ht_Icc
      have hpos := (hX_pos₁ _).mpr hseg.2.2.2.2.2.2
      refine ⟨⟨hseg.2.2.2.2.2.1, by linarith [(hhts i).2.1, hseg.1],
        by linarith [(hq_F i).2, hseg.2.1], by linarith⟩, hnotK, fun hbad => hpos.ne' hbad.1⟩
  obtain ⟨Ω_q, hΩq_open, hLq_Ωq, hΩq_Uq, hΩq_pw⟩ :=
    w2_swarm_disjoint_open_nhds_of_compact_lf hLq_cpt hLq_pw hLq_lf hUq_open hLq_sub_Uq
  -- Unique critical point of `F₁` inside `Ω_q i` is `q i`!
  have hΩq_uniq_crit : ∀ i, ∀ w ∈ Ω_q i, IsCriticalPt 5 F₁ w → w = q i := by
    intro i w hw hc
    have hX0 : X.lieDeriv F₁ w = 0 :=
      le_antisymm (not_lt.mp (by rw [hX_pos₁]; exact not_not.mpr hc)) (hX_nn₁ w)
    have hnot_bad : w ∉ BadCrit i := (hΩq_Uq i hw).2.2
    have hmem_ball : w ∈ (φ_q i).symm '' Metric.ball (0 : Euc5) (R_q i) := by
      by_contra hnb; exact hnot_bad ⟨hX0, hnb⟩
    rcases hmem_ball with ⟨y, hy_ball, rfl⟩
    have hy_cb : y ∈ Metric.closedBall (0 : Euc5) (R_q i) := Metric.ball_subset_closedBall hy_ball
    have hchart := X.lieDeriv_chart hF (hφq_ma i) (hcb_Rq i hy_cb)
    have hev : (F ∘ (φ_q i).symm) =ᶠ[𝓝 y] fun u => F (q i) + morseQuad 2 5 u :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy_ball) fun u hu =>
        hφq_F i u (Metric.ball_subset_closedBall hu)
    rw [hev.fderiv_eq, fderiv_const_add, hφq_X i y hy_cb, fderiv_morseQuad_morseGrad2] at hchart
    have hX0_F : X.lieDeriv F ((φ_q i).symm y) = 0 :=
      le_antisymm (not_lt.mp (by rw [hX_pos]; exact not_not.mpr ((hF₁_crit _).mp hc))) (hX_nn _)
    rw [hX0_F] at hchart
    have hy0 : y = 0 := norm_eq_zero.mp (by nlinarith)
    rw [hy0, hq_zero i]
  -- Build per-`i` invariant tube `(T_q i, ρ_q i)` via `w2_swarm_exists_invariant_tube_bump_5d` (index 2)!
  have htube_q : ∀ i : ι, ∃ (η_q : ℝ) (T_q : Set M) (ρ_q : M → ℝ),
      0 < η_q ∧ F (q i) + 2 * η_q < 2.50 ∧ IsCompact T_q ∧ q i ∈ T_q ∧
      T_q ⊆ Ω_q i ∧ T_q ⊆ {w : M | aeq i ≤ F₁ w ∧ F₁ w ≤ F (q i) + 2 * η_q} ∧
      (∀ w ∈ T_q, IsCriticalPt 5 F₁ w → w = q i) ∧
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ ρ_q ∧
      (∀ w, ρ_q w ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ w ∉ T_q, ρ_q w = 0) ∧
      (ρ_q =ᶠ[𝓝 (q i)] fun _ => 1) ∧
      (∀ w ∈ T_q, F₁ w ∈ Set.Ioo (aq i) (F (q i) + η_q) → X.lieDeriv ρ_q w = 0) := by
    intro i
    have hcont0 : ContinuousAt (φ_q i).symm 0 :=
      (φ_q i).continuousOn_symm.continuousAt ((φ_q i).open_target.mem_nhds
        (hcb_Rq i (Metric.mem_closedBall_self (hRq_pos i).le)))
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp
      (hcont0.preimage_mem_nhds ((hΩq_open i).mem_nhds (by rw [hq_zero i]; exact hLq_Ωq i (hq_in_Lq i))))
    let r_mq : ℝ := min (R_q i) (r₁ / 2)
    have hrmq_pos : 0 < r_mq := lt_min (hRq_pos i) (half_pos hr₁_pos)
    have hrmq_le_Rq : r_mq ≤ R_q i := min_le_left _ _
    have hball_Ωq : (φ_q i).symm '' Metric.closedBall (0 : Euc5) r_mq ⊆ Ω_q i := by
      rintro _ ⟨z, hz, rfl⟩
      exact hr₁_sub (Metric.mem_ball.mpr (by
        have h1 : dist z 0 ≤ r_mq := Metric.mem_closedBall.mp hz
        have h2 : r_mq ≤ r₁ / 2 := min_le_right _ _
        linarith))
    let η_q : ℝ := min (r_mq ^ 2 / 32) (min ((r_0 i) ^ 2 / 2)
      (min ((F (q i) - aq i) / 4) ((2.50 - F (q i)) / 4)))
    have hηq_pos : 0 < η_q :=
      lt_min (div_pos (sq_pos_of_pos hrmq_pos) (by norm_num)) (lt_min (div_pos (sq_pos_of_pos (hr0_pos i)) (by norm_num))
        (lt_min (by linarith [(hq_F i).1, (hhts i).2.2.2.1, (hhts i).2.2.2.2])
          (by linarith [(hq_F i).2])))
    have hηq_sm : 4 * η_q < r_mq ^ 2 / 4 := by
      have : η_q ≤ r_mq ^ 2 / 32 := min_le_left _ _; nlinarith
    have hηq_r0 : η_q < (r_0 i) ^ 2 := by
      have : η_q ≤ (r_0 i) ^ 2 / 2 := (min_le_right _ _).trans (min_le_left _ _); nlinarith [hr0_pos i]
    have hηq_lo : aq i < F (q i) - 2 * η_q := by
      have : η_q ≤ (F (q i) - aq i) / 4 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith [(hq_F i).1, (hhts i).2.2.2.1, (hhts i).2.2.2.2]
    have hηq_hi : F (q i) + 2 * η_q < 2.50 := by
      have : η_q ≤ (2.50 - F (q i)) / 4 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith [(hq_F i).2]
    let Ω_reg : Set M := Ω_q i \ {q i}
    have hΩreg_open : IsOpen Ω_reg := (hΩq_open i).sdiff isClosed_singleton
    have hΩreg_eq : ∀ x ∈ Ω_reg, (Y_i i).toFun x = X.toFun x := fun x hx => hYi_eq i x (hΩq_Uq i hx.1).1.1
    have hΩreg_pos : ∀ x ∈ Ω_reg, 0 < X.lieDeriv F₁ x := fun x hx =>
      (hX_pos₁ x).mpr fun hc => hx.2 (hΩq_uniq_crit i x hx.1 hc)
    have hS_down : ∀ θ : ℝ, ∃ T < 0,
        F₁ (Φ_i i T ((φ_q i).symm (mkEuc5 (Real.sqrt η_q * Real.cos θ) (Real.sqrt η_q * Real.sin θ) 0 0 0))) = aeq i ∧
        ∀ t ∈ Set.Icc T 0,
          Φ_i i t ((φ_q i).symm (mkEuc5 (Real.sqrt η_q * Real.cos θ) (Real.sqrt η_q * Real.sin θ) 0 0 0)) ∈ Ω_reg := by
      intro θ
      set z_sm : Euc5 := mkEuc5 (Real.sqrt η_q * Real.cos θ) (Real.sqrt η_q * Real.sin θ) 0 0 0
      set θ' : ℝ := θ - Real.pi / 2
      have hsq_lt : Real.sqrt η_q < r_0 i := by
        rw [Real.sqrt_lt' (hr0_pos i)]; exact hηq_r0
      have hr_pos : 0 < r_0 i / Real.sqrt η_q := div_pos (hr0_pos i) (Real.sqrt_pos.mpr hηq_pos)
      have hr_gt1 : 1 < r_0 i / Real.sqrt η_q := (one_lt_div (Real.sqrt_pos.mpr hηq_pos)).mpr hsq_lt
      let t_lk : ℝ := -(1 / 2) * Real.log (r_0 i / Real.sqrt η_q)
      have htlk_neg : t_lk < 0 := by
        have hlog : 0 < Real.log (r_0 i / Real.sqrt η_q) := Real.log_pos hr_gt1
        dsimp [t_lk]; linarith
      have hexp_lk : Real.exp (-2 * t_lk) = r_0 i / Real.sqrt η_q := by
        have h : -2 * t_lk = Real.log (r_0 i / Real.sqrt η_q) := by dsimp [t_lk]; ring
        rw [h, Real.exp_log hr_pos]
      have hzsm_norm : ‖z_sm‖ = Real.sqrt η_q := by
        have hsq : ‖z_sm‖ ^ 2 = η_q := by
          rw [norm_sq_euc5]; simp only [z_sm, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
          have hsc := congrArg (fun x : ℝ => (Real.sqrt η_q) ^ 2 * x) (Real.sin_sq_add_cos_sq θ)
          have hsr := Real.sq_sqrt hηq_pos.le
          nlinarith
        nlinarith [norm_nonneg z_sm, Real.sqrt_nonneg η_q, Real.sq_sqrt hηq_pos.le]
      have hstay_lk : ∀ t ∈ Set.Icc t_lk 0,
          (WithLp.toLp 2 fun j : Fin 5 =>
            if j.1 < 2 then Real.exp (-2 * t) * z_sm j else Real.exp (2 * t) * z_sm j : Euc5)
            ∈ Metric.closedBall (0 : Euc5) (R_q i) := fun t ht => by
        have hEq : (WithLp.toLp 2 fun j : Fin 5 =>
            if j.1 < 2 then Real.exp (-2 * t) * z_sm j else Real.exp (2 * t) * z_sm j : Euc5) =
            Real.exp (-2 * t) • z_sm := by
          ext j; fin_cases j <;> simp [z_sm]
        rw [hEq, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), hzsm_norm]
        have hexp_hi : Real.exp (-2 * t) ≤ r_0 i / Real.sqrt η_q := by
          rw [← hexp_lk]; exact Real.exp_le_exp.mpr (by linarith [ht.1])
        have hprod : Real.exp (-2 * t) * Real.sqrt η_q ≤ r_0 i := by
          have := mul_le_mul_of_nonneg_right hexp_hi (Real.sqrt_nonneg η_q)
          rwa [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hηq_pos).ne'] at this
        linarith [hr0_pos i, hr0_lt i]
      have hfl_lk : ∀ t ∈ Set.Icc t_lk 0,
          Φ_i i t ((φ_q i).symm z_sm) = (φ_q i).symm (Real.exp (-2 * t) • z_sm) := fun t ht => by
        have h := flow_morseGrad2_chart_5d (hYi_eq i) (hΦi_0 i) (hΦi_add i) (hΦi_sm i).continuous (hΦi_curv i)
          (hRq_pos i) (hφq_ma i) (hcb_Rq i) (hφq_Ubig i) (hφq_X i) htlk_neg.le le_rfl hstay_lk t ht
        have hEq : (WithLp.toLp 2 fun j : Fin 5 =>
            if j.1 < 2 then Real.exp (-2 * t) * z_sm j else Real.exp (2 * t) * z_sm j : Euc5) =
            Real.exp (-2 * t) • z_sm := by
          ext j; fin_cases j <;> simp [z_sm]
        exact hEq ▸ h.1
      have hhit_lk : Φ_i i t_lk ((φ_q i).symm z_sm) = z_q i θ' := by
        rw [hfl_lk t_lk ⟨le_rfl, htlk_neg.le⟩, hexp_lk]
        congr 1; apply euc5_ext <;> dsimp [z_sm, z_q_vec, θ'] <;> simp [Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]
        · rw [← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hηq_pos).ne']
        · rw [← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hηq_pos).ne']
      set τ_θ := τ_aeq i (z_q i θ')
      have hτθ_neg : τ_θ < 0 := (hτaeq_zq i θ').2.1
      refine ⟨t_lk + τ_θ, by linarith, ?_, fun t ht => ?_⟩
      · have hEq : Φ_i i (t_lk + τ_θ) ((φ_q i).symm z_sm) = Φ_i i τ_θ (z_q i θ') := by
          rw [add_comm, ← hΦi_add, hhit_lk]
        rw [hEq]; exact (hτaeq_hit i _ (hτaeq_zq i θ').1).1
      · by_cases hge : t_lk ≤ t
        · rw [hfl_lk t ⟨hge, ht.2⟩]
          have hmemD : Real.exp (-2 * t) • z_sm ∈ D_q_z i := by
            refine ⟨?_, by simp [z_sm], by simp [z_sm], by simp [z_sm]⟩
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_of_pos (Real.exp_pos _), hzsm_norm]
            have hexp_hi : Real.exp (-2 * t) ≤ r_0 i / Real.sqrt η_q := by
              rw [← hexp_lk]; exact Real.exp_le_exp.mpr (by linarith)
            have := mul_le_mul_of_nonneg_right hexp_hi (Real.sqrt_nonneg η_q)
            rwa [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hηq_pos).ne'] at this
          refine ⟨hLq_Ωq i (Or.inl ⟨_, hmemD, rfl⟩), fun heq => ?_⟩
          have hzero : Real.exp (-2 * t) • z_sm = 0 := by
            have := congrArg (φ_q i) (heq.trans (hq_zero i).symm)
            rw [(φ_q i).right_inv (hcb_Rq i (hDq_cb i hmemD)),
              (φ_q i).right_inv (hcb_Rq i (Metric.mem_closedBall_self (hRq_pos i).le))] at this
            exact this
          have hnorm := congrArg norm hzero
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hzsm_norm, norm_zero] at hnorm
          exact (mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hηq_pos)).ne' hnorm
        · push Not at hge
          have hEq : Φ_i i t ((φ_q i).symm z_sm) = Φ_i i (t - t_lk) (z_q i θ') := by
            have : t = (t - t_lk) + t_lk := by ring
            calc
              _ = Φ_i i ((t - t_lk) + t_lk) ((φ_q i).symm z_sm) := by rw [sub_add_cancel]
              _ = _ := by rw [← hΦi_add, hhit_lk]
          rw [hEq]
          -- Reduce `θ'` modulo `2π` to `θ₀ ∈ [0, 2π)` so `z_q i θ' = z_q i θ₀` lies in `L_q_skirt i`!
          let k : ℤ := ⌊θ' / (2 * Real.pi)⌋
          let θ₀ : ℝ := θ' - (k : ℝ) * (2 * Real.pi)
          have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
          have hθ₀_Icc : θ₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
            have h1 := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (θ' / (2 * Real.pi)))
            have h2 := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (θ' / (2 * Real.pi)))
            dsimp [θ₀, k]; exact ⟨by linarith, by linarith⟩
          have hzq_eq : z_q i θ' = z_q i θ₀ := by
            change (φ_q i).symm (z_q_vec i θ') = (φ_q i).symm (z_q_vec i θ₀)
            apply congrArg (φ_q i).symm
            apply euc5_ext <;> simp [z_q_vec]
            · have : θ' = θ₀ + (k : ℝ) * (2 * Real.pi) := by dsimp [θ₀]; ring
              rw [this, Real.sin_add_int_mul_two_pi]; simp
            · have : θ' = θ₀ + (k : ℝ) * (2 * Real.pi) := by dsimp [θ₀]; ring
              rw [this, Real.cos_add_int_mul_two_pi]; simp
          have hseg := (hτaeq_zq i θ').2.2 (t - t_lk) ⟨by linarith [ht.1], by linarith⟩
          refine ⟨hLq_Ωq i (Or.inr ?_), fun heq => hseg.2.2.2.2.2.2 (heq ▸ (hF₁_crit _).mpr (hq_crit i))⟩
          refine ⟨(θ₀, (t - t_lk) / τ_θ), ⟨hθ₀_Icc, ?_⟩, ?_⟩
          · exact ⟨div_nonneg_of_nonpos (by linarith) hτθ_neg.le,
              (div_le_one_of_neg hτθ_neg).mpr (by linarith [ht.1])⟩
          · dsimp only; rw [← hzq_eq, div_mul_cancel₀ _ hτθ_neg.ne]
    have hq_src : q i ∈ (φ_q i).source := by
      rw [← hq_zero i]; exact (φ_q i).map_target (hcb_Rq i (Metric.mem_closedBall_self (hRq_pos i).le))
    have hq_0 : φ_q i (q i) = 0 := by
      rw [← hq_zero i]; exact (φ_q i).right_inv (hcb_Rq i (Metric.mem_closedBall_self (hRq_pos i).le))
    have hφq_F₁ : ∀ z ∈ Metric.closedBall (0 : Euc5) r_mq, F₁ ((φ_q i).symm z) = F₁ (q i) + morseQuad 2 5 z := fun z hz => by
      have hz' := Metric.closedBall_subset_closedBall hrmq_le_Rq hz
      rw [hF₁_on_φq i z hz', hF₁_q i, hφq_F i z hz']
    obtain ⟨T_q, ρ_q, hTq_cpt, hq_Tq, hTq_sub, hTq_F, hTq_crit, hρq_sm, hρq_mem, hρq_van, hρq_one, hρq_inv⟩ :=
      w2_swarm_exists_invariant_tube_bump_5d hF₁ hX_nn₁ hX_pos₁ ((hF₁_crit _).mpr (hq_crit i))
        (hφq_ma i) hq_src hq_0 hrmq_pos
        ((Metric.closedBall_subset_closedBall hrmq_le_Rq).trans (hcb_Rq i))
        hφq_F₁ (fun z hz => hφq_X i z (Metric.closedBall_subset_closedBall hrmq_le_Rq hz))
        (a := aq i) (a_ext := aeq i) (η := η_q) (hhts i).2.2.1 hηq_pos hηq_sm
        (by rw [hF₁_q i]; exact hηq_lo) (hΦi_0 i) (hΦi_add i) (hΦi_sm i) (hΦi_curv i) (hΦi_mono_F₁ i)
        hΩreg_open hΩreg_eq hΩreg_pos hS_down
    have hTq_Ωq : T_q ⊆ Ω_q i := hTq_sub.trans (Set.union_subset Set.sdiff_subset
      ((Set.image_mono (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (half_le_self hrmq_pos.le)))).trans hball_Ωq))
    rw [hF₁_q i] at hTq_F hρq_inv
    exact ⟨η_q, T_q, ρ_q, hηq_pos, hηq_hi, hTq_cpt, hq_Tq, hTq_Ωq, hTq_F, hTq_crit,
      hρq_sm, hρq_mem, hρq_van, hρq_one, hρq_inv⟩
  choose η_q T_q ρ_q hηq_pos hηq_hi hTq_cpt hq_Tq hTq_Ωq hTq_F hTq_crit
    hρq_sm hρq_mem hρq_van hρq_one hρq_inv using htube_q
  have hTq_pw : Pairwise (Disjoint on T_q) := fun i j hij => (hΩq_pw hij).mono (hTq_Ωq i) (hTq_Ωq j)
  have hTq_lf : LocallyFinite T_q := w2_swarm_locallyFinite_of_radial_bound hr_sm ha_fin fun i w hw =>
    (hΩq_Uq i (hTq_Ωq i hw)).1.2.2.2.le
  obtain ⟨F₂, hF₂_sm, hF₂_morse, hF₂_out, hF₂_q, hF₂_evq₁, hF₂_crit, hF₂_evother, hF₂_nn, hF₂_pos, _⟩ :=
    w2_swarm_simultaneous_height_shift_5d hF₁ hF₁_morse X hX_nn₁ hX_pos₁ q
      (fun i => (hF₁_crit _).mpr (hq_crit i))
      aq (fun i => F (q i) + η_q i) lq
      (fun i => by rw [hF₁_q i]; exact ⟨by linarith [(hq_F i).1, (hhts i).2.2.2.1, (hhts i).2.2.2.2], by linarith [hηq_pos i]⟩)
      (fun i => ⟨(hhts i).2.2.2.1, by linarith [(hq_F i).1, (hhts i).2.2.2.2, hηq_pos i]⟩)
      T_q hTq_cpt hq_Tq hTq_pw hTq_lf hTq_crit ρ_q hρq_sm hρq_mem hρq_van hρq_one hρq_inv
  have hF₂_Tq_bd : ∀ i, ∀ w ∈ T_q i, aeq i ≤ F₂ w ∧ F₂ w ≤ 2.50 := fun i => by
    let g_i : M → ℝ := fun w => if w ∈ Ω_q i then F₂ w else F₁ w
    have hgi_ev_Ω : ∀ w ∈ Ω_q i, g_i =ᶠ[𝓝 w] F₂ := fun w hw =>
      Filter.eventually_of_mem ((hΩq_open i).mem_nhds hw) fun z hz => ite_eq_left hz
    have hgi_out : ∀ w ∉ T_q i, g_i w = F₁ w := fun w hw => by
      dsimp only [g_i]; split_ifs with hΩ
      · exact hF₂_out w fun j hj => by
          by_cases hji : j = i
          · exact hw (hji ▸ hj)
          · exact Set.disjoint_left.mp (hΩq_pw hji) (hTq_Ωq j hj) hΩ
      · rfl
    have hgi_ev_out : ∀ w ∉ T_q i, g_i =ᶠ[𝓝 w] F₁ := fun w hw =>
      Filter.eventually_of_mem ((hTq_cpt i).isClosed.isOpen_compl.mem_nhds hw) fun z hz => hgi_out z hz
    have hgi_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g_i := fun w => by
      by_cases hT : w ∈ T_q i
      · exact (hF₂_sm w).congr_of_eventuallyEq (hgi_ev_Ω w (hTq_Ωq i hT))
      · exact (hF₁ w).congr_of_eventuallyEq (hgi_ev_out w hT)
    have hgi_nn : ∀ w, 0 ≤ X.lieDeriv g_i w := fun w => by
      by_cases hT : w ∈ T_q i
      · unfold SmoothVectorField.lieDeriv; rw [mfderivReal_congr_of_eventuallyEq (hgi_ev_Ω w (hTq_Ωq i hT))]; exact hF₂_nn w
      · unfold SmoothVectorField.lieDeriv; rw [mfderivReal_congr_of_eventuallyEq (hgi_ev_out w hT)]; exact hX_nn₁ w
    have hbd := w2_swarm_compact_tube_height_bounds hF₁.continuous hgi_sm hgi_nn (hTq_cpt i)
      (a_lo := aeq i) (b_hi := 2.50)
      (fun w hw => ⟨(hTq_F i hw).1, by linarith [(hTq_F i hw).2, hηq_hi i]⟩)
      hgi_out (some (q i))
      (fun q' hq' => by
        injection hq' with hEq; subst hEq
        rw [show g_i (q i) = F₂ (q i) from ite_eq_left (hTq_Ωq i (hq_Tq i)), hF₂_q i]
        exact ⟨by linarith [(hhts i).2.2.1, (hhts i).2.2.2.1], by linarith [(hhts i).2.2.2.2]⟩)
      (fun w hw hne => by
        unfold SmoothVectorField.lieDeriv; rw [mfderivReal_congr_of_eventuallyEq (hgi_ev_Ω w (hTq_Ωq i hw))]
        exact (hF₂_pos w).mpr fun hc => hne (q i) rfl (hTq_crit i w hw ((hF₂_crit w).mp hc)))
    intro w hw
    simpa only [g_i, ite_eq_left (hTq_Ωq i hw)] using hbd w hw
  have hF₂_lo : ∀ x, F x ≤ (0.45 : ℝ) → F₂ x = F x := fun x hx => by
    rw [hF₂_out x fun i hi => by
      have h1 := (hTq_F i hi).1
      rw [hF₁_lo x hx] at h1
      linarith [(hhts i).1, (hhts i).2.1], hF₁_lo x hx]
  have hF₂_hi : ∀ x, (2.50 : ℝ) ≤ F x → F₂ x = F x := fun x hx => by
    rw [hF₂_out x fun i hi => by
      have h1 := (hTq_F i hi).2
      rw [hF₁_hi x (by linarith)] at h1
      linarith [hηq_hi i], hF₁_hi x (by linarith)]
  have hF₂_evq : ∀ i, F₂ =ᶠ[𝓝 (q i)] fun w => F w + (lq i - F (q i)) := fun i => by
    have hF₁_ev : F₁ =ᶠ[𝓝 (q i)] F :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const hF.continuous).mem_nhds
        (show (1.05 : ℝ) < F (q i) by linarith [(hq_F i).1])) fun w hw => hF₁_hi w hw.le
    filter_upwards [hF₂_evq₁ i, hF₁_ev] with w hw1 hw2
    rw [hw1, hw2, hF₁_q i]
  refine ⟨F₂, T_q, hF₂_sm, hF₂_morse, fun x => ?_, hF₂_nn, hF₂_pos, hF₂_crit, hF₂_q, hF₂_evq, hF₂_evother,
    hTq_cpt, hTq_lf, fun i => Set.disjoint_left.mpr fun w hw hK => (hΩq_Uq i (hTq_Ωq i hw)).2.1 hK,
    hF₂_out, hF₂_lo, hF₂_hi, fun x hlo hhi => ?_⟩
  · by_cases hex : ∃ i, x ∈ T_q i
    · rcases hex with ⟨i, hi⟩; have h := hF₂_Tq_bd i x hi; exact ⟨by linarith [(hhts i).1, (hhts i).2.1], by linarith⟩
    · push Not at hex; rw [hF₂_out x hex]; exact hF₁_bounds x
  · constructor
    · by_contra hlt; push Not at hlt; rw [hF₂_lo x hlt.le] at hlo; linarith
    · by_contra hgt; push Not at hgt; rw [hF₂_hi x hgt.le] at hhi; linarith

set_option maxHeartbeats 2400000 in
/-- **Main Directed Simultaneous Lowering & Index-(1,2) Cancellation Engine
(`w2_swarm_directed_lower_and_cancel_5d`)**:
Given a Morse pair `(F, X)` on a 5-manifold `M` (`-1/2 < F < 11/2`, uniform radial spread `R_old`) and
an injectively indexed family of `(1, 2)` pairs `(p i, q i)` with `F (p i) = 1`, `F (q i) ∈ (2.35, 2.49)`,
`morseGrad2`-adapted charts `(φ_p i, φ_q i)`, crossing arcs `hconn_arc`, and escaping belt circles
`hcirc_esc`, produces `(F_out, X_out, R_out)` eliminating EVERY `(p i, q i)` while preserving:
- every other critical point `w ≠ p i, q i` (`F_out =ᶠ[𝓝 w] F`, `X_out =ᶠ[𝓝 w] X`),
- `{F ≤ 0.45} ∪ {2.50 ≤ F}` identically untouched,
- `K_avoid` identically untouched (whenever `∀ x ∈ K_avoid, F x ≤ 0.45 ∨ 1.05 ≤ F x`), and
- global uniform radial spread `R_out`! -/
theorem w2_swarm_directed_lower_and_cancel_5d
    {M ι : Type*} [MetricSpace M] [SecondCountableTopology M] [LocallyCompactSpace M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F r_sm : M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hMorse : IsMorse 5 F)
    (hr_sm : Continuous r_sm)
    (hF_bounds : ∀ x : M, -(1 / 2 : ℝ) < F x ∧ F x < 11 / 2)
    (hSlab_cpt : ∀ a_lo b_hi s : ℝ, (0.25 : ℝ) ≤ a_lo → b_hi ≤ 2.75 →
      IsCompact {x : M | a_lo ≤ F x ∧ F x ≤ b_hi ∧ r_sm x ≤ s})
    {X : SmoothVectorField 5 M}
    (hX_nn : ∀ x : M, 0 ≤ X.lieDeriv F x)
    (hX_pos : ∀ x : M, 0 < X.lieDeriv F x ↔ ¬ IsCriticalPt 5 F x)
    {R_old : ℝ} (hR_old : 0 ≤ R_old)
    (hX_spread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r_sm (γ b) - r_sm (γ a)| ≤ R_old)
    (p q : ι → M)
    (hp_inj : Function.Injective p) (hq_inj : Function.Injective q)
    (hp_crit : ∀ i, IsCriticalPt 5 F (p i)) (hq_crit : ∀ i, IsCriticalPt 5 F (q i))
    (hp_F : ∀ i, F (p i) = 1) (hq_F : ∀ i, F (q i) ∈ Set.Ioo (2.35 : ℝ) (2.49 : ℝ))
    (ha_lb : ∀ i, (-1 : ℝ) ≤ r_sm (p i))
    (ha_fin : ∀ s : ℝ, {i : ι | r_sm (p i) ≤ s}.Finite)
    {D_q : ℝ} (hDq_nn : 0 ≤ D_q)
    (hq_rad : ∀ i, |r_sm (q i) - r_sm (p i)| ≤ D_q)
    (hother_crit : ∀ x : M, IsCriticalPt 5 F x → (∀ i, x ≠ p i) → (∀ i, x ≠ q i) →
      (1.5 : ℝ) ≤ F x)
    (φ_p φ_q : ι → OpenPartialHomeomorph M Euc5)
    (hφp_ma : ∀ i, φ_p i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hφq_ma : ∀ i, φ_q i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (R_p R_q : ι → ℝ) (hRp_pos : ∀ i, 0 < R_p i) (hRq_pos : ∀ i, 0 < R_q i)
    (hcb_Rp : ∀ i, Metric.closedBall (0 : Euc5) (R_p i) ⊆ (φ_p i).target)
    (hcb_Rq : ∀ i, Metric.closedBall (0 : Euc5) (R_q i) ⊆ (φ_q i).target)
    (hp_zero : ∀ i, (φ_p i).symm 0 = p i) (hq_zero : ∀ i, (φ_q i).symm 0 = q i)
    (hφp_F : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (R_p i), F ((φ_p i).symm y) = F (p i) + morseQuad 1 5 y)
    (hφp_X : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (R_p i), chartVec (φ_p i) X.toFun y = morseGrad2 1 y)
    (hφq_F : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (R_q i), F ((φ_q i).symm y) = F (q i) + morseQuad 2 5 y)
    (hφq_X : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (R_q i), chartVec (φ_q i) X.toFun y = morseGrad2 2 y)
    (v : ι → Euc4) (hv_norm : ∀ i, ‖v i‖ = 1)
    (d_arc r_0 δ_arc : ι → ℝ)
    (hd_pos : ∀ i, 0 < d_arc i) (hd_lt : ∀ i, (11 / 5 : ℝ) * d_arc i ≤ R_p i)
    (hr0_pos : ∀ i, 0 < r_0 i) (hr0_lt : ∀ i, 4 * r_0 i < R_q i)
    (hδarc_pos : ∀ i, 0 < δ_arc i) (hδarc_le : ∀ i, δ_arc i ≤ min (d_arc i / 2) (Real.pi / 4))
    (hφp_box : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (R_p i),
      (0.45 : ℝ) < F ((φ_p i).symm y) ∧ F ((φ_p i).symm y) < 1.55 ∧ |r_sm ((φ_p i).symm y) - r_sm (p i)| ≤ D_q + 1 / 2)
    (hφq_box : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (R_q i),
      (2.30 : ℝ) < F ((φ_q i).symm y) ∧ F ((φ_q i).symm y) < 2.50 ∧ |r_sm ((φ_q i).symm y) - r_sm (p i)| ≤ D_q + 1 / 2)
    (hconn_arc : ∀ i, ∀ s ∈ Set.Ioo (-(δ_arc i)) (δ_arc i), ∃ (T_hit : ℝ) (α : ℝ → M) (I : Set ℝ),
      0 < T_hit ∧ IsOpen I ∧ Set.Icc (0 : ℝ) T_hit ⊆ I ∧ X.IsIntegralCurve α I ∧
      α 0 = (φ_p i).symm (w2TradeCrossVec (d_arc i) (v i) s) ∧
      α T_hit = (φ_q i).symm (mkEuc5 (-(r_0 i) * Real.sin s) (r_0 i * Real.cos s) 0 0 0) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T_hit, (0.40 : ℝ) ≤ F (α t) ∧ F (α t) ≤ 2.55 ∧ ¬ IsCriticalPt 5 F (α t))
    (hcirc_esc : ∀ i, ∀ θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), ∃ (T_esc : ℝ) (β : ℝ → M) (I : Set ℝ),
      0 < T_esc ∧ IsOpen I ∧ Set.Icc (-T_esc) (0 : ℝ) ⊆ I ∧ X.IsIntegralCurve β I ∧
      β 0 = (φ_q i).symm (mkEuc5 (-(r_0 i) * Real.sin θ) (r_0 i * Real.cos θ) 0 0 0) ∧
      F (β (-T_esc)) = (0.40 : ℝ) ∧
      ∀ t ∈ Set.Icc (-T_esc) (0 : ℝ), (0.40 : ℝ) ≤ F (β t) ∧ F (β t) ≤ 2.55 ∧ ¬ IsCriticalPt 5 F (β t))
    {K_avoid : Set M} (hKavoid_cl : IsClosed K_avoid)
    (hKavoid_F : ∀ x ∈ K_avoid, F x ≤ 0.45 ∨ 1.05 ≤ F x)
    (hKavoid_p : ∀ i, Disjoint K_avoid ((φ_p i).symm '' Metric.closedBall (0 : Euc5) (R_p i)) ∧
      ∀ (α : ℝ → M) (I : Set ℝ), IsOpen I → Set.Ici (0 : ℝ) ⊆ I → X.IsIntegralCurve α I →
        α 0 ∈ K_avoid → ¬ Tendsto α atTop (𝓝 (p i)))
    (hKavoid_q : ∀ i, Disjoint K_avoid ((φ_q i).symm '' Metric.closedBall (0 : Euc5) (R_q i)) ∧
      ∀ (α : ℝ → M) (I : Set ℝ), IsOpen I → Set.Ici (0 : ℝ) ⊆ I → X.IsIntegralCurve α I →
        α 0 ∈ K_avoid → ¬ Tendsto α atTop (𝓝 (q i))) :
    ∃ (F_out : M → ℝ) (X_out : SmoothVectorField 5 M) (R_out : ℝ),
      0 ≤ R_out ∧
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F_out ∧
      IsMorse 5 F_out ∧
      (∀ x, -(1 / 2 : ℝ) < F_out x ∧ F_out x < 11 / 2) ∧
      (∀ x, 0 ≤ X_out.lieDeriv F_out x) ∧
      (∀ x, 0 < X_out.lieDeriv F_out x ↔ ¬ IsCriticalPt 5 F_out x) ∧
      (∀ x, IsCriticalPt 5 F_out x ↔ IsCriticalPt 5 F x ∧ (∀ i, x ≠ p i) ∧ (∀ i, x ≠ q i)) ∧
      (∀ x, IsCriticalPt 5 F x → (∀ i, x ≠ p i) → (∀ i, x ≠ q i) →
        F_out =ᶠ[𝓝 x] F ∧ X_out.toFun =ᶠ[𝓝 x] X.toFun) ∧
      (∀ x, F x ≤ 0.45 → F_out x = F x ∧ X_out.toFun x = X.toFun x) ∧
      (∀ x, 2.50 ≤ F x → F_out x = F x ∧ X_out.toFun x = X.toFun x) ∧
      (∀ x ∈ K_avoid, F_out x = F x ∧ X_out.toFun x = X.toFun x) ∧
      (∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X_out γ a b →
        |r_sm (γ b) - r_sm (γ a)| ≤ R_out) := by
  classical
  let a : ι → ℝ := fun i => r_sm (p i)
  let d_canc : ℝ := D_q + R_old + 1
  -- Step 0: Explicit finite-color radial block schedule with widened margins for `w2_swarm_single_pair_cancel_5d`!
  obtain ⟨N_e, hNe_gt⟩ := exists_nat_gt (R_old + 2 * d_canc + 5)
  let q_e : ℕ := N_e + 1
  have hqe_pos : 0 < q_e := Nat.succ_pos _
  have hqe_R : R_old + 2 * d_canc + 5 < (q_e : ℝ) := by dsimp [q_e]; push_cast; linarith
  let blk : ι → ℕ := fun i => Nat.floor (a i + 1)
  let col_e : ι → Fin q_e := fun i => ⟨blk i % q_e, Nat.mod_lt _ hqe_pos⟩
  let rw_e : ι → ℕ := fun i => blk i / q_e
  have hblk_decomp : ∀ i, blk i = q_e * rw_e i + (col_e i).1 := fun i => (Nat.div_add_mod _ _).symm
  have hblk_bd : ∀ i, (blk i : ℝ) - 1 ≤ a i ∧ a i < (blk i : ℝ) := fun i => by
    have h1 := Nat.floor_le (show 0 ≤ a i + 1 by linarith [ha_lb i])
    have h2 := Nat.lt_floor_add_one (a i + 1)
    exact ⟨by linarith, by linarith⟩
  let A_e : ℕ → ℕ → ℝ := fun j m => (q_e : ℝ) * (m : ℝ) + (j : ℝ) - d_canc - 3
  let B_e : ℕ → ℕ → ℝ := fun j m => (q_e : ℝ) * (m : ℝ) + (j : ℝ) + d_canc + 2
  have hAB_le : ∀ j m, A_e j m ≤ B_e j m := fun j m => by dsimp [A_e, B_e, d_canc]; linarith
  have hAB_width : ∀ j m, B_e j m - A_e j m ≤ 2 * d_canc + 5 := fun j m => by dsimp [A_e, B_e]; linarith
  have hAB_gap : ∀ j m, B_e j m + R_old < A_e j (m + 1) := fun j m => by dsimp [A_e, B_e]; push_cast; nlinarith
  have hA_lt_anc : ∀ i, A_e (col_e i).1 (rw_e i) + 1 < a i - (D_q + R_old + 1) := fun i => by
    have heqr : (blk i : ℝ) = (q_e : ℝ) * (rw_e i : ℝ) + ((col_e i).1 : ℝ) := by exact_mod_cast hblk_decomp i
    dsimp [A_e, d_canc]; linarith [(hblk_bd i).1]
  have hB_gt_anc : ∀ i, a i + (D_q + R_old + 1) < B_e (col_e i).1 (rw_e i) - 1 := fun i => by
    have heqr : (blk i : ℝ) = (q_e : ℝ) * (rw_e i : ℝ) + ((col_e i).1 : ℝ) := by exact_mod_cast hblk_decomp i
    dsimp [B_e, d_canc]; linarith [(hblk_bd i).2]
  have hB_le_anc : ∀ i, B_e (col_e i).1 (rw_e i) ≤ a i + D_q + R_old + 6 := fun i => by
    have heqr : (blk i : ℝ) = (q_e : ℝ) * (rw_e i : ℝ) + ((col_e i).1 : ℝ) := by exact_mod_cast hblk_decomp i
    dsimp [B_e, d_canc]; linarith [(hblk_bd i).1]
  let c_e : ℕ → ℝ := fun j => (0.55 : ℝ) + ((0.99 : ℝ) - 0.55) / (q_e : ℝ) * (j : ℝ)
  have hqe_rpos : (0 : ℝ) < (q_e : ℝ) := by exact_mod_cast hqe_pos
  have hce_strict : StrictMono c_e := fun j₁ j₂ h12 => by
    dsimp [c_e]
    have hcast : (j₁ : ℝ) < (j₂ : ℝ) := by exact_mod_cast h12
    have hslope : (0 : ℝ) < ((0.99 : ℝ) - 0.55) / (q_e : ℝ) := div_pos (by norm_num) hqe_rpos
    linarith [mul_lt_mul_of_pos_left hcast hslope]
  have hce_0 : c_e 0 = 0.55 := by simp [c_e]
  have hce_end : c_e q_e = 0.99 := by
    dsimp [c_e]; rw [div_mul_cancel₀ _ hqe_rpos.ne']; ring
  let I_blk : ℕ → ℕ → Set ι := fun j m => {i : ι | (col_e i).1 = j ∧ rw_e i = m}
  have hIblk_fin : ∀ j m, (I_blk j m).Finite := fun j m => by
    refine (ha_fin ((q_e : ℝ) * (m : ℝ) + (j : ℝ))).subset fun i hi => ?_
    have heqr : (blk i : ℝ) = (q_e : ℝ) * (m : ℝ) + (j : ℝ) := by
      have : blk i = q_e * m + j := by rw [hblk_decomp i, hi.1, hi.2]
      exact_mod_cast this
    exact (hblk_bd i).2.le.trans_eq heqr
  -- Assign pairwise-disjoint height boxes `[lo i, hi i] ⊂ (c_e (col_e i), c_e (col_e i + 1))` within each `(j, m)` block!
  have hbox_blk : ∀ j m, ∃ lo_b hi_b : I_blk j m → ℝ,
      (∀ k, c_e j < lo_b k ∧ lo_b k < hi_b k ∧ hi_b k < c_e (j + 1)) ∧
      Pairwise (fun k₁ k₂ => Disjoint (Set.Icc (lo_b k₁) (hi_b k₁)) (Set.Icc (lo_b k₂) (hi_b k₂))) := fun j m =>
    w2_exists_disjoint_height_boxes_of_finite (I_blk j m) (hIblk_fin j m) (hce_strict (Nat.lt_succ_self j))
  choose lo_b hi_b hbox_bd hbox_pw using hbox_blk
  let lo : ι → ℝ := fun i => lo_b (col_e i).1 (rw_e i) ⟨i, rfl, rfl⟩
  let hi : ι → ℝ := fun i => hi_b (col_e i).1 (rw_e i) ⟨i, rfl, rfl⟩
  have hlohi_bd : ∀ i, c_e (col_e i).1 < lo i ∧ lo i < hi i ∧ hi i < c_e ((col_e i).1 + 1) := fun i =>
    hbox_bd (col_e i).1 (rw_e i) ⟨i, rfl, rfl⟩
  have hlohi_055_099 : ∀ i, (0.55 : ℝ) < lo i ∧ hi i < 0.99 := fun i => by
    have h1 := hce_strict.monotone (Nat.zero_le (col_e i).1); rw [hce_0] at h1
    have h2 := hce_strict.monotone (Nat.succ_le_of_lt (col_e i).2); rw [hce_end] at h2
    exact ⟨lt_of_le_of_lt h1 (hlohi_bd i).1, lt_of_lt_of_le (hlohi_bd i).2.2 h2⟩
  let w_b : ι → ℝ := fun i => hi i - lo i
  have hwb_pos : ∀ i, 0 < w_b i := fun i => sub_pos.mpr (hlohi_bd i).2.1
  let a_b : ι → ℝ := fun i => lo i + w_b i / 8
  let b_b : ι → ℝ := fun i => hi i - w_b i / 8
  let δ_b : ι → ℝ := fun i => w_b i / 8
  let lp : ι → ℝ := fun i => lo i + 2 * w_b i / 8
  let aeq : ι → ℝ := fun i => lo i + 3 * w_b i / 8
  let aq : ι → ℝ := fun i => lo i + 4 * w_b i / 8
  let lq : ι → ℝ := fun i => lo i + 5 * w_b i / 8
  -- Per-index cutoff flows `(Y_i, U_big_i, Φ_i)` on `{0.35 ≤ F ≤ 2.65 ∧ r_sm ≤ a i + d_canc + 2 * R_old + 6}`!
  have hcut_ex : ∀ i : ι, ∃ (Y_i : SmoothVectorField 5 M) (U_big_i : Set M) (Φ_i : ℝ → M → M),
      IsOpen U_big_i ∧
      {x : M | (0.35 : ℝ) ≤ F x ∧ F x ≤ 2.65 ∧ r_sm x ≤ a i + d_canc + 2 * R_old + 6} ⊆ U_big_i ∧
      (∀ x ∈ U_big_i, Y_i.toFun x = X.toFun x) ∧
      (∃ η : M → ℝ, ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ η ∧
        (∀ x, η x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x, Y_i.toFun x = η x • X.toFun x)) ∧
      (∀ x, Φ_i 0 x = x) ∧
      (∀ s t x, Φ_i s (Φ_i t x) = Φ_i (s + t) x) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ_i) ∧
      (∀ x, Y_i.IsIntegralCurve (fun t => Φ_i t x) Set.univ) ∧
      (∀ x, Monotone (fun t => F (Φ_i t x))) ∧
      (∀ x t, |r_sm (Φ_i t x) - r_sm x| ≤ R_old) := by
    intro i
    let K_i : Set M := {x : M | (0.35 : ℝ) ≤ F x ∧ F x ≤ 2.65 ∧ r_sm x ≤ a i + d_canc + 2 * R_old + 6}
    let U_i : Set M := {x : M | (0.30 : ℝ) < F x ∧ F x < 2.70 ∧ r_sm x < a i + d_canc + 2 * R_old + 7}
    have hKi_cpt : IsCompact K_i := hSlab_cpt 0.35 2.65 _ (by norm_num) (by norm_num)
    have hUi_open : IsOpen U_i :=
      (isOpen_lt continuous_const hF.continuous).inter
        ((isOpen_lt hF.continuous continuous_const).inter (isOpen_lt hr_sm continuous_const))
    have hKi_sub : K_i ⊆ U_i := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2.1], by linarith [hx.2.2]⟩
    obtain ⟨Y_i, W_i, _, Φ_i, hWi_open, hKi_Wi, _, _, _, hYi_Wi, _,
      ⟨η_i, hηi_sm, hηi_Icc, hYi_smul⟩, hΦ0, hΦadd, hΦsm, hΦcurv⟩ :=
      exists_w2_compact_cutoff_flow_5d X hKi_cpt hUi_open hKi_sub
    have hmono : ∀ x, Monotone (fun t => F (Φ_i t x)) := fun x =>
      monotone_of_deriv_nonneg
        (fun t => ((hΦcurv x).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)).differentiableAt)
        (fun t => by
          rw [((hΦcurv x).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)).deriv]
          unfold SmoothVectorField.lieDeriv; rw [hYi_smul, map_smul, smul_eq_mul]
          exact mul_nonneg (hηi_Icc _).1 (hX_nn _))
    have hspread : ∀ x t, |r_sm (Φ_i t x) - r_sm x| ≤ R_old := fun x t => by
      rcases le_total 0 t with ht | ht
      · simpa only [hΦ0] using w2_nonnegative_smul_flow_spread_5d η_i
          (fun z => (hηi_Icc z).1) hYi_smul r_sm R_old hR_old hX_spread Φ_i hΦ0 hΦadd hΦcurv x 0 t ht
      · have hs := w2_nonnegative_smul_flow_spread_5d η_i
          (fun z => (hηi_Icc z).1) hYi_smul r_sm R_old hR_old hX_spread Φ_i hΦ0 hΦadd hΦcurv x t 0 ht
        rwa [hΦ0, abs_sub_comm] at hs
    exact ⟨Y_i, W_i, Φ_i, hWi_open, hKi_Wi, hYi_Wi, ⟨η_i, hηi_sm, hηi_Icc, hYi_smul⟩,
      hΦ0, hΦadd, hΦsm, hΦcurv, hmono, hspread⟩
  choose Y_i U_big_i Φ_i hUbig_open hSlab_sub_Ubig hYi_eq hYi_smul hΦi_0 hΦi_add hΦi_sm hΦi_curv hΦi_mono_F hΦi_spread
    using hcut_ex
  -- Lift `hconn_arc` and `hcirc_esc` to the cutoff flow `Φ_i`!
  have harc_Φ : ∀ i, ∀ s ∈ Set.Ioo (-(δ_arc i)) (δ_arc i), ∃ τ_s > 0,
      Φ_i i τ_s ((φ_p i).symm (w2TradeCrossVec (d_arc i) (v i) s)) =
        (φ_q i).symm (mkEuc5 (-(r_0 i) * Real.sin s) (r_0 i * Real.cos s) 0 0 0) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) τ_s,
        (0.40 : ℝ) ≤ F (Φ_i i t ((φ_p i).symm (w2TradeCrossVec (d_arc i) (v i) s))) ∧
        F (Φ_i i t ((φ_p i).symm (w2TradeCrossVec (d_arc i) (v i) s))) ≤ 2.55 ∧
        ¬ IsCriticalPt 5 F (Φ_i i t ((φ_p i).symm (w2TradeCrossVec (d_arc i) (v i) s))) ∧
        Φ_i i t ((φ_p i).symm (w2TradeCrossVec (d_arc i) (v i) s)) ∈ U_big_i i := by
    intro i s hs
    obtain ⟨T_hit, α, I, hThit_pos, hI_open, hIcc_I, hα_curv, hα0, hαT, hα_bd⟩ := hconn_arc i s hs
    have hzp_cb : w2TradeCrossVec (d_arc i) (v i) s ∈ Metric.closedBall (0 : Euc5) (R_p i) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hs_le : |s| ≤ d_arc i / 2 := (abs_lt.mpr hs).le.trans ((hδarc_le i).trans (min_le_left _ _))
      have hsq := swarm_cross_vec_norm_sq (d_arc i) (v i) (hv_norm i) s
      have hs2 : s ^ 2 ≤ (d_arc i) ^ 2 / 4 := by nlinarith [abs_nonneg s, sq_abs s]
      nlinarith [norm_nonneg (w2TradeCrossVec (d_arc i) (v i) s), hd_pos i, hd_lt i]
    have hα_Ubig : ∀ t ∈ Set.Icc (0 : ℝ) T_hit, α t ∈ U_big_i i := fun t ht => by
      have hcol : IsPosCollinearCurve X α 0 t :=
        isPosCollinearCurve_of_isIntegralCurve (hα_curv.1.mono (Set.Icc_subset_Icc_right ht.2 |>.trans hIcc_I))
          ⟨hα_curv.1.mono (Set.Ioo_subset_Icc_self.trans ((Set.Icc_subset_Icc_right ht.2).trans hIcc_I)),
           fun u hu => hα_curv.2 u (hIcc_I ⟨hu.1.le, hu.2.le.trans ht.2⟩)⟩
      have hsp := (abs_le.mp (hX_spread 0 t ht.1 α hcol)).2
      have hrad0 := (abs_le.mp (hφp_box i _ hzp_cb).2.2).2
      rw [hα0] at hsp
      have hbt := hα_bd t ht
      exact hSlab_sub_Ubig i ⟨by linarith [hbt.1], by linarith [hbt.2.1], by dsimp [d_canc]; linarith⟩
    have hα_eq_Φ : ∀ t ∈ Set.Icc (0 : ℝ) T_hit, Φ_i i t (α 0) = α t := by
      intro t ht
      exact w2_flow_agrees_on_segment_5d (hUbig_open i) (hYi_eq i) (Φ_i i) (hΦi_0 i)
        (hΦi_curv i) hI_open hα_curv (by rwa [Set.uIcc_of_le hThit_pos.le])
        (by rw [Set.uIcc_of_le hThit_pos.le]; exact hα_Ubig) t (by rwa [Set.uIcc_of_le hThit_pos.le])
    refine ⟨T_hit, hThit_pos, ?_, fun t ht => ?_⟩
    · rw [← hα0, hα_eq_Φ T_hit ⟨hThit_pos.le, le_rfl⟩, hαT]
    · rw [← hα0, hα_eq_Φ t ht]
      have hbt := hα_bd t ht
      exact ⟨hbt.1, hbt.2.1, hbt.2.2, hα_Ubig t ht⟩
  have hcirc_Φ : ∀ i, ∀ θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), ∃ T_esc > 0,
      F (Φ_i i (-T_esc) ((φ_q i).symm (mkEuc5 (-(r_0 i) * Real.sin θ) (r_0 i * Real.cos θ) 0 0 0))) = (0.40 : ℝ) ∧
      ∀ t ∈ Set.Icc (-T_esc) (0 : ℝ),
        (0.40 : ℝ) ≤ F (Φ_i i t ((φ_q i).symm (mkEuc5 (-(r_0 i) * Real.sin θ) (r_0 i * Real.cos θ) 0 0 0))) ∧
        F (Φ_i i t ((φ_q i).symm (mkEuc5 (-(r_0 i) * Real.sin θ) (r_0 i * Real.cos θ) 0 0 0))) ≤ 2.55 ∧
        ¬ IsCriticalPt 5 F (Φ_i i t ((φ_q i).symm (mkEuc5 (-(r_0 i) * Real.sin θ) (r_0 i * Real.cos θ) 0 0 0))) ∧
        Φ_i i t ((φ_q i).symm (mkEuc5 (-(r_0 i) * Real.sin θ) (r_0 i * Real.cos θ) 0 0 0)) ∈ U_big_i i := by
    intro i θ hθ
    obtain ⟨T_esc, β, I, hTesc_pos, hI_open, hIcc_I, hβ_curv, hβ0, hβT, hβ_bd⟩ := hcirc_esc i θ hθ
    have hzq_cb : mkEuc5 (-(r_0 i) * Real.sin θ) (r_0 i * Real.cos θ) 0 0 0 ∈ Metric.closedBall (0 : Euc5) (R_q i) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖mkEuc5 (-(r_0 i) * Real.sin θ) (r_0 i * Real.cos θ) 0 0 0‖ ^ 2 = (r_0 i) ^ 2 := by
        rw [norm_sq_euc5]; simp only [mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
        have hsc := congrArg (fun x : ℝ => (r_0 i) ^ 2 * x) (Real.sin_sq_add_cos_sq θ); nlinarith
      nlinarith [norm_nonneg (mkEuc5 (-(r_0 i) * Real.sin θ) (r_0 i * Real.cos θ) 0 0 0), hr0_pos i, hr0_lt i]
    have hβ_Ubig : ∀ t ∈ Set.Icc (-T_esc) (0 : ℝ), β t ∈ U_big_i i := fun t ht => by
      have hcol : IsPosCollinearCurve X β t 0 :=
        isPosCollinearCurve_of_isIntegralCurve (hβ_curv.1.mono (Set.Icc_subset_Icc_left ht.1 |>.trans hIcc_I))
          ⟨hβ_curv.1.mono (Set.Ioo_subset_Icc_self.trans ((Set.Icc_subset_Icc_left ht.1).trans hIcc_I)),
           fun u hu => hβ_curv.2 u (hIcc_I ⟨ht.1.trans hu.1.le, hu.2.le⟩)⟩
      have hsp := (abs_le.mp (hX_spread t 0 ht.2 β hcol)).1
      have hrad0 := (abs_le.mp (hφq_box i _ hzq_cb).2.2).2
      rw [hβ0] at hsp
      have hbt := hβ_bd t ht
      exact hSlab_sub_Ubig i ⟨by linarith [hbt.1], by linarith [hbt.2.1], by dsimp [d_canc]; linarith⟩
    have hβ_eq_Φ : ∀ t ∈ Set.Icc (-T_esc) (0 : ℝ), Φ_i i t (β 0) = β t := by
      intro t ht
      exact w2_flow_agrees_on_segment_5d (hUbig_open i) (hYi_eq i) (Φ_i i) (hΦi_0 i)
        (hΦi_curv i) hI_open hβ_curv (by rwa [Set.uIcc_of_ge (neg_nonpos.mpr hTesc_pos.le)])
        (by rw [Set.uIcc_of_ge (neg_nonpos.mpr hTesc_pos.le)]; exact hβ_Ubig) t (by rwa [Set.uIcc_of_ge (neg_nonpos.mpr hTesc_pos.le)])
    refine ⟨T_esc, hTesc_pos, ?_, fun t ht => ?_⟩
    · rw [← hβ0, hβ_eq_Φ (-T_esc) ⟨le_rfl, by linarith⟩, hβT]
    · rw [← hβ0, hβ_eq_Φ t ht]
      have hbt := hβ_bd t ht
      exact ⟨hbt.1, hbt.2.1, hbt.2.2, hβ_Ubig t ht⟩
  -- Step A: Simultaneously lower all `p i` from `1` to `lp i`!
  obtain ⟨F₁, T_p, hF₁_sm, hF₁_morse, hF₁_bounds, hF₁_nn, hF₁_pos, hF₁_crit, hF₁_p, hF₁_evp, hF₁_evother,
    _, _, _, hTp_Kavoid, hF₁_out, hF₁_lo, hF₁_hi, _⟩ :=
    w2_swarm_stepA_lower_p_5d hF hMorse hr_sm hF_bounds hSlab_cpt hX_nn hX_pos hR_old hX_spread p q hp_inj hp_crit
      hp_F hq_F hother_crit ha_fin hDq_nn φ_p hφp_ma R_p hRp_pos hcb_Rp hp_zero hφp_F hφp_X hφp_box
      Y_i U_big_i Φ_i hUbig_open hSlab_sub_Ubig hYi_eq hYi_smul hΦi_0 hΦi_add hΦi_sm hΦi_curv hΦi_mono_F hΦi_spread
      hKavoid_cl hKavoid_p lp (fun i => ⟨by dsimp [lp, w_b]; linarith [(hlohi_055_099 i).1, hwb_pos i],
        by dsimp [lp, w_b]; linarith [(hlohi_055_099 i).2, hwb_pos i]⟩)
  -- Step B: Simultaneously lower all `q i` from `F (q i)` to `lq i`!
  obtain ⟨F₂, T_q, hF₂_sm, hF₂_morse, hF₂_bounds, hF₂_nn, hF₂_pos, hF₂_crit₁, hF₂_q, hF₂_evq, hF₂_evother₁,
    _, _, hTq_Kavoid, hF₂_out, hF₂_lo, hF₂_hi, hF₂_box_in_F⟩ :=
    w2_swarm_stepB_lower_q_5d hF hF₁_sm hF₁_morse hr_sm hF₁_bounds hX_nn hX_pos hF₁_nn hF₁_pos hF₁_crit
      hF₁_lo hF₁_hi hR_old p q hq_inj hp_crit hq_crit hq_F ha_fin hDq_nn φ_p φ_q hφp_ma hφq_ma
      R_p R_q hRp_pos hRq_pos hcb_Rp hcb_Rq hp_zero hq_zero hφp_F hφp_X hφq_F hφq_X
      v hv_norm d_arc r_0 δ_arc hd_pos hd_lt hr0_pos hr0_lt hδarc_pos hφp_box hφq_box
      Y_i U_big_i Φ_i hUbig_open hSlab_sub_Ubig hYi_eq hYi_smul hΦi_0 hΦi_add hΦi_sm hΦi_curv hΦi_mono_F hΦi_spread
      harc_Φ hcirc_Φ hKavoid_cl hKavoid_q lp aeq aq lq hF₁_p
      (fun i => by
        have hlo := (hlohi_055_099 i).1; have hhi := (hlohi_055_099 i).2; have hw := hwb_pos i
        dsimp [lp, aeq, aq, lq, w_b] at *; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩)
  have hF₂_crit : ∀ x, IsCriticalPt 5 F₂ x ↔ IsCriticalPt 5 F x := fun x => (hF₂_crit₁ x).trans (hF₁_crit x)
  have hF₂_evp : ∀ i, F₂ =ᶠ[𝓝 (p i)] fun w => F w + (lp i - F (p i)) := fun i => by
    have hp_neq : ∀ j, p i ≠ q j := fun j heq => by
      have h1 := hp_F i; rw [heq] at h1; linarith [(hq_F j).1]
    exact (hF₂_evother₁ (p i) ((hF₁_crit _).mpr (hp_crit i)) hp_neq).trans (hF₁_evp i)
  have hF₂_p : ∀ i, F₂ (p i) = lp i := fun i => by
    have := (hF₂_evp i).self_of_nhds; dsimp at this; linarith
  have hF₂_evother : ∀ x, IsCriticalPt 5 F x → (∀ i, x ≠ p i) → (∀ i, x ≠ q i) → F₂ =ᶠ[𝓝 x] F := fun x hc hnp hnq =>
    (hF₂_evother₁ x ((hF₁_crit x).mpr hc) hnq).trans (hF₁_evother x hc hnp)
  -- Step C: Private open boxes `W₀ i` and simultaneous local cancellation via `w2_swarm_single_pair_cancel_5d`!
  let W₀ : ι → Set M := fun i =>
    {x : M | a_b i - δ_b i < F₂ x ∧ F₂ x < b_b i + δ_b i ∧
      A_e (col_e i).1 (rw_e i) < r_sm x ∧ r_sm x < B_e (col_e i).1 (rw_e i)}
  have hW₀_open : ∀ i, IsOpen (W₀ i) := fun i =>
    (isOpen_lt continuous_const hF₂_sm.continuous).inter
      ((isOpen_lt hF₂_sm.continuous continuous_const).inter
        ((isOpen_lt continuous_const hr_sm).inter (isOpen_lt hr_sm continuous_const)))
  have hlo_eq_of_eq : ∀ {j₁ j₂ m₁ m₂ : ℕ} (hj : j₁ = j₂) (hm : m₁ = m₂) (k : ι)
      (h1 : (col_e k).1 = j₁ ∧ rw_e k = m₁) (h2 : (col_e k).1 = j₂ ∧ rw_e k = m₂),
      lo_b j₁ m₁ ⟨k, h1⟩ = lo_b j₂ m₂ ⟨k, h2⟩ := by
    rintro j₁ _ m₁ _ rfl rfl k h1 h2; rfl
  have hhi_eq_of_eq : ∀ {j₁ j₂ m₁ m₂ : ℕ} (hj : j₁ = j₂) (hm : m₁ = m₂) (k : ι)
      (h1 : (col_e k).1 = j₁ ∧ rw_e k = m₁) (h2 : (col_e k).1 = j₂ ∧ rw_e k = m₂),
      hi_b j₁ m₁ ⟨k, h1⟩ = hi_b j₂ m₂ ⟨k, h2⟩ := by
    rintro j₁ _ m₁ _ rfl rfl k h1 h2; rfl
  have hW₀_pw : Pairwise (Disjoint on W₀) := by
    intro i j hij
    change Disjoint (W₀ i) (W₀ j)
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hli : lo i = a_b i - δ_b i := by dsimp [a_b, δ_b, w_b]; ring
    have hhi : hi i = b_b i + δ_b i := by dsimp [b_b, δ_b, w_b]; ring
    have hlj : lo j = a_b j - δ_b j := by dsimp [a_b, δ_b, w_b]; ring
    have hhj : hi j = b_b j + δ_b j := by dsimp [b_b, δ_b, w_b]; ring
    by_cases hcol : (col_e i).1 = (col_e j).1
    · by_cases hrw : rw_e i = rw_e j
      · have hne_sub : (⟨i, rfl, rfl⟩ : I_blk (col_e i).1 (rw_e i)) ≠ ⟨j, hcol.symm, hrw.symm⟩ :=
          fun h => hij (congrArg Subtype.val h)
        have hdis := hbox_pw (col_e i).1 (rw_e i) hne_sub
        have hmem_i : F₂ x ∈ Set.Icc (lo i) (hi i) := ⟨by linarith [hxi.1], by linarith [hxi.2.1]⟩
        have hmem_j : F₂ x ∈ Set.Icc (lo_b (col_e i).1 (rw_e i) ⟨j, hcol.symm, hrw.symm⟩)
            (hi_b (col_e i).1 (rw_e i) ⟨j, hcol.symm, hrw.symm⟩) := by
          have hlo_eq : lo_b (col_e i).1 (rw_e i) ⟨j, hcol.symm, hrw.symm⟩ = lo j := by
            exact hlo_eq_of_eq hcol hrw j _ _
          have hhi_eq : hi_b (col_e i).1 (rw_e i) ⟨j, hcol.symm, hrw.symm⟩ = hi j := by
            exact hhi_eq_of_eq hcol hrw j _ _
          rw [hlo_eq, hhi_eq]; exact ⟨by linarith [hxj.1], by linarith [hxj.2.1]⟩
        exact Set.disjoint_left.mp hdis hmem_i hmem_j
      · rcases lt_or_gt_of_ne hrw with hlt | hgt
        · have hle : rw_e i + 1 ≤ rw_e j := Nat.succ_le_of_lt hlt
          have hmonoA : A_e (col_e i).1 (rw_e i + 1) ≤ A_e (col_e i).1 (rw_e j) := by
            dsimp [A_e]; have : ((rw_e i + 1 : ℕ) : ℝ) ≤ (rw_e j : ℝ) := by exact_mod_cast hle
            nlinarith
          have hjlo := hxj.2.2.1
          change A_e (col_e j).1 (rw_e j) < r_sm x at hjlo
          rw [← hcol] at hjlo
          linarith [hAB_gap (col_e i).1 (rw_e i), hxi.2.2.2]
        · have hle : rw_e j + 1 ≤ rw_e i := Nat.succ_le_of_lt hgt
          have hmonoA : A_e (col_e j).1 (rw_e j + 1) ≤ A_e (col_e j).1 (rw_e i) := by
            dsimp [A_e]; have : ((rw_e j + 1 : ℕ) : ℝ) ≤ (rw_e i : ℝ) := by exact_mod_cast hle
            nlinarith
          have hilo := hxi.2.2.1
          change A_e (col_e i).1 (rw_e i) < r_sm x at hilo
          rw [hcol] at hilo
          linarith [hAB_gap (col_e j).1 (rw_e j), hxj.2.2.2]
    · rcases lt_or_gt_of_ne hcol with hlt | hgt
      · have hle : c_e ((col_e i).1 + 1) ≤ c_e (col_e j).1 := hce_strict.monotone (Nat.succ_le_of_lt hlt)
        linarith [(hlohi_bd i).2.2, (hlohi_bd j).1, hxi.2.1, hxj.1]
      · have hle : c_e ((col_e j).1 + 1) ≤ c_e (col_e i).1 := hce_strict.monotone (Nat.succ_le_of_lt hgt)
        linarith [(hlohi_bd j).2.2, (hlohi_bd i).1, hxj.2.1, hxi.1]
  have hp_in_W₀ : ∀ i, p i ∈ W₀ i := fun i => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hF₂_p i]; dsimp [lp, a_b, δ_b, w_b]; linarith [hwb_pos i]
    · rw [hF₂_p i]; dsimp [lp, b_b, δ_b, w_b]; linarith [hwb_pos i]
    · dsimp [a] at hA_lt_anc; linarith [hA_lt_anc i, hDq_nn, hR_old]
    · dsimp [a] at hB_gt_anc; linarith [hB_gt_anc i, hDq_nn, hR_old]
  have hq_in_W₀ : ∀ i, q i ∈ W₀ i := fun i => by
    have hqr := abs_le.mp (hq_rad i)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hF₂_q i]; dsimp [lq, a_b, δ_b, w_b]; linarith [hwb_pos i]
    · rw [hF₂_q i]; dsimp [lq, b_b, δ_b, w_b]; linarith [hwb_pos i]
    · linarith [hA_lt_anc i, hqr.1, hR_old]
    · linarith [hB_gt_anc i, hqr.2, hR_old]
  -- Every `W₀ i` contains ONLY the two critical points `p i` and `q i`!
  have honly_crit : ∀ i, ∀ z : M, a_b i - δ_b i < F₂ z → F₂ z < b_b i + δ_b i →
      A_e (col_e i).1 (rw_e i) < r_sm z → r_sm z < B_e (col_e i).1 (rw_e i) →
      IsCriticalPt 5 F₂ z → z = p i ∨ z = q i := by
    intro i z h1 h2 h3 h4 hc
    have hli : lo i = a_b i - δ_b i := by dsimp [a_b, δ_b, w_b]; ring
    have hhi : hi i = b_b i + δ_b i := by dsimp [b_b, δ_b, w_b]; ring
    by_cases hexp : ∃ j, z = p j
    · rcases hexp with ⟨j, rfl⟩
      by_cases hji : j = i
      · exact Or.inl (hji ▸ rfl)
      · exact False.elim (Set.disjoint_left.mp (hW₀_pw hji) (hp_in_W₀ j) ⟨h1, h2, h3, h4⟩)
    · by_cases hexq : ∃ j, z = q j
      · rcases hexq with ⟨j, rfl⟩
        by_cases hji : j = i
        · exact Or.inr (hji ▸ rfl)
        · exact False.elim (Set.disjoint_left.mp (hW₀_pw hji) (hq_in_W₀ j) ⟨h1, h2, h3, h4⟩)
      · push Not at hexp hexq
        have hcF := (hF₂_crit z).mp hc
        have hF₂_eq : F₂ z = F z := (hF₂_evother z hcF hexp hexq).self_of_nhds
        linarith [hother_crit z hcF hexp hexq, (hlohi_055_099 i).2]
  -- Run `w2_swarm_single_pair_cancel_5d` inside EVERY `W₀ i`!
  have hcancel_i : ∀ i : ι, ∃ (F_new : M → ℝ) (X_new : SmoothVectorField 5 M) (K_supp : Set M),
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F_new ∧
      IsCompact K_supp ∧ K_supp ⊆ W₀ i ∧
      K_supp ⊆ {x : M | a_b i < F₂ x ∧ F₂ x < b_b i} ∧
      (∀ x ∈ K_supp, a_b i ≤ F_new x ∧ F_new x ≤ b_b i) ∧
      (∀ x ∉ K_supp, F_new x = F₂ x) ∧
      (∀ x ∉ K_supp, X_new.toFun x = X.toFun x) ∧
      (∀ x ∈ W₀ i, 0 < X_new.lieDeriv F_new x) ∧
      (∀ x ∈ W₀ i, ¬ IsCriticalPt 5 F_new x) ∧
      (∀ x ∉ K_supp, X_new.lieDeriv F_new x = X.lieDeriv F₂ x) ∧
      (∀ x : M, 0 ≤ X_new.lieDeriv F_new x) ∧
      (∀ x : M, 0 < X_new.lieDeriv F_new x ↔ ¬ IsCriticalPt 5 F_new x) ∧
      IsMorse 5 F_new := by
    intro i
    have hli : lo i = a_b i - δ_b i := by dsimp [a_b, δ_b, w_b]; ring
    have hhi : hi i = b_b i + δ_b i := by dsimp [b_b, δ_b, w_b]; ring
    have hU_open_i : IsOpen {x : M | 0.30 < F x ∧ F x < 2.70 ∧ r_sm x < a i + D_q + R_old + 7} :=
      (isOpen_lt continuous_const hF.continuous).inter
        ((isOpen_lt hF.continuous continuous_const).inter (isOpen_lt hr_sm continuous_const))
    have hpq_ne : p i ≠ q i := fun heq => by have h1 := hp_F i; rw [heq] at h1; linarith [(hq_F i).1]
    exact w2_swarm_single_pair_cancel_5d hF hF₂_sm hF₂_morse hr_sm hF₂_nn hF₂_pos hR_old hDq_nn hX_spread
      (hA_lt_anc i) (hB_gt_anc i) (hB_le_anc i) (by dsimp [δ_b]; linarith [hwb_pos i])
      hF₂_lo hF₂_hi
      (fun x hlo_x hhi_x => hF₂_box_in_F x (by linarith [(hlohi_055_099 i).1]) (by linarith [(hlohi_055_099 i).2]))
      (hSlab_cpt 0.35 2.65 _ (by norm_num) (by norm_num)) hU_open_i
      (by linarith [(hlohi_055_099 i).1]) (by linarith [(hlohi_055_099 i).2])
      ((hF₂_crit _).mpr (hp_crit i)) ((hF₂_crit _).mpr (hq_crit i)) hpq_ne
      (by rw [hF₂_p i]; dsimp [lp, a_b, w_b]; linarith [hwb_pos i])
      (by rw [hF₂_p i, hF₂_q i]; dsimp [lp, lq, w_b]; linarith [hwb_pos i])
      (by rw [hF₂_q i]; dsimp [lq, b_b, w_b]; linarith [hwb_pos i])
      rfl (hq_rad i) (honly_crit i) (hφp_ma i) (hφq_ma i)
      (hRp_pos i) (hRq_pos i) (hd_pos i) (hd_lt i) (hr0_pos i) (hr0_lt i) (hδarc_pos i) (hδarc_le i)
      (hcb_Rp i) (hcb_Rq i) (hp_zero i) (hq_zero i) (hφp_X i) (hφq_X i) (hφp_F i) (hφq_F i)
      (hp_F i) (hq_F i)
      (by rw [hF₂_p i]; exact hF₂_evp i) (by rw [hF₂_q i]; exact hF₂_evq i)
      (fun y hy => (hφp_box i y hy).2.2) (fun y hy => (hφq_box i y hy).2.2)
      (fun y hy => ⟨by linarith [(hφp_box i y hy).1], by linarith [(hφp_box i y hy).2.1]⟩)
      (fun y hy => ⟨by linarith [(hφq_box i y hy).1], by linarith [(hφq_box i y hy).2.1]⟩)
      (hv_norm i)
      (fun s hs => by
        obtain ⟨T_hit, α, I, h1, h2, h3, h4, h5, h6, h7⟩ := hconn_arc i s hs
        exact ⟨T_hit, α, I, h1, h2, h3, h4, h5, h6, fun t ht => ⟨(h7 t ht).1, by linarith [(h7 t ht).2.1]⟩⟩)
      (fun θ hθ => by
        obtain ⟨T_esc, β, I, h1, h2, h3, h4, h5, h6, h7⟩ := hcirc_esc i θ hθ
        exact ⟨T_esc, β, I, h1, h2, h3, h4, h5, h6, fun t ht => ⟨(h7 t ht).1, by linarith [(h7 t ht).2.1]⟩⟩)
  choose F_new X_new K_supp hFn_sm hKs_cpt hKs_W₀ hKs_ab hFn_ab hFn_out hXn_out
    hXn_posW₀ hFn_ncritW₀ hXn_lie_out hXn_nn hXn_pos hFn_morse using hcancel_i
  have hKs_lf : LocallyFinite K_supp :=
    w2_swarm_locallyFinite_of_radial_bound hr_sm ha_fin (D := d_canc + 4) fun i x hx => by
      have hxW := hKs_W₀ i hx
      have h2 := hB_le_anc i
      have hcast : (blk i : ℝ) = (q_e : ℝ) * (rw_e i : ℝ) + ((col_e i).1 : ℝ) := by exact_mod_cast hblk_decomp i
      have hlo := hxW.2.2.1
      have hhi := hxW.2.2.2
      change A_e (col_e i).1 (rw_e i) < r_sm x at hlo
      change r_sm x < B_e (col_e i).1 (rw_e i) at hhi
      dsimp [A_e, B_e] at hlo hhi
      rw [abs_le]
      exact ⟨by linarith [(hblk_bd i).2], by linarith [(hblk_bd i).1]⟩
  have hKs_union_cl : IsClosed (⋃ i, K_supp i) := hKs_lf.isClosed_iUnion fun i => (hKs_cpt i).isClosed
  -- Glue `F_out` and `X_out` across the pairwise-disjoint open boxes `W₀ i`!
  let F_out : M → ℝ := fun x => if h : ∃ i, x ∈ W₀ i then F_new h.choose x else F₂ x
  let X_out_fun : (x : M) → TangentSpace (𝓘(ℝ, Euc5)) x :=
    fun x => if h : ∃ i, x ∈ W₀ i then (X_new h.choose).toFun x else X.toFun x
  have hFout_W₀ : ∀ i, ∀ x ∈ W₀ i, F_out x = F_new i x := fun i x hx => by
    have hex : ∃ k, x ∈ W₀ k := ⟨i, hx⟩
    simp only [F_out, hex, ↓reduceDIte]
    have heq : hex.choose = i := by
      by_contra hne; exact Set.disjoint_left.mp (hW₀_pw hne) hex.choose_spec hx
    rw [heq]
  have hXout_W₀ : ∀ i, ∀ x ∈ W₀ i, X_out_fun x = (X_new i).toFun x := fun i x hx => by
    have hex : ∃ k, x ∈ W₀ k := ⟨i, hx⟩
    simp only [X_out_fun, hex, ↓reduceDIte]
    have heq : hex.choose = i := by
      by_contra hne; exact Set.disjoint_left.mp (hW₀_pw hne) hex.choose_spec hx
    rw [heq]
  have hFout_outK : ∀ x ∉ ⋃ i, K_supp i, F_out x = F₂ x := fun x hx => by
    by_cases hex : ∃ i, x ∈ W₀ i
    · rcases hex with ⟨i, hi⟩
      rw [hFout_W₀ i x hi, hFn_out i x fun hmem => hx (Set.mem_iUnion.mpr ⟨i, hmem⟩)]
    · simp only [F_out, hex, ↓reduceDIte]
  have hXout_outK : ∀ x ∉ ⋃ i, K_supp i, X_out_fun x = X.toFun x := fun x hx => by
    by_cases hex : ∃ i, x ∈ W₀ i
    · rcases hex with ⟨i, hi⟩
      rw [hXout_W₀ i x hi, hXn_out i x fun hmem => hx (Set.mem_iUnion.mpr ⟨i, hmem⟩)]
    · simp only [X_out_fun, hex, ↓reduceDIte]
  have hFout_evW₀ : ∀ i, ∀ x ∈ W₀ i, F_out =ᶠ[𝓝 x] F_new i := fun i x hx =>
    Filter.eventually_of_mem ((hW₀_open i).mem_nhds hx) fun y hy => hFout_W₀ i y hy
  have hFout_evout : ∀ x ∉ ⋃ i, K_supp i, F_out =ᶠ[𝓝 x] F₂ := fun x hx =>
    Filter.eventually_of_mem (hKs_union_cl.isOpen_compl.mem_nhds hx) fun y hy => hFout_outK y hy
  have hXout_evW₀ : ∀ i, ∀ x ∈ W₀ i, X_out_fun =ᶠ[𝓝 x] (X_new i).toFun := fun i x hx =>
    Filter.eventually_of_mem ((hW₀_open i).mem_nhds hx) fun y hy => hXout_W₀ i y hy
  have hXout_evout : ∀ x ∉ ⋃ i, K_supp i, X_out_fun =ᶠ[𝓝 x] X.toFun := fun x hx =>
    Filter.eventually_of_mem (hKs_union_cl.isOpen_compl.mem_nhds hx) fun y hy => hXout_outK y hy
  have hFout_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F_out := fun x => by
    by_cases hx : ∃ i, x ∈ W₀ i
    · rcases hx with ⟨i, hi⟩; exact (hFn_sm i x).congr_of_eventuallyEq (hFout_evW₀ i x hi)
    · have hnotK : x ∉ ⋃ i, K_supp i := fun h => by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h; exact hx ⟨i, hKs_W₀ i hi⟩
      exact (hF₂_sm x).congr_of_eventuallyEq (hFout_evout x hnotK)
  let X_out : SmoothVectorField 5 M :=
    { toFun := X_out_fun
      smooth_chartVec := fun e he z hz => by
        by_cases hW : ∃ i, e.symm z ∈ W₀ i
        · rcases hW with ⟨i, hi⟩
          have hpre_open : IsOpen (e.target ∩ e.symm ⁻¹' W₀ i) :=
            e.continuousOn_symm.isOpen_inter_preimage e.open_target (hW₀_open i)
          have hev : chartVec e X_out_fun =ᶠ[𝓝 z] chartVec e (X_new i).toFun :=
            Filter.eventually_of_mem (hpre_open.mem_nhds ⟨hz, hi⟩) fun w hw => by
              unfold chartVec; rw [hXout_W₀ i (e.symm w) hw.2]
          exact (((X_new i).smooth_chartVec e he).contDiffAt (e.open_target.mem_nhds hz)).congr_of_eventuallyEq hev
            |>.contDiffWithinAt
        · have hnotK : e.symm z ∉ ⋃ i, K_supp i := fun h => by
            obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h; exact hW ⟨i, hKs_W₀ i hi⟩
          have hpre_open : IsOpen (e.target ∩ e.symm ⁻¹' (⋃ i, K_supp i)ᶜ) :=
            e.continuousOn_symm.isOpen_inter_preimage e.open_target hKs_union_cl.isOpen_compl
          have hev : chartVec e X_out_fun =ᶠ[𝓝 z] chartVec e X.toFun :=
            Filter.eventually_of_mem (hpre_open.mem_nhds ⟨hz, hnotK⟩) fun w hw => by
              unfold chartVec; rw [hXout_outK (e.symm w) hw.2]
          exact ((X.smooth_chartVec e he).contDiffAt (e.open_target.mem_nhds hz)).congr_of_eventuallyEq hev
            |>.contDiffWithinAt }
  have hXout_lie_W₀ : ∀ i, ∀ x ∈ W₀ i, X_out.lieDeriv F_out x = (X_new i).lieDeriv (F_new i) x := fun i x hx => by
    unfold SmoothVectorField.lieDeriv
    change mfderivReal 5 F_out x (X_out_fun x) = _
    rw [hXout_W₀ i x hx, mfderivReal_congr_of_eventuallyEq (hFout_evW₀ i x hx)]
  have hXout_lie_outK : ∀ x ∉ ⋃ i, K_supp i, X_out.lieDeriv F_out x = X.lieDeriv F₂ x := fun x hx => by
    unfold SmoothVectorField.lieDeriv
    change mfderivReal 5 F_out x (X_out_fun x) = _
    rw [hXout_outK x hx, mfderivReal_congr_of_eventuallyEq (hFout_evout x hx)]
  have hFout_bounds : ∀ x, -(1 / 2 : ℝ) < F_out x ∧ F_out x < 11 / 2 := fun x => by
    by_cases hK : x ∈ ⋃ i, K_supp i
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hK
      rw [hFout_W₀ i x (hKs_W₀ i hi)]
      have h1 := hFn_ab i x hi
      exact ⟨by dsimp [a_b, w_b] at h1; linarith [(hlohi_055_099 i).1, hwb_pos i],
        by dsimp [b_b, w_b] at h1; linarith [(hlohi_055_099 i).2, hwb_pos i]⟩
    · rw [hFout_outK x hK]; exact hF₂_bounds x
  have hXout_nn : ∀ x, 0 ≤ X_out.lieDeriv F_out x := fun x => by
    by_cases hW : ∃ i, x ∈ W₀ i
    · rcases hW with ⟨i, hi⟩; rw [hXout_lie_W₀ i x hi]; exact hXn_nn i x
    · have hnotK : x ∉ ⋃ i, K_supp i := fun h => by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h; exact hW ⟨i, hKs_W₀ i hi⟩
      rw [hXout_lie_outK x hnotK]; exact hF₂_nn x
  have hFout_crit_W₀ : ∀ i, ∀ x ∈ W₀ i, ¬ IsCriticalPt 5 F_out x := fun i x hx hc => by
    have hEq : IsCriticalPt 5 F_out x ↔ IsCriticalPt 5 (F_new i) x := by
      exact isCriticalPt_congr_of_eventuallyEq (hFout_evW₀ i x hx)
    exact hFn_ncritW₀ i x hx (hEq.mp hc)
  have hFout_crit_outK : ∀ x ∉ ⋃ i, K_supp i, IsCriticalPt 5 F_out x ↔ IsCriticalPt 5 F₂ x := fun x hx => by
    exact isCriticalPt_congr_of_eventuallyEq (hFout_evout x hx)
  have hXout_pos : ∀ x, 0 < X_out.lieDeriv F_out x ↔ ¬ IsCriticalPt 5 F_out x := fun x => by
    by_cases hW : ∃ i, x ∈ W₀ i
    · rcases hW with ⟨i, hi⟩
      rw [hXout_lie_W₀ i x hi]
      exact ⟨fun _ => hFout_crit_W₀ i x hi, fun _ => hXn_posW₀ i x hi⟩
    · have hnotK : x ∉ ⋃ i, K_supp i := fun h => by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h; exact hW ⟨i, hKs_W₀ i hi⟩
      rw [hXout_lie_outK x hnotK, hFout_crit_outK x hnotK]
      exact hF₂_pos x
  have hFout_crit : ∀ x, IsCriticalPt 5 F_out x ↔ IsCriticalPt 5 F x ∧ (∀ i, x ≠ p i) ∧ (∀ i, x ≠ q i) := fun x => by
    constructor
    · intro hc
      have hnotW : ∀ i, x ∉ W₀ i := fun i hi => hFout_crit_W₀ i x hi hc
      have hnotK : x ∉ ⋃ i, K_supp i := fun h => by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h; exact hnotW i (hKs_W₀ i hi)
      exact ⟨(hF₂_crit x).mp ((hFout_crit_outK x hnotK).mp hc),
        fun i heq => hnotW i (heq ▸ hp_in_W₀ i), fun i heq => hnotW i (heq ▸ hq_in_W₀ i)⟩
    · rintro ⟨hc, hnp, hnq⟩
      have hnotW : ∀ i, x ∉ W₀ i := fun i hi => by
        rcases honly_crit i x hi.1 hi.2.1 hi.2.2.1 hi.2.2.2 ((hF₂_crit x).mpr hc) with rfl | rfl
        · exact hnp i rfl
        · exact hnq i rfl
      have hnotK : x ∉ ⋃ i, K_supp i := fun h => by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h; exact hnotW i (hKs_W₀ i hi)
      exact (hFout_crit_outK x hnotK).mpr ((hF₂_crit x).mpr hc)
  have hFout_morse : IsMorse 5 F_out := fun x _ hc => by
    have hnotW : ∀ i, x ∉ W₀ i := fun i hi => hFout_crit_W₀ i x hi hc
    have hnotK : x ∉ ⋃ i, K_supp i := fun h => by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h; exact hnotW i (hKs_W₀ i hi)
    have hnd₂ := hF₂_morse x (Set.mem_univ x) ((hFout_crit_outK x hnotK).mp hc)
    have hev_loc : localRep 5 F_out x =ᶠ[𝓝 (extChartAt (𝓘(ℝ, Euc5)) x x)] localRep 5 F₂ x := by
      unfold localRep
      have hcont : ContinuousAt (extChartAt (𝓘(ℝ, Euc5)) x).symm (extChartAt (𝓘(ℝ, Euc5)) x x) :=
        (continuousOn_extChartAt_symm x).continuousAt (extChartAt_target_mem_nhds x)
      have hev := hFout_evout x hnotK
      rw [← (extChartAt (𝓘(ℝ, Euc5)) x).left_inv (mem_extChartAt_source x)] at hev
      exact hcont.eventually hev
    refine ⟨hc, ?_⟩
    have hfd1 : fderiv ℝ (localRep 5 F_out x) =ᶠ[𝓝 (extChartAt (𝓘(ℝ, Euc5)) x x)] fderiv ℝ (localRep 5 F₂ x) :=
      hev_loc.fderiv
    rw [hfd1.fderiv_eq]
    exact hnd₂.2
  have hFout_evother : ∀ x, IsCriticalPt 5 F x → (∀ i, x ≠ p i) → (∀ i, x ≠ q i) →
      F_out =ᶠ[𝓝 x] F ∧ X_out.toFun =ᶠ[𝓝 x] X.toFun := fun x hc hnp hnq => by
    have hnotW : ∀ i, x ∉ W₀ i := fun i hi => by
      rcases honly_crit i x hi.1 hi.2.1 hi.2.2.1 hi.2.2.2 ((hF₂_crit x).mpr hc) with rfl | rfl
      · exact hnp i rfl
      · exact hnq i rfl
    have hnotK : x ∉ ⋃ i, K_supp i := fun h => by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h; exact hnotW i (hKs_W₀ i hi)
    exact ⟨(hFout_evout x hnotK).trans (hF₂_evother x hc hnp hnq), hXout_evout x hnotK⟩
  have hFout_lo : ∀ x, F x ≤ 0.45 → F_out x = F x ∧ X_out.toFun x = X.toFun x := fun x hx => by
    have hnotK : x ∉ ⋃ i, K_supp i := fun h => by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      have h1 := (hKs_W₀ i hi).1
      rw [hF₂_lo x hx] at h1
      have hli : lo i = a_b i - δ_b i := by dsimp [a_b, δ_b, w_b]; ring
      linarith [(hlohi_055_099 i).1]
    exact ⟨(hFout_outK x hnotK).trans (hF₂_lo x hx), hXout_outK x hnotK⟩
  have hFout_hi : ∀ x, 2.50 ≤ F x → F_out x = F x ∧ X_out.toFun x = X.toFun x := fun x hx => by
    have hnotK : x ∉ ⋃ i, K_supp i := fun h => by
      obtain ⟨i, hmemi⟩ := Set.mem_iUnion.mp h
      have h1 := (hKs_W₀ i hmemi).2.1
      rw [hF₂_hi x hx] at h1
      have hhi : hi i = b_b i + δ_b i := by dsimp [b_b, δ_b, w_b]; ring
      linarith [(hlohi_055_099 i).2]
    exact ⟨(hFout_outK x hnotK).trans (hF₂_hi x hx), hXout_outK x hnotK⟩
  have hFout_Kavoid : ∀ x ∈ K_avoid, F_out x = F x ∧ X_out.toFun x = X.toFun x := fun x hx => by
    have hF₁x : F₁ x = F x := hF₁_out x fun i hi => Set.disjoint_left.mp (hTp_Kavoid i) hi hx
    have hF₂x : F₂ x = F x := (hF₂_out x fun i hi => Set.disjoint_left.mp (hTq_Kavoid i) hi hx).trans hF₁x
    have hnotK : x ∉ ⋃ i, K_supp i := fun h => by
      obtain ⟨i, hmemi⟩ := Set.mem_iUnion.mp h
      have hW := hKs_W₀ i hmemi
      have hli : lo i = a_b i - δ_b i := by dsimp [a_b, δ_b, w_b]; ring
      have hhi : hi i = b_b i + δ_b i := by dsimp [b_b, δ_b, w_b]; ring
      rcases hKavoid_F x hx with hle | hge
      · have hw := hW.1; rw [hF₂x] at hw; linarith [(hlohi_055_099 i).1]
      · have hw := hW.2.1; rw [hF₂x] at hw; linarith [(hlohi_055_099 i).2]
    exact ⟨(hFout_outK x hnotK).trans hF₂x, hXout_outK x hnotK⟩
  -- Global uniform radial spread via `w2_spread_of_height_scheduled_gap_blocks` on `(F_out, X_out)`!
  let c_pad : ℕ → ℝ := fun j =>
    if j = 0 then -(1 / 2 : ℝ) else if j ≤ q_e + 1 then c_e (j - 1) else (11 / 2 : ℝ)
  have hcpad_mono : Monotone c_pad := fun j₁ j₂ h12 => by
    dsimp only [c_pad]
    split_ifs with h1 h2 h3 h4 h5
    · exact le_rfl
    · have := hce_strict.monotone (Nat.zero_le (j₂ - 1)); rw [hce_0] at this; linarith
    · norm_num
    · omega
    · exact hce_strict.monotone (by omega)
    · have := hce_strict.monotone (show j₁ - 1 ≤ q_e by omega); rw [hce_end] at this; linarith
    · omega
    · omega
    · exact le_rfl
  let K_pad : ℕ → ℕ → Set M := fun j m =>
    if j = 0 then ∅
    else if j ≤ q_e then ⋃ i ∈ I_blk (j - 1) m, K_supp i
    else ∅
  let A_pad : ℕ → ℕ → ℝ := fun j m => if j = 0 then A_e 0 m else A_e (j - 1) m
  let B_pad : ℕ → ℕ → ℝ := fun j m => if j = 0 then B_e 0 m else B_e (j - 1) m
  let R_out : ℝ := (((q_e + 1 : ℕ) : ℝ) + 1) * ((2 * d_canc + 5) + 2 * R_old)
  have hRout_nn : 0 ≤ R_out := by dsimp [R_out, d_canc]; positivity
  have hXout_spread : ∀ a_t b_t, a_t ≤ b_t → ∀ γ : ℝ → M, IsPosCollinearCurve X_out γ a_t b_t →
      |r_sm (γ b_t) - r_sm (γ a_t)| ≤ R_out := by
    refine w2_spread_of_height_scheduled_gap_blocks hr_sm hFout_sm hR_old (L := 2 * d_canc + 5)
      (by dsimp [d_canc]; linarith) hXout_nn hX_spread (q_e + 1) c_pad hcpad_mono
      (fun x => ⟨by simpa [c_pad] using (hFout_bounds x).1.le, by
        have h1 : ¬ (q_e + 1 + 1 = 0) := by omega
        have h2 : ¬ (q_e + 1 + 1 ≤ q_e + 1) := by omega
        simpa [c_pad, h1, h2] using (hFout_bounds x).2.le⟩)
      K_pad A_pad B_pad
      (fun j m => by dsimp [A_pad, B_pad]; split_ifs <;> exact hAB_le _ _)
      (fun j m => by dsimp [A_pad, B_pad]; split_ifs <;> exact hAB_width _ _)
      (fun j m => by dsimp [A_pad, B_pad]; split_ifs <;> exact hAB_gap _ _)
      (fun j m x hx => by
        dsimp only [K_pad, A_pad, B_pad] at hx ⊢
        split_ifs at hx with h0 hle
        · exact False.elim hx
        · simp only [h0, ↓reduceIte]
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
          obtain ⟨hmem, hxK⟩ := Set.mem_iUnion.mp hi
          have hW := hKs_W₀ i hxK
          have hpair := hW.2.2
          change A_e (col_e i).1 (rw_e i) < r_sm x ∧ r_sm x < B_e (col_e i).1 (rw_e i) at hpair
          exact hmem.1 ▸ hmem.2 ▸ hpair
        · exact False.elim hx)
      (fun j hj x hlo_x hhi_x hout => by
        apply hXout_outK
        intro hmem
        obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hmem
        have hFx_ab := hFn_ab i x hxi
        rw [← hFout_W₀ i x (hKs_W₀ i hxi)] at hFx_ab
        have hbd := hlohi_bd i
        have h055 := hlohi_055_099 i
        have hFx_lo : lo i < F_out x := by dsimp [a_b, w_b] at hFx_ab; linarith [hwb_pos i]
        have hFx_hi : F_out x < hi i := by dsimp [b_b, w_b] at hFx_ab; linarith [hwb_pos i]
        by_cases hj0 : j = 0
        · subst hj0
          have h1 : c_pad 1 = 0.55 := by simp [c_pad, hce_0]
          rw [h1] at hhi_x; linarith [h055.1]
        · by_cases hjq : j ≤ q_e
          · have hlo_eq : c_pad j = c_e (j - 1) := by
              have : j ≤ q_e + 1 := by omega
              simp [c_pad, hj0, this]
            have hhi_eq : c_pad (j + 1) = c_e j := by
              have h1 : j + 1 ≠ 0 := by omega
              have h2 : j + 1 ≤ q_e + 1 := by omega
              simp [c_pad, h2]
            rw [hlo_eq] at hlo_x; rw [hhi_eq] at hhi_x
            have hcol_eq : (col_e i).1 = j - 1 := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have hle := hce_strict.monotone (Nat.succ_le_of_lt hlt)
                linarith [hbd.2.2]
              · have hle : c_e j ≤ c_e (col_e i).1 := hce_strict.monotone (by omega)
                linarith [hbd.1]
            have hmem_pad : x ∈ K_pad j (rw_e i) := by
              dsimp only [K_pad]; rw [ite_eq_right hj0, ite_eq_left hjq]
              exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨⟨hcol_eq, rfl⟩, hxi⟩⟩
            exact hout (rw_e i) hmem_pad
          · have hj_eq : j = q_e + 1 := by omega
            subst hj_eq
            have h1 : c_pad (q_e + 1) = 0.99 := by
              have h0 : q_e + 1 ≠ 0 := by omega
              simp [c_pad, hce_end]
            rw [h1] at hlo_x; linarith [h055.2])
  exact ⟨F_out, X_out, R_out, hRout_nn, hFout_sm, hFout_morse, hFout_bounds,
    hXout_nn, hXout_pos, hFout_crit, hFout_evother, hFout_lo, hFout_hi, hFout_Kavoid, hXout_spread⟩

end DirectedLowerAndCancel

#print axioms w2_swarm_directed_lower_and_cancel_5d

end Poincare4DModern.Outer.Close6
