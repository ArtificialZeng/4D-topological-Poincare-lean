import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildATap_01C1_OuterBlendAndShellDisj4D

/-!
# Frontier #3 `Sub2.5` `ChildA` Taper — Module 01C2: Radial Cone Derivative & Global 2D Core Injectivity
(`BKKPR15_16Stage4_SwarmP1AF3_ChildATap_01C2_PhiBlendDerivAndCoreInj4D`)

Proves two key analytic engines on the outer blend `childATap_PhiBlend` / `childATap_Q_out`:

1. **`childATap_PhiBlend_deriv_r_bounds`**: uniform radial cone derivative estimate
   `P > 0`, `P ≤ ⟪θ, fst (∂_r PhiBlend)⟫`, `‖∂_r PhiBlend‖ ≤ (M_H / a_min) * P` on ALL `r ∈ [29/32, 1]`.
2. **`childATap_Q_out_core_norm_gt`**: strict cross-zone radial separation
   `childA_lam c_Lam (29/32) < ‖fst (Q_out (u, 0))‖` for every `29/32 < ‖u‖ ≤ 1`.
3. **`childATap_Q_out_core_inj`**: global 2D core injectivity of `u ↦ fst (Q_out (u, 0))` on ALL of
   `{29/32 ≤ ‖u‖ ≤ 1}` via radial cone monotonicity + geodesic angular Lipschitz perturbation
   (zero integrals, zero second derivatives, zero `ρ_v`-telescoping!).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace

section ChildATapPhiBlendAndCoreInj

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma childATap_01c2_norm_euc2Prod_zero {θ : Euc 2} (hθ : ‖θ‖ = 1) :
    ‖euc2ProdToEuc4 (θ, (0 : Euc 2))‖ = 1 := by
  have hsq : ‖euc2ProdToEuc4 (θ, (0 : Euc 2))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    have h := EuclideanSpace.norm_sq_eq θ; rw [hθ, one_pow, Fin.sum_univ_two] at h
    simp only [euc2ProdToEuc4, mkEuc4, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Real.norm_eq_abs, sq_abs] at h ⊢
    linarith only [h]
  nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (θ, (0 : Euc 2)))]

omit [SecondCountableTopology M] in
/-- **Uniform Radial Cone Estimate for `childATap_PhiBlend`** on ALL `r ∈ [29/32, 1]`:
produces `v_r = ∂_r PhiBlend` and `P > 0` with `P ≤ ⟪θ, fst v_r⟫` and `‖v_r‖ ≤ (M_H / a_min) * P`. -/
lemma childATap_PhiBlend_deriv_r_bounds
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    {tr : S2BCollarTransition G V_inj C_opp (!isB)}
    (cb : ChildATapCollarBounds tr)
    {ε_s ε_t0 c_Lam : ℝ}
    (hεs : 0 < ε_s) (hεt0 : 0 < ε_t0) (hεt0_le : ε_t0 ≤ ε_s / 16)
    (hc0 : 0 < c_Lam) (ht_δH : ε_s + 4 * ε_t0 ≤ cb.δ_H)
    (ht_cLam : cb.M_H * (ε_s + 4 * ε_t0) ≤ c_Lam / 64)
    {θ w : Euc 2} (hθ : ‖θ‖ = 1) (hw : ‖w‖ ≤ 15 / 16)
    {r : ℝ} (hr0 : 29 / 32 ≤ r) (hr1 : r ≤ 1) :
    ∃ v_r : Euc4,
      HasDerivAt (fun s => childATap_PhiBlend tr ε_s ε_t0 c_Lam s θ w) v_r r ∧
      ∃ P : ℝ, 0 < P ∧ P ≤ ⟪θ, euc4FstCLM v_r⟫ ∧ ‖v_r‖ ≤ (cb.M_H / cb.a_min) * P := by
  set t := childATap_tProf ε_s ε_t0 r 0
  set dt := deriv (fun s => childATap_tProf ε_s ε_t0 s 0) r
  set β := childATap_beta r
  set dβ := deriv childATap_beta r
  set lam_r := 1 - c_Lam * (61 / 64 - r)
  have htb := childATap_tProf_bounds hεs hεt0 hεt0_le hr1 0
  have ht0 : 0 ≤ t := by linarith only [htb.1, hεs]
  have ht1 : t ≤ cb.δ_H := htb.2.trans ht_δH
  have hdom : ((θ, w), t) ∈ childATap_H_colDom tr := cb.hV_mem hθ hw ht0 ht1
  have hdH_diff : DifferentiableAt ℝ (childATap_H_col tr) ((θ, w), t) :=
    ((contDiffOn_childATap_H_col tr).contDiffAt
      ((isOpen_childATap_H_colDom tr).mem_nhds hdom)).differentiableAt (by simp)
  have hd_t : HasDerivAt (fun s => childATap_tProf ε_s ε_t0 s 0) dt r :=
    (((contDiff_childATap_tProf ε_s ε_t0).comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by simp) r).hasDerivAt
  have hd_H : HasDerivAt (fun s => childATap_H_col tr ((θ, w), childATap_tProf ε_s ε_t0 s 0))
      (dt • fderiv ℝ (childATap_H_col tr) ((θ, w), t) ((0, 0), 1)) r := by
    have h1 := hdH_diff.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_const r (θ, w)).prodMk hd_t)
    have hsm : ((0 : Euc 2 × Euc 2), dt) = dt • (((0 : Euc 2), (0 : Euc 2)), (1 : ℝ)) := by
      ext <;> simp
    rw [hsm, map_smul] at h1; exact h1
  have hd_β : HasDerivAt childATap_beta dβ r :=
    (contDiff_childATap_beta.differentiable (by simp) r).hasDerivAt
  have hd_P : HasDerivAt (fun s => euc2ProdToEuc4 ((1 - c_Lam * (61 / 64 - s)) • θ, w))
      (c_Lam • euc2ProdToEuc4 (θ, 0)) r := by
    have hlin : HasDerivAt (fun s : ℝ => 1 - c_Lam * (61 / 64 - s)) c_Lam r := by
      have h1 := (hasDerivAt_const r (1 : ℝ)).sub
        (((hasDerivAt_const r (61 / 64 : ℝ)).sub (hasDerivAt_id r)).const_mul c_Lam)
      convert h1 using 1
      · funext s; rfl
      · ring
    have h1 := euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt r
      ((hlin.smul_const θ).prodMk (hasDerivAt_const r w))
    have h2 : euc2ProdToEuc4CLM (c_Lam • θ, (0 : Euc 2)) = c_Lam • euc2ProdToEuc4 (θ, 0) := by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4CLM, euc2ProdToEuc4, mkEuc4]
    rwa [h2] at h1
  set vH := fderiv ℝ (childATap_H_col tr) ((θ, w), t) ((0, 0), 1)
  set Hpt := childATap_H_col tr ((θ, w), t)
  set Ppt := euc2ProdToEuc4 (lam_r • θ, w)
  have hd_Phi : HasDerivAt (fun s => childATap_PhiBlend tr ε_s ε_t0 c_Lam s θ w)
      (((1 - β) * (-dt)) • (-vH) + (β * c_Lam) • euc2ProdToEuc4 (θ, 0) + (-dβ) • (Hpt - Ppt)) r := by
    unfold childATap_PhiBlend
    have h1 := (((hasDerivAt_const r (1 : ℝ)).sub hd_β).smul hd_H).add (hd_β.smul hd_P)
    convert h1 using 1
    ext i
    simp only [β, Hpt, Ppt, lam_r, Pi.sub_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      PiLp.neg_apply, smul_eq_mul]
    ring
  refine ⟨_, hd_Phi, ?_⟩
  have hβ_b := childATap_beta_bounds r
  have hdt_np := deriv_childATap_tProf_r_nonpos (ε_s := ε_s) hεt0 hr1 0
  have hdβ_np := deriv_childATap_beta_nonpos r
  have ha_pos := cb.ha_pos
  have hC0_ge4 : (4 : ℝ) ≤ cb.M_H / cb.a_min := by
    rw [le_div_iff₀ ha_pos]; linarith only [cb.hM_ge4]
  have hDt_in := cb.hDt_inner hθ hw ht0 ht1
  have hDt_n := cb.hDt_norm hθ hw ht0 ht1
  have hDist := cb.hDist_le hθ hw ht0 ht1
  have hMt_le : cb.M_H * t ≤ c_Lam / 64 :=
    (mul_le_mul_of_nonneg_left htb.2 (by linarith only [cb.hM_ge1])).trans ht_cLam
  have hn1 := childATap_01c2_norm_euc2Prod_zero hθ
  by_cases hr236 : 236 / 256 < r
  · have hβ0 : β = 0 := childATap_beta_eq_zero hr236.le
    have hdβ0 : dβ = 0 := by
      have hev : childATap_beta =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hr236] with s hs; exact childATap_beta_eq_zero hs.le
      change deriv childATap_beta r = 0; rw [hev.deriv_eq, deriv_const]
    have hdt_neg : dt < 0 := deriv_childATap_tProf_r_neg (ε_s := ε_s) hεt0 (by linarith only [hr236]) hr1 0
    refine ⟨(-dt) * cb.a_min, by nlinarith only [hdt_neg, ha_pos], ?_, ?_⟩
    · rw [hβ0, hdβ0]; simp only [sub_zero, one_mul, zero_mul, neg_zero, zero_smul, add_zero,
        map_smul, map_neg, real_inner_smul_right, inner_neg_right]
      nlinarith only [hdt_neg, hDt_in]
    · rw [hβ0, hdβ0]; simp only [sub_zero, one_mul, zero_mul, neg_zero, zero_smul, add_zero,
        norm_smul, norm_neg, Real.norm_of_nonneg (show 0 ≤ -dt by linarith only [hdt_neg])]
      have hEq : (cb.M_H / cb.a_min) * ((-dt) * cb.a_min) = (-dt) * cb.M_H := by field_simp [ha_pos.ne']
      rw [hEq]; exact mul_le_mul_of_nonneg_left hDt_n (by linarith only [hdt_neg])
  · push Not at hr236
    have hP_pos : 0 < (1 - β) * (-dt) * cb.a_min + β * c_Lam + (-dβ) * (c_Lam / 64) := by
      have ht1_nn : 0 ≤ (1 - β) * (-dt) * cb.a_min :=
        mul_nonneg (mul_nonneg (by linarith only [hβ_b.2]) (by linarith only [hdt_np])) ha_pos.le
      have ht2_nn : 0 ≤ β * c_Lam := mul_nonneg hβ_b.1 hc0.le
      have ht3_nn : 0 ≤ (-dβ) * (c_Lam / 64) := mul_nonneg (by linarith only [hdβ_np]) (by linarith only [hc0])
      by_cases hr234 : r ≤ 234 / 256
      · have hβp : 0 < β := childATap_beta_pos (by linarith only [hr234])
        nlinarith only [ht1_nn, ht3_nn, hβp, hc0]
      · push Not at hr234
        have hβlt : β < 1 := childATap_beta_lt_one (by linarith only [hr234])
        have hdt_neg : dt < 0 := deriv_childATap_tProf_r_neg (ε_s := ε_s) hεt0 hr234 hr1 0
        have ht1_pos : 0 < (1 - β) * (-dt) * cb.a_min :=
          mul_pos (mul_pos (by linarith only [hβlt]) (by linarith only [hdt_neg])) ha_pos
        linarith only [ht1_pos, ht2_nn, ht3_nn]
    have hdiff_split : Hpt - Ppt = (1 - lam_r) • euc2ProdToEuc4 (θ, 0) + (Hpt - euc2ProdToEuc4 (θ, w)) := by
      have h1 : euc2ProdToEuc4 (θ, w) - Ppt = (1 - lam_r) • euc2ProdToEuc4 (θ, 0) := by
        ext i; fin_cases i <;> simp [Ppt, euc2ProdToEuc4, mkEuc4] <;> ring
      rw [← h1]; abel
    have hgap_lo : c_Lam / 32 ≤ 1 - lam_r := by dsimp only [lam_r]; nlinarith only [hr236, hc0]
    have hgap_hi : 1 - lam_r ≤ (3 / 64 : ℝ) * c_Lam := by dsimp only [lam_r]; nlinarith only [hr0, hc0]
    have h3_in : c_Lam / 64 ≤ ⟪θ, euc4FstCLM (Hpt - Ppt)⟫ := by
      rw [hdiff_split, map_add, map_smul, childATap_fst_euc2Prod_eq, inner_add_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hθ, one_pow, mul_one]
      have hcs := abs_real_inner_le_norm θ (euc4FstCLM (Hpt - euc2ProdToEuc4 (θ, w)))
      rw [hθ, one_mul] at hcs
      have hle := hcs.trans ((childATap_norm_fst_le _).trans (hDist.trans hMt_le))
      linarith only [hgap_lo, (abs_le.mp hle).1]
    have h3_n : ‖Hpt - Ppt‖ ≤ 4 * (c_Lam / 64) := by
      rw [hdiff_split]
      calc ‖(1 - lam_r) • euc2ProdToEuc4 (θ, 0) + (Hpt - euc2ProdToEuc4 (θ, w))‖
          ≤ ‖(1 - lam_r) • euc2ProdToEuc4 (θ, 0)‖ + ‖Hpt - euc2ProdToEuc4 (θ, w)‖ := norm_add_le _ _
        _ = (1 - lam_r) * 1 + ‖Hpt - euc2ProdToEuc4 (θ, w)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith only [hgap_lo, hc0]), hn1]
        _ ≤ (3 / 64 : ℝ) * c_Lam + c_Lam / 64 := by linarith only [hgap_hi, hDist, hMt_le]
        _ = 4 * (c_Lam / 64) := by ring
    refine ⟨(1 - β) * (-dt) * cb.a_min + β * c_Lam + (-dβ) * (c_Lam / 64), hP_pos, ?_, ?_⟩
    · rw [map_add, map_add, map_smul, map_smul, map_smul, map_neg, childATap_fst_euc2Prod_eq,
        inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq, hθ, one_pow, mul_one]
      have h1 : (1 - β) * (-dt) * cb.a_min ≤ (1 - β) * (-dt) * (-⟪θ, euc4FstCLM vH⟫) :=
        mul_le_mul_of_nonneg_left (by linarith only [hDt_in])
          (mul_nonneg (by linarith only [hβ_b.2]) (by linarith only [hdt_np]))
      have h3 : (-dβ) * (c_Lam / 64) ≤ (-dβ) * ⟪θ, euc4FstCLM (Hpt - Ppt)⟫ :=
        mul_le_mul_of_nonneg_left h3_in (by linarith only [hdβ_np])
      linarith only [h1, h3]
    · calc ‖((1 - β) * (-dt)) • (-vH) + (β * c_Lam) • euc2ProdToEuc4 (θ, 0) + (-dβ) • (Hpt - Ppt)‖
          ≤ ‖((1 - β) * (-dt)) • (-vH)‖ + ‖(β * c_Lam) • euc2ProdToEuc4 (θ, 0)‖ + ‖(-dβ) • (Hpt - Ppt)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ = (1 - β) * (-dt) * ‖vH‖ + (β * c_Lam) * 1 + (-dβ) * ‖Hpt - Ppt‖ := by
            rw [norm_smul, norm_smul, norm_smul, norm_neg, hn1,
              Real.norm_of_nonneg (mul_nonneg (show 0 ≤ 1 - β by linarith only [hβ_b.2]) (show 0 ≤ -dt by linarith only [hdt_np])),
              Real.norm_of_nonneg (mul_nonneg hβ_b.1 hc0.le),
              Real.norm_of_nonneg (show 0 ≤ -dβ by linarith only [hdβ_np])]
        _ ≤ (1 - β) * (-dt) * cb.M_H + β * c_Lam + (-dβ) * (4 * (c_Lam / 64)) := by
            have h1 := mul_le_mul_of_nonneg_left hDt_n
              (mul_nonneg (show 0 ≤ 1 - β by linarith only [hβ_b.2]) (show 0 ≤ -dt by linarith only [hdt_np]))
            have h3 := mul_le_mul_of_nonneg_left h3_n (show 0 ≤ -dβ by linarith only [hdβ_np])
            linarith only [h1, h3]
        _ ≤ (cb.M_H / cb.a_min) * ((1 - β) * (-dt) * cb.a_min + β * c_Lam + (-dβ) * (c_Lam / 64)) := by
            have hM1 : (cb.M_H / cb.a_min) * ((1 - β) * (-dt) * cb.a_min) = (1 - β) * (-dt) * cb.M_H := by
              field_simp [ha_pos.ne']
            have hM2 : β * c_Lam ≤ (cb.M_H / cb.a_min) * (β * c_Lam) := by
              nlinarith only [hC0_ge4, mul_nonneg hβ_b.1 hc0.le]
            have hM3 : (-dβ) * (4 * (c_Lam / 64)) ≤ (cb.M_H / cb.a_min) * ((-dβ) * (c_Lam / 64)) := by
              have hnn : 0 ≤ (-dβ) * (c_Lam / 64) := mul_nonneg (by linarith only [hdβ_np]) (by linarith only [hc0])
              nlinarith only [hC0_ge4, hnn]
            linarith only [hM1, hM2, hM3]

omit [SecondCountableTopology M] in
/-- **Cross-Zone Radial Separation**: for `29/32 < ‖u‖ ≤ 1`,
`childA_lam c_Lam (29/32) < ‖euc4FstCLM (childATap_Q_out ... (euc2ProdToEuc4 (u, 0)))‖`. -/
lemma childATap_Q_out_core_norm_gt
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    {tr : S2BCollarTransition G V_inj C_opp (!isB)}
    (cb : ChildATapCollarBounds tr)
    {τ φ s ε_s ε_t0 ε_t1 σ_tiny c_Lam : ℝ} {sgn : Bool}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1)
    (hτ : |τ| ≤ 1 / 32) (hs : |s| ≤ 1 / 64)
    (hc0 : 0 < c_Lam) (ht_δH : ε_s + 4 * ε_t0 ≤ cb.δ_H)
    (ht_cLam : cb.M_H * (ε_s + 4 * ε_t0) ≤ c_Lam / 64)
    {u : Euc 2} (hu0 : 29 / 32 < ‖u‖) (hu1 : ‖u‖ ≤ 1) :
    childA_lam c_Lam (29 / 32) <
      ‖euc4FstCLM (childATap_Q_out tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam (euc2ProdToEuc4 (u, 0)))‖ := by
  have hεt0_le : ε_t0 ≤ ε_s / 16 := hp.hεt0_le.trans hp.hεt1_le
  set θ' := childATap_unitDir φ u
  set w0 : Euc 2 := WithLp.toLp 2 ![8 * τ, 8 * s]
  have hθ' : ‖θ'‖ = 1 := norm_childATap_unitDir φ (norm_pos_iff.mp (by linarith only [hu0]))
  have hw0 : ‖w0‖ ≤ 15 / 16 := by
    have hsq : ‖w0‖ ^ 2 ≤ (15 / 16 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [w0, Real.norm_eq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h0 : |8 * τ| ≤ 1 / 4 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hτ]
      have h1 : |8 * s| ≤ 1 / 8 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hs]
      have h0sq := pow_le_pow_left₀ (abs_nonneg _) h0 2
      have h1sq := pow_le_pow_left₀ (abs_nonneg _) h1 2
      nlinarith only [h0sq, h1sq]
    nlinarith only [hsq, norm_nonneg w0]
  let f₁ : ℝ → ℝ := fun r => ⟪θ', euc4FstCLM (childATap_PhiBlend tr ε_s ε_t0 c_Lam r θ' w0)⟫
  have hf₁_d : ∀ r ∈ Set.Icc (29 / 32 : ℝ) 1, ∃ d : ℝ, HasDerivAt f₁ d r ∧ 0 < d := fun r hr => by
    obtain ⟨v_r, hv_d, P, hP_pos, hP_le, _⟩ :=
      childATap_PhiBlend_deriv_r_bounds cb hp.hεs0 hp.hεt0_pos hεt0_le hc0 ht_δH ht_cLam hθ' hw0 hr.1 hr.2
    refine ⟨⟪θ', euc4FstCLM v_r⟫, ?_, lt_of_lt_of_le hP_pos hP_le⟩
    exact ((innerSL ℝ θ').comp euc4FstCLM).hasFDerivAt.comp_hasDerivAt r hv_d
  have hstrict : StrictMonoOn f₁ (Set.Icc (29 / 32 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun r hr => let ⟨_, hd, _⟩ := hf₁_d r hr; hd.continuousAt.continuousWithinAt)
      (fun r hr => let ⟨_, hd, hpos⟩ := hf₁_d r (interior_subset hr); hd.deriv ▸ hpos)
  have hlt := hstrict ⟨le_rfl, by norm_num⟩ ⟨hu0.le, hu1⟩ hu0
  have hf₁_start : f₁ (29 / 32) = childA_lam c_Lam (29 / 32) := by
    dsimp only [f₁, childATap_PhiBlend]
    rw [childATap_beta_eq_one (by norm_num), sub_self, zero_smul, zero_add, one_smul,
      childATap_fst_euc2Prod_eq, real_inner_smul_right, real_inner_self_eq_norm_sq, hθ', one_pow,
      mul_one, childA_lam_linear (by norm_num)]
  rw [hf₁_start] at hlt
  rw [childATap_Q_out_eq_PhiBlend_at_zero_y]
  have hcs := le_trans (le_abs_self _) (abs_real_inner_le_norm θ'
    (euc4FstCLM (childATap_PhiBlend tr ε_s ε_t0 c_Lam ‖u‖ θ' w0)))
  rw [hθ', one_mul] at hcs
  exact hlt.trans_le hcs

omit [SecondCountableTopology M] in
private lemma childATap_01c2_ang_diff_le
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    {tr : S2BCollarTransition G V_inj C_opp (!isB)}
    (cb : ChildATapCollarBounds tr)
    {w0 θ₁ θ₂ : Euc 2} {t₂ : ℝ}
    (hθ₁ : ‖θ₁‖ = 1) (hθ₂ : ‖θ₂‖ = 1) (hw0 : ‖w0‖ ≤ 15 / 16)
    (ht2_0 : 0 ≤ t₂) (ht2_1 : t₂ ≤ cb.δ_H) :
    ‖(euc4FstCLM (childATap_H_col tr ((θ₂, w0), t₂)) - θ₂) -
      (euc4FstCLM (childATap_H_col tr ((θ₁, w0), t₂)) - θ₁)‖ ≤
      2 * (1 / (64 * (1 + cb.M_H / cb.a_min))) * ‖θ₂ - θ₁‖ := by
  set η : ℝ := 1 / (64 * (1 + cb.M_H / cb.a_min))
  let Δ : Euc 2 → Euc 2 := fun θ => euc4FstCLM (childATap_H_col tr ((θ, w0), t₂)) - θ
  obtain ⟨α, hα_le, hα_rot⟩ := childATap_unit_rot_angle hθ₁ hθ₂
  let γ : ℝ → Euc 2 := fun a => Δ (rotAngle2D a θ₁)
  have hγ_d : ∀ a : ℝ, HasDerivAt γ
      (euc4FstCLM (fderiv ℝ (childATap_H_col tr) ((rotAngle2D a θ₁, w0), t₂)
        ((childATap_perp2D (rotAngle2D a θ₁), 0), 0) -
        euc2ProdToEuc4 (childATap_perp2D (rotAngle2D a θ₁), 0))) a := fun a => by
    have hθa : ‖rotAngle2D a θ₁‖ = 1 := by rw [norm_rotAngle2D, hθ₁]
    have hdoma : ((rotAngle2D a θ₁, w0), t₂) ∈ childATap_H_colDom tr := cb.hV_mem hθa hw0 ht2_0 ht2_1
    have hdH : DifferentiableAt ℝ (childATap_H_col tr) ((rotAngle2D a θ₁, w0), t₂) :=
      ((contDiffOn_childATap_H_col tr).contDiffAt
        ((isOpen_childATap_H_colDom tr).mem_nhds hdoma)).differentiableAt (by simp)
    have hrot_d := childATap_hasDerivAt_rotAngle2D θ₁ a
    have h1 := (euc4FstCLM.hasFDerivAt.comp ((rotAngle2D a θ₁, w0), t₂) hdH.hasFDerivAt).comp_hasDerivAt a
      ((hrot_d.prodMk (hasDerivAt_const a w0)).prodMk (hasDerivAt_const a t₂))
    have h2 := h1.sub hrot_d
    convert h2 using 1
    · funext s; rfl
    · rw [map_sub, childATap_fst_euc2Prod_eq]; rfl
  have hγ_bound : ∀ a ∈ Set.Icc (min 0 α) (max 0 α),
      ‖euc4FstCLM (fderiv ℝ (childATap_H_col tr) ((rotAngle2D a θ₁, w0), t₂)
        ((childATap_perp2D (rotAngle2D a θ₁), 0), 0) -
        euc2ProdToEuc4 (childATap_perp2D (rotAngle2D a θ₁), 0))‖ ≤ η := fun a _ =>
    (childATap_norm_fst_le _).trans (cb.hDθ_near (by rw [norm_rotAngle2D, hθ₁]) hw0 ht2_0 ht2_1)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := γ) (C := η)
    (fun a _ => (hγ_d a).hasDerivWithinAt) hγ_bound (convex_Icc (min 0 α) (max 0 α))
    ⟨min_le_left 0 α, le_max_left 0 α⟩ ⟨min_le_right 0 α, le_max_right 0 α⟩
  have hγ0 : γ 0 = Δ θ₁ := by dsimp only [γ]; rw [rotAngle2D_zero]
  have hγα : γ α = Δ θ₂ := by dsimp only [γ]; rw [hα_rot]
  rw [hγ0, hγα, sub_zero, Real.norm_eq_abs] at hmvt
  have hη_nn : 0 ≤ η :=
    div_nonneg zero_le_one (mul_nonneg (by norm_num)
      (add_nonneg zero_le_one (div_nonneg (by linarith [cb.hM_ge1]) cb.ha_pos.le)))
  calc ‖Δ θ₂ - Δ θ₁‖ ≤ η * |α| := hmvt
    _ ≤ η * (2 * ‖θ₂ - θ₁‖) := mul_le_mul_of_nonneg_left hα_le hη_nn
    _ = 2 * η * ‖θ₂ - θ₁‖ := by ring

omit [SecondCountableTopology M] in
/-- **Global 2D Core Injectivity of `childATap_Q_out (·, 0)` on ALL of `{29/32 ≤ ‖u‖ ≤ 1}`**:
injective even on the first `Euc 2` component alone! -/
theorem childATap_Q_out_core_inj
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    {tr : S2BCollarTransition G V_inj C_opp (!isB)}
    (cb : ChildATapCollarBounds tr)
    {τ φ s ε_s ε_t0 ε_t1 σ_tiny c_Lam : ℝ} {sgn : Bool}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1)
    (hτ : |τ| ≤ 1 / 32) (hs : |s| ≤ 1 / 64)
    (hc0 : 0 < c_Lam) (hc_inj : c_Lam ≤ 1 / (16 * (1 + cb.M_H / cb.a_min) ^ 2))
    (ht_δH : ε_s + 4 * ε_t0 ≤ cb.δ_H)
    (ht_cLam : cb.M_H * (ε_s + 4 * ε_t0) ≤ c_Lam / 64) :
    Set.InjOn
      (fun u : Euc 2 => euc4FstCLM (childATap_Q_out tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam (euc2ProdToEuc4 (u, 0))))
      {u : Euc 2 | 29 / 32 ≤ ‖u‖ ∧ ‖u‖ ≤ 1} := by
  have hεt0_le : ε_t0 ≤ ε_s / 16 := hp.hεt0_le.trans hp.hεt1_le
  set C0 : ℝ := cb.M_H / cb.a_min
  set η : ℝ := 1 / (64 * (1 + C0))
  have hC0_ge4 : (4 : ℝ) ≤ C0 := by dsimp only [C0]; rw [le_div_iff₀ cb.ha_pos]; linarith only [cb.hM_ge4]
  have hc_half : c_Lam ≤ 1 / 2 := by
    have hden : (2 : ℝ) ≤ 16 * (1 + C0) ^ 2 := by nlinarith only [hC0_ge4]
    exact hc_inj.trans ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith only [hden]))
  set w0 : Euc 2 := WithLp.toLp 2 ![8 * τ, 8 * s]
  have hw0 : ‖w0‖ ≤ 15 / 16 := by
    have hsq : ‖w0‖ ^ 2 ≤ (15 / 16 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [w0, Real.norm_eq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h0 : |8 * τ| ≤ 1 / 4 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hτ]
      have h1 : |8 * s| ≤ 1 / 8 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hs]
      nlinarith only [pow_le_pow_left₀ (abs_nonneg _) h0 2, pow_le_pow_left₀ (abs_nonneg _) h1 2]
    nlinarith only [hsq, norm_nonneg w0]
  -- WLOG `‖u₁‖ ≤ ‖u₂‖`.
  suffices hwlog : ∀ u₁ u₂ : Euc 2, 29 / 32 ≤ ‖u₁‖ → ‖u₁‖ ≤ ‖u₂‖ → ‖u₂‖ ≤ 1 →
      euc4FstCLM (childATap_Q_out tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam (euc2ProdToEuc4 (u₁, 0))) =
      euc4FstCLM (childATap_Q_out tr τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam (euc2ProdToEuc4 (u₂, 0))) →
      u₁ = u₂ by
    intro u₁ hu₁ u₂ hu₂ hEq
    rcases le_total ‖u₁‖ ‖u₂‖ with hle | hle
    · exact hwlog u₁ u₂ hu₁.1 hle hu₂.2 hEq
    · exact (hwlog u₂ u₁ hu₂.1 hle hu₁.2 hEq.symm).symm
  intro u₁ u₂ hr1_lo hr12 hr2_hi hEq
  rw [childATap_Q_out_eq_PhiBlend_at_zero_y, childATap_Q_out_eq_PhiBlend_at_zero_y] at hEq
  set r₁ := ‖u₁‖; set r₂ := ‖u₂‖
  set θ₁ := childATap_unitDir φ u₁; set θ₂ := childATap_unitDir φ u₂
  have hr1_pos : 0 < r₁ := by linarith only [hr1_lo]
  have hr2_pos : 0 < r₂ := by linarith only [hr1_lo, hr12]
  have hθ₁ : ‖θ₁‖ = 1 := norm_childATap_unitDir φ (norm_pos_iff.mp hr1_pos)
  have hθ₂ : ‖θ₂‖ = 1 := norm_childATap_unitDir φ (norm_pos_iff.mp hr2_pos)
  let Gf : ℝ → Euc 2 → Euc 2 := fun r θ => euc4FstCLM (childATap_PhiBlend tr ε_s ε_t0 c_Lam r θ w0)
  have hG_eq : Gf r₁ θ₁ = Gf r₂ θ₂ := hEq
  -- Step 1: Radial cone monotonicity along `r ↦ Gf r θ₁` on `[r₁, r₂]`.
  let f₁ : ℝ → ℝ := fun r => ⟪θ₁, Gf r θ₁⟫
  let f₂ : ℝ → ℝ := fun r => ⟪childATap_perp2D θ₁, Gf r θ₁⟫
  have hf_d : ∀ r ∈ Set.Icc (29 / 32 : ℝ) 1, ∃ d₁ d₂ : ℝ,
      HasDerivAt f₁ d₁ r ∧ HasDerivAt f₂ d₂ r ∧ 0 < d₁ ∧ |d₂| ≤ C0 * d₁ := fun r hr => by
    obtain ⟨v_r, hv_d, P, hP_pos, hP_le, hv_n⟩ :=
      childATap_PhiBlend_deriv_r_bounds cb hp.hεs0 hp.hεt0_pos hεt0_le hc0 ht_δH ht_cLam hθ₁ hw0 hr.1 hr.2
    refine ⟨⟪θ₁, euc4FstCLM v_r⟫, ⟪childATap_perp2D θ₁, euc4FstCLM v_r⟫,
      ((innerSL ℝ θ₁).comp euc4FstCLM).hasFDerivAt.comp_hasDerivAt r hv_d,
      ((innerSL ℝ (childATap_perp2D θ₁)).comp euc4FstCLM).hasFDerivAt.comp_hasDerivAt r hv_d,
      lt_of_lt_of_le hP_pos hP_le, ?_⟩
    have hcs := abs_real_inner_le_norm (childATap_perp2D θ₁) (euc4FstCLM v_r)
    rw [norm_childATap_perp2D, hθ₁, one_mul] at hcs
    have h1 := hcs.trans ((childATap_norm_fst_le v_r).trans hv_n)
    have h2 : C0 * P ≤ C0 * ⟪θ₁, euc4FstCLM v_r⟫ := mul_le_mul_of_nonneg_left hP_le (by linarith only [hC0_ge4])
    linarith only [h1, h2]
  have hf₁_strict : StrictMonoOn f₁ (Set.Icc (29 / 32 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun r hr => let ⟨_, _, hd₁, _, _, _⟩ := hf_d r hr; hd₁.continuousAt.continuousWithinAt)
      (fun r hr => let ⟨_, _, hd₁, _, hpos, _⟩ := hf_d r (interior_subset hr); hd₁.deriv ▸ hpos)
  have hmono_sub : MonotoneOn (fun r => C0 * f₁ r - f₂ r) (Set.Icc r₁ r₂) :=
    monotoneOn_of_deriv_nonneg (convex_Icc r₁ r₂)
      (fun r hr => let ⟨_, _, hd₁, hd₂, _, _⟩ := hf_d r ⟨hr1_lo.trans hr.1, hr.2.trans hr2_hi⟩
        ((hd₁.const_mul C0).sub hd₂).continuousAt.continuousWithinAt)
      (fun r hr => let ⟨_, _, hd₁, hd₂, _, _⟩ := hf_d r ⟨hr1_lo.trans (interior_subset hr).1, (interior_subset hr).2.trans hr2_hi⟩
        ((hd₁.const_mul C0).sub hd₂).differentiableAt.differentiableWithinAt)
      (fun r hr => by
        obtain ⟨d₁, d₂, hd₁, hd₂, _, hle⟩ := hf_d r ⟨hr1_lo.trans (interior_subset hr).1, (interior_subset hr).2.trans hr2_hi⟩
        change 0 ≤ deriv ((fun y => C0 * f₁ y) - f₂) r
        rw [((hd₁.const_mul C0).sub hd₂).deriv]; linarith only [(abs_le.mp hle).2])
  have hmono_add : MonotoneOn (fun r => C0 * f₁ r + f₂ r) (Set.Icc r₁ r₂) :=
    monotoneOn_of_deriv_nonneg (convex_Icc r₁ r₂)
      (fun r hr => let ⟨_, _, hd₁, hd₂, _, _⟩ := hf_d r ⟨hr1_lo.trans hr.1, hr.2.trans hr2_hi⟩
        ((hd₁.const_mul C0).add hd₂).continuousAt.continuousWithinAt)
      (fun r hr => let ⟨_, _, hd₁, hd₂, _, _⟩ := hf_d r ⟨hr1_lo.trans (interior_subset hr).1, (interior_subset hr).2.trans hr2_hi⟩
        ((hd₁.const_mul C0).add hd₂).differentiableAt.differentiableWithinAt)
      (fun r hr => by
        obtain ⟨d₁, d₂, hd₁, hd₂, _, hle⟩ := hf_d r ⟨hr1_lo.trans (interior_subset hr).1, (interior_subset hr).2.trans hr2_hi⟩
        change 0 ≤ deriv ((fun y => C0 * f₁ y) + f₂) r
        rw [((hd₁.const_mul C0).add hd₂).deriv]; linarith only [(abs_le.mp hle).1])
  set Δf₁ : ℝ := f₁ r₂ - f₁ r₁
  have hΔf₁_nn : 0 ≤ Δf₁ := by
    have := hf₁_strict.monotoneOn ⟨hr1_lo, hr12.trans hr2_hi⟩ ⟨hr1_lo.trans hr12, hr2_hi⟩ hr12
    linarith only [this]
  have hΔf₂_le : |f₂ r₂ - f₂ r₁| ≤ C0 * Δf₁ := by
    have h1 := hmono_sub ⟨le_rfl, hr12⟩ ⟨hr12, le_rfl⟩ hr12
    have h2 := hmono_add ⟨le_rfl, hr12⟩ ⟨hr12, le_rfl⟩ hr12
    rw [abs_le]; constructor <;> linarith only [h1, h2]
  have hrad_diff_le : ‖Gf r₂ θ₁ - Gf r₁ θ₁‖ ≤ (1 + C0) * Δf₁ := by
    have hsq := childATap_norm_sq_ortho hθ₁ (Gf r₂ θ₁ - Gf r₁ θ₁)
    rw [inner_sub_right, inner_sub_right] at hsq
    have h2sq : (f₂ r₂ - f₂ r₁) ^ 2 ≤ (C0 * Δf₁) ^ 2 := by
      rw [← sq_abs (f₂ r₂ - f₂ r₁)]
      exact pow_le_pow_left₀ (abs_nonneg _) hΔf₂_le 2
    have hnsq : ‖Gf r₂ θ₁ - Gf r₁ θ₁‖ ^ 2 ≤ ((1 + C0) * Δf₁) ^ 2 := by
      nlinarith only [hsq, h2sq, hΔf₁_nn, hC0_ge4]
    have hnn : 0 ≤ (1 + C0) * Δf₁ := by nlinarith only [hC0_ge4, hΔf₁_nn]
    nlinarith only [hnsq, norm_nonneg (Gf r₂ θ₁ - Gf r₁ θ₁), hnn]
  -- Upper bound `Δf₁ < c_Lam`.
  have hΔf₁_lt : Δf₁ < c_Lam := by
    have hf₁_r2_lt : f₁ r₂ < 1 := by
      have htb2 := childATap_tProf_bounds hp.hεs0 hp.hεt0_pos hεt0_le hr2_hi 0
      have hH2 := cb.hFst_norm_le hθ₁ hw0 (by linarith only [htb2.1, hp.hεs0]) (htb2.2.trans ht_δH)
      have hβ2 := childATap_beta_bounds r₂
      have hcs := le_trans (le_abs_self _) (abs_real_inner_le_norm θ₁ (Gf r₂ θ₁))
      rw [hθ₁, one_mul] at hcs
      have hGf2_lt : ‖Gf r₂ θ₁‖ < 1 := by
        by_cases hr236 : 236 / 256 ≤ r₂
        · dsimp only [Gf, childATap_PhiBlend]
          rw [childATap_beta_eq_zero hr236, sub_zero, one_smul, zero_smul, add_zero]
          nlinarith only [hH2, htb2.1, cb.ha_pos, hp.hεs0]
        · push Not at hr236
          dsimp only [Gf, childATap_PhiBlend]
          rw [map_add, map_smul, map_smul, childATap_fst_euc2Prod_eq]
          have hlin_pos : 0 ≤ 1 - c_Lam * (61 / 64 - r₂) := by nlinarith only [hr1_lo, hr12, hc0, hc_half]
          have hlin_lt : 1 - c_Lam * (61 / 64 - r₂) < 1 := by nlinarith only [hr236, hc0]
          have hH_lt : ‖euc4FstCLM (childATap_H_col tr ((θ₁, w0), childATap_tProf ε_s ε_t0 r₂ 0))‖ < 1 := by
            nlinarith only [hH2, htb2.1, cb.ha_pos, hp.hεs0]
          calc ‖(1 - childATap_beta r₂) • euc4FstCLM (childATap_H_col tr ((θ₁, w0), childATap_tProf ε_s ε_t0 r₂ 0)) +
                  childATap_beta r₂ • ((1 - c_Lam * (61 / 64 - r₂)) • θ₁)‖
              ≤ ‖(1 - childATap_beta r₂) • euc4FstCLM (childATap_H_col tr ((θ₁, w0), childATap_tProf ε_s ε_t0 r₂ 0))‖ +
                  ‖childATap_beta r₂ • ((1 - c_Lam * (61 / 64 - r₂)) • θ₁)‖ := norm_add_le _ _
            _ = (1 - childATap_beta r₂) * ‖euc4FstCLM (childATap_H_col tr ((θ₁, w0), childATap_tProf ε_s ε_t0 r₂ 0))‖ +
                  childATap_beta r₂ * (1 - c_Lam * (61 / 64 - r₂)) := by
                rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith only [hβ2.2]),
                  Real.norm_of_nonneg hβ2.1, Real.norm_of_nonneg hlin_pos, hθ₁, mul_one]
            _ ≤ (1 - childATap_beta r₂) * max ‖euc4FstCLM (childATap_H_col tr ((θ₁, w0), childATap_tProf ε_s ε_t0 r₂ 0))‖ (1 - c_Lam * (61 / 64 - r₂)) +
                  childATap_beta r₂ * max ‖euc4FstCLM (childATap_H_col tr ((θ₁, w0), childATap_tProf ε_s ε_t0 r₂ 0))‖ (1 - c_Lam * (61 / 64 - r₂)) := by
                have hml := le_max_left ‖euc4FstCLM (childATap_H_col tr ((θ₁, w0), childATap_tProf ε_s ε_t0 r₂ 0))‖ (1 - c_Lam * (61 / 64 - r₂))
                have hmr := le_max_right ‖euc4FstCLM (childATap_H_col tr ((θ₁, w0), childATap_tProf ε_s ε_t0 r₂ 0))‖ (1 - c_Lam * (61 / 64 - r₂))
                nlinarith only [hβ2.1, hβ2.2, hml, hmr]
            _ = max ‖euc4FstCLM (childATap_H_col tr ((θ₁, w0), childATap_tProf ε_s ε_t0 r₂ 0))‖ (1 - c_Lam * (61 / 64 - r₂)) := by ring
            _ < 1 := max_lt hH_lt hlin_lt
      exact hcs.trans_lt hGf2_lt
    have hf₁_r1_ge : 1 - (3 / 64 : ℝ) * c_Lam ≤ f₁ r₁ := by
      have htb1 := childATap_tProf_bounds hp.hεs0 hp.hεt0_pos hεt0_le (hr12.trans hr2_hi) 0
      have hDist1 := cb.hDist_le hθ₁ hw0 (by linarith only [htb1.1, hp.hεs0]) (htb1.2.trans ht_δH)
      have hMt1 : cb.M_H * childATap_tProf ε_s ε_t0 r₁ 0 ≤ c_Lam / 64 :=
        (mul_le_mul_of_nonneg_left htb1.2 (by linarith only [cb.hM_ge1])).trans ht_cLam
      have hH1_in : 1 - c_Lam / 64 ≤ ⟪θ₁, euc4FstCLM (childATap_H_col tr ((θ₁, w0), childATap_tProf ε_s ε_t0 r₁ 0))⟫ := by
        have hcs := abs_real_inner_le_norm θ₁
          (euc4FstCLM (childATap_H_col tr ((θ₁, w0), childATap_tProf ε_s ε_t0 r₁ 0) - euc2ProdToEuc4 (θ₁, w0)))
        rw [hθ₁, one_mul] at hcs
        have hle := hcs.trans ((childATap_norm_fst_le _).trans (hDist1.trans hMt1))
        rw [map_sub, childATap_fst_euc2Prod_eq, inner_sub_right, real_inner_self_eq_norm_sq, hθ₁, one_pow] at hle
        linarith only [(abs_le.mp hle).1]
      have hβ1 := childATap_beta_bounds r₁
      dsimp only [f₁, Gf, childATap_PhiBlend]
      rw [map_add, map_smul, map_smul, childATap_fst_euc2Prod_eq, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hθ₁, one_pow, mul_one]
      have hlin1 : 1 - (3 / 64 : ℝ) * c_Lam ≤ 1 - c_Lam * (61 / 64 - r₁) := by nlinarith only [hr1_lo, hc0]
      nlinarith only [hβ1.1, hβ1.2, hH1_in, hlin1, hc0]
    linarith only [hf₁_r2_lt, hf₁_r1_ge, hc0]
  -- Step 2: Angular perturbation along `α ↦ Δ(rotAngle2D α θ₁)` at fixed `r₂`.
  set t₂ := childATap_tProf ε_s ε_t0 r₂ 0
  set β₂ := childATap_beta r₂
  set lam2 := 1 - c_Lam * (61 / 64 - r₂)
  set s₂ : ℝ := (1 - β₂) + β₂ * lam2
  have htb2 := childATap_tProf_bounds hp.hεs0 hp.hεt0_pos hεt0_le hr2_hi 0
  have ht2_0 : 0 ≤ t₂ := by linarith only [htb2.1, hp.hεs0]
  have ht2_1 : t₂ ≤ cb.δ_H := htb2.2.trans ht_δH
  have hβ2 := childATap_beta_bounds r₂
  have hs2_ge : 1 / 2 ≤ s₂ := by
    have hlam2_ge : 1 / 2 ≤ lam2 := by dsimp only [lam2]; nlinarith only [hr1_lo, hr12, hc0, hc_half]
    dsimp only [s₂]; nlinarith only [hβ2.1, hβ2.2, hlam2_ge]
  have hs2_le : s₂ ≤ 1 := by
    by_cases hr236 : 236 / 256 ≤ r₂
    · dsimp only [s₂]; rw [show β₂ = 0 from childATap_beta_eq_zero hr236]; norm_num
    · have hlam2_le : lam2 ≤ 1 := by dsimp only [lam2]; nlinarith only [hr236, hc0]
      dsimp only [s₂]; nlinarith only [hβ2.1, hβ2.2, hlam2_le]
  let Δ : Euc 2 → Euc 2 := fun θ => euc4FstCLM (childATap_H_col tr ((θ, w0), t₂)) - θ
  have hΔ_diff : ‖Δ θ₂ - Δ θ₁‖ ≤ 2 * η * ‖θ₂ - θ₁‖ :=
    childATap_01c2_ang_diff_le cb hθ₁ hθ₂ hw0 ht2_0 ht2_1
  -- Step 3: Compare `Gf r₂ θ₂ = Gf r₁ θ₁`.
  have hG_ang : Gf r₂ θ₂ - Gf r₂ θ₁ = s₂ • (θ₂ - θ₁) + (1 - β₂) • (Δ θ₂ - Δ θ₁) := by
    have hrep : ∀ θ : Euc 2, Gf r₂ θ = s₂ • θ + (1 - β₂) • Δ θ := fun θ => by
      dsimp only [Gf, childATap_PhiBlend, Δ, s₂]
      rw [map_add, map_smul, map_smul, childATap_fst_euc2Prod_eq, smul_sub, add_smul, smul_smul]
      abel
    ext i
    simp only [hrep, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have h2η_le : 2 * η ≤ 1 / 4 := by
    dsimp only [η]
    rw [show 2 * (1 / (64 * (1 + C0))) = 1 / (32 * (1 + C0)) by
      field_simp [show (1 + C0) ≠ 0 by linarith only [hC0_ge4]]; ring]
    rw [div_le_div_iff₀ (by linarith only [hC0_ge4]) (by norm_num)]; linarith only [hC0_ge4]
  have hθ_diff_le : ‖θ₂ - θ₁‖ ≤ 4 * (1 + C0) * Δf₁ := by
    have h1 : s₂ * ‖θ₂ - θ₁‖ ≤ ‖Gf r₂ θ₂ - Gf r₂ θ₁‖ + ‖(1 - β₂) • (Δ θ₂ - Δ θ₁)‖ := by
      have hsub : s₂ • (θ₂ - θ₁) = (Gf r₂ θ₂ - Gf r₂ θ₁) - (1 - β₂) • (Δ θ₂ - Δ θ₁) := by
        rw [hG_ang]; abel
      have htri := norm_sub_le (Gf r₂ θ₂ - Gf r₂ θ₁) ((1 - β₂) • (Δ θ₂ - Δ θ₁))
      rw [← hsub, norm_smul, Real.norm_of_nonneg (by linarith only [hs2_ge])] at htri
      exact htri
    have h2 : ‖Gf r₂ θ₂ - Gf r₂ θ₁‖ ≤ (1 + C0) * Δf₁ := by
      rw [← hG_eq, norm_sub_rev]; exact hrad_diff_le
    have h3 : ‖(1 - β₂) • (Δ θ₂ - Δ θ₁)‖ ≤ 2 * η * ‖θ₂ - θ₁‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith only [hβ2.2])]
      nlinarith only [hβ2.1, hβ2.2, hΔ_diff, norm_nonneg (Δ θ₂ - Δ θ₁)]
    nlinarith only [h1, h2, h3, hs2_ge, h2η_le, norm_nonneg (θ₂ - θ₁)]
  have hinner0 : 0 = Δf₁ - (1 / 2 : ℝ) * s₂ * ‖θ₂ - θ₁‖ ^ 2 + (1 - β₂) * ⟪θ₁, Δ θ₂ - Δ θ₁⟫ := by
    have h0 : (0 : Euc 2) = (Gf r₂ θ₁ - Gf r₁ θ₁) + (Gf r₂ θ₂ - Gf r₂ θ₁) := by
      have h1 : Gf r₂ θ₂ - Gf r₁ θ₁ = 0 := sub_eq_zero.mpr hG_eq.symm
      rw [← h1]; abel
    rw [hG_ang] at h0
    have hi := congrArg (fun v : Euc 2 => ⟪θ₁, v⟫) h0
    rw [inner_zero_right, inner_add_right, inner_add_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right] at hi
    have hsq_θ : ⟪θ₁, θ₂ - θ₁⟫ = -(1 / 2 : ℝ) * ‖θ₂ - θ₁‖ ^ 2 := by
      have h := norm_sub_sq_real θ₂ θ₁
      rw [hθ₁, hθ₂, real_inner_comm] at h
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hθ₁]; linarith only [h]
    rw [hsq_θ] at hi
    dsimp only [Δf₁, f₁]; linarith only [hi]
  have hterm_sq : (1 / 2 : ℝ) * s₂ * ‖θ₂ - θ₁‖ ^ 2 ≤ (1 / 2 : ℝ) * Δf₁ := by
    have hsq_le : ‖θ₂ - θ₁‖ ^ 2 ≤ (4 * (1 + C0) * Δf₁) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hθ_diff_le 2
    have hc_prod : 16 * (1 + C0) ^ 2 * c_Lam ≤ 1 := by
      have hden : 0 < 16 * (1 + C0) ^ 2 := by positivity
      have := (le_div_iff₀ hden).mp hc_inj; linarith only [this]
    have hstep1 : (1 / 2 : ℝ) * s₂ * ‖θ₂ - θ₁‖ ^ 2 ≤ 8 * (1 + C0) ^ 2 * Δf₁ ^ 2 := by
      nlinarith only [hs2_le, hsq_le, sq_nonneg ‖θ₂ - θ₁‖]
    have hstep2 : 8 * (1 + C0) ^ 2 * Δf₁ ^ 2 ≤ (1 / 2 : ℝ) * Δf₁ := by
      have h1 : 8 * (1 + C0) ^ 2 * Δf₁ ≤ 1 / 2 := by nlinarith only [hc_prod, hΔf₁_lt, hC0_ge4]
      nlinarith only [h1, hΔf₁_nn]
    linarith only [hstep1, hstep2]
  have hterm_err : |(1 - β₂) * ⟪θ₁, Δ θ₂ - Δ θ₁⟫| ≤ (1 / 8 : ℝ) * Δf₁ := by
    have hcs := abs_real_inner_le_norm θ₁ (Δ θ₂ - Δ θ₁)
    rw [hθ₁, one_mul] at hcs
    have h1 : |(1 - β₂) * ⟪θ₁, Δ θ₂ - Δ θ₁⟫| ≤ 2 * η * ‖θ₂ - θ₁‖ := by
      rw [abs_mul, abs_of_nonneg (by linarith only [hβ2.2])]
      have h2 := hcs.trans hΔ_diff
      nlinarith only [hβ2.1, hβ2.2, h2, abs_nonneg ⟪θ₁, Δ θ₂ - Δ θ₁⟫]
    have h8η : 2 * η * (4 * (1 + C0)) = 1 / 8 := by
      dsimp only [η]; field_simp [show (1 + C0) ≠ 0 by linarith only [hC0_ge4]]; ring
    have h2 : 2 * η * ‖θ₂ - θ₁‖ ≤ (1 / 8 : ℝ) * Δf₁ := by
      calc 2 * η * ‖θ₂ - θ₁‖ ≤ 2 * η * (4 * (1 + C0) * Δf₁) :=
            mul_le_mul_of_nonneg_left hθ_diff_le (show 0 ≤ 2 * η by positivity)
        _ = (2 * η * (4 * (1 + C0))) * Δf₁ := by ring
        _ = (1 / 8 : ℝ) * Δf₁ := by rw [h8η]
    exact h1.trans h2
  have hΔf₁_zero : Δf₁ = 0 := by linarith only [hinner0, hterm_sq, (abs_le.mp hterm_err).1, hΔf₁_nn]
  have hr_eq : r₁ = r₂ := by
    by_contra hne
    have hlt := hf₁_strict ⟨hr1_lo, hr12.trans hr2_hi⟩ ⟨hr1_lo.trans hr12, hr2_hi⟩ (lt_of_le_of_ne hr12 hne)
    dsimp only [Δf₁] at hΔf₁_zero; linarith only [hlt, hΔf₁_zero]
  have hθ_eq : θ₁ = θ₂ := by
    rw [hΔf₁_zero, mul_zero] at hθ_diff_le
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hθ_diff_le (norm_nonneg _)))).symm
  -- Recover `u₁ = u₂` from `‖u₁‖ = ‖u₂‖` and `rotAngle2D φ (-(r₁⁻¹ • u₁)) = rotAngle2D φ (-(r₂⁻¹ • u₂))`.
  have hrot_inv : ∀ α v, rotAngle2D (-α) (rotAngle2D α v) = v := fun α v => by
    have hcs := Real.cos_sq_add_sin_sq α
    ext i; fin_cases i
    · change Real.cos (-α) * (Real.cos α * v 0 - Real.sin α * v 1) -
        Real.sin (-α) * (Real.sin α * v 0 + Real.cos α * v 1) = v 0
      rw [Real.cos_neg, Real.sin_neg]; linear_combination v 0 * hcs
    · change Real.sin (-α) * (Real.cos α * v 0 - Real.sin α * v 1) +
        Real.cos (-α) * (Real.sin α * v 0 + Real.cos α * v 1) = v 1
      rw [Real.cos_neg, Real.sin_neg]; linear_combination v 1 * hcs
  have hneg_eq : -(r₁⁻¹ • u₁) = -(r₂⁻¹ • u₂) := by
    have := congrArg (rotAngle2D (-φ)) hθ_eq
    simpa only [θ₁, θ₂, childATap_unitDir, hrot_inv] using this
  have hunit_eq : r₁⁻¹ • u₁ = r₂⁻¹ • u₂ := neg_injective hneg_eq
  calc u₁ = r₁ • (r₁⁻¹ • u₁) := by rw [smul_smul, mul_inv_cancel₀ hr1_pos.ne', one_smul]
    _ = r₂ • (r₂⁻¹ • u₂) := by rw [hunit_eq, hr_eq]
    _ = u₂ := by rw [smul_smul, mul_inv_cancel₀ hr2_pos.ne', one_smul]

end ChildATapPhiBlendAndCoreInj

#print axioms Poincare4DModern.Core.childATap_PhiBlend_deriv_r_bounds
#print axioms Poincare4DModern.Core.childATap_Q_out_core_norm_gt
#print axioms Poincare4DModern.Core.childATap_Q_out_core_inj

end Poincare4DModern.Core
