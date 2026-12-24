import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Close_02C2_OutwardUTurnMap4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #63 — Frontier #3 `v5_canon` Closer — Module 02C3: 4D U-Turn Regularity & Clearances
(`BKKPR15_16Stage4_SwarmTorusV5Close_02C3_OutwardUTurnRegularity4D`)

Proves `v5cUTurnExt4D_regular_and_clear`: everywhere bijective `fderiv` and full geometric
clearances (Clifford radius bounds, positive 3rd/4th coordinates, outer peak, and boundary-arc
disjointness) of `v5cUTurnExt4D h δ₂ lam0` on `1 - δ₂ ≤ ‖u‖ ≤ 1, ‖w‖ ≤ 1`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5Close

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace

section UTurnRegularity

private lemma v5c_hasFDerivAt_norm_euc2_02c3 {u : Euc 2} (hu : u ≠ 0) :
    HasFDerivAt (fun x : Euc 2 => ‖x‖) (‖u‖⁻¹ • innerSL ℝ u) u := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hsq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hu_pos
  have hnsq_fd : HasFDerivAt (fun x : Euc 2 => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u := by
    have hEq : (fun x : Euc 2 => ‖x‖ ^ 2) = fun x => @inner ℝ (Euc 2) _ x x := funext fun x =>
      (real_inner_self_eq_norm_sq x).symm
    rw [hEq]
    refine ((hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [real_inner_comm u v]; ring
  have hcomp := (Real.hasDerivAt_sqrt hsq_pos.ne').comp_hasFDerivAt u hnsq_fd
  have hEq_n : ((fun x : ℝ => Real.sqrt x) ∘ fun x : Euc 2 => ‖x‖ ^ 2) = fun x => ‖x‖ :=
    funext fun x => Real.sqrt_sq (norm_nonneg x)
  rw [hEq_n] at hcomp
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul, Real.sqrt_sq hu_pos.le]
  field_simp [hu_pos.ne']

private lemma v5cUTurnXY_props {h δ₂ lam0 s w1 : ℝ}
    (hh0 : 0 < h) (hh1 : h ≤ 1 / 64)
    (hlam0 : 0 < lam0) (hlam1 : lam0 ≤ 1 / 64)
    (hG_ok : ∀ s τ : ℝ, 1 / 32 ≤ s → s ≤ 1 → |τ| ≤ lam0 →
      v5cUTurnGDet h δ₂ (s, τ) < 0 ∧
      0 < (v5cUTurnG h δ₂ s τ).2 ∧
      (SwarmV5Geom.cliffR0 / 2) ^ 2 < (v5cUTurnG h δ₂ s τ).1 ^ 2 + (v5cUTurnG h δ₂ s τ).2 ^ 2 ∧
      (v5cUTurnG h δ₂ s τ).1 ^ 2 + (v5cUTurnG h δ₂ s τ).2 ^ 2 < (SwarmV5Geom.cliffR0 + 2 * h) ^ 2 ∧
      (s ≤ 3 / 8 → SwarmV5Geom.cliffR0 ^ 2 < (v5cUTurnG h δ₂ s τ).1 ^ 2 + (v5cUTurnG h δ₂ s τ).2 ^ 2) ∧
      (3 / 16 ≤ s → s ≤ 3 / 8 → (SwarmV5Geom.cliffR0 + h / 2) ^ 2 ≤ (v5cUTurnG h δ₂ s τ).1 ^ 2 + (v5cUTurnG h δ₂ s τ).2 ^ 2) ∧
      (∀ β : ℝ, |β| ≤ 1 / 8 →
        v5cUTurnG h δ₂ s τ ≠
          (SwarmV5Geom.cliffR0 * Real.cos (Real.pi / 4 - β), SwarmV5Geom.cliffR0 * Real.sin (Real.pi / 4 - β))))
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hw1 : |w1| ≤ 1) :
    ((fderiv ℝ (fun p : ℝ × ℝ => v5cUTurnXY h δ₂ lam0 p.1 p.2) (s, w1) (1, 0)).1 *
       (fderiv ℝ (fun p : ℝ × ℝ => v5cUTurnXY h δ₂ lam0 p.1 p.2) (s, w1) (0, 1)).2 -
     (fderiv ℝ (fun p : ℝ × ℝ => v5cUTurnXY h δ₂ lam0 p.1 p.2) (s, w1) (1, 0)).2 *
       (fderiv ℝ (fun p : ℝ × ℝ => v5cUTurnXY h δ₂ lam0 p.1 p.2) (s, w1) (0, 1)).1 < 0) ∧
    0 < (v5cUTurnXY h δ₂ lam0 s w1).2 ∧
    (SwarmV5Geom.cliffR0 / 2) ^ 2 < (v5cUTurnXY h δ₂ lam0 s w1).1 ^ 2 + (v5cUTurnXY h δ₂ lam0 s w1).2 ^ 2 ∧
    (v5cUTurnXY h δ₂ lam0 s w1).1 ^ 2 + (v5cUTurnXY h δ₂ lam0 s w1).2 ^ 2 < (SwarmV5Geom.cliffR0 + 2 * h) ^ 2 ∧
    (0 < s → s ≤ 3 / 8 → SwarmV5Geom.cliffR0 ^ 2 < (v5cUTurnXY h δ₂ lam0 s w1).1 ^ 2 + (v5cUTurnXY h δ₂ lam0 s w1).2 ^ 2) ∧
    (3 / 16 ≤ s → s ≤ 3 / 8 → (SwarmV5Geom.cliffR0 + h / 2) ^ 2 ≤ (v5cUTurnXY h δ₂ lam0 s w1).1 ^ 2 + (v5cUTurnXY h δ₂ lam0 s w1).2 ^ 2) ∧
    (0 < s → ∀ β : ℝ, |β| ≤ 1 / 8 →
      v5cUTurnXY h δ₂ lam0 s w1 ≠
        (SwarmV5Geom.cliffR0 * Real.cos (Real.pi / 4 - β), SwarmV5Geom.cliffR0 * Real.sin (Real.pi / 4 - β))) := by
  by_cases hs32 : 1 / 32 ≤ s
  · have hτ : |lam0 * w1| ≤ lam0 := by
      rw [abs_mul, abs_of_pos hlam0]; exact mul_le_of_le_one_right hlam0.le hw1
    have hok := hG_ok s (lam0 * w1) hs32 hs1 hτ
    have hlam_eq : v5cUTurnLambda lam0 s = lam0 := v5cUTurnLambda_ge hs32
    have hdet :
        (fderiv ℝ (fun p : ℝ × ℝ => v5cUTurnXY h δ₂ lam0 p.1 p.2) (s, w1) (1, 0)).1 *
          (fderiv ℝ (fun p : ℝ × ℝ => v5cUTurnXY h δ₂ lam0 p.1 p.2) (s, w1) (0, 1)).2 -
        (fderiv ℝ (fun p : ℝ × ℝ => v5cUTurnXY h δ₂ lam0 p.1 p.2) (s, w1) (1, 0)).2 *
          (fderiv ℝ (fun p : ℝ × ℝ => v5cUTurnXY h δ₂ lam0 p.1 p.2) (s, w1) (0, 1)).1 < 0 := by
      have hlam_hd : HasDerivAt (v5cUTurnLambda lam0) 0 s := by
        by_cases hgt : 1 / 32 < s
        · have hev : v5cUTurnLambda lam0 =ᶠ[𝓝 s] fun _ => lam0 :=
            Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun x (hx : 1 / 32 < x) => v5cUTurnLambda_ge hx.le
          exact (hasDerivAt_const s lam0).congr_of_eventuallyEq hev
        · have heq : s = 1 / 32 := le_antisymm (not_lt.mp hgt) hs32
          subst heq
          have h0 : deriv Real.smoothTransition 1 = 0 := by
            have hcl : ∀ᶠ x in 𝓝[>] (1 : ℝ), deriv Real.smoothTransition x = 0 :=
              Filter.eventually_of_mem self_mem_nhdsWithin fun x (hx : 1 < x) => by
                have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 :=
                  Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y (hy : 1 < y) => Real.smoothTransition.one_of_one_le hy.le
                rw [hev.deriv_eq, deriv_const]
            exact tendsto_nhds_unique
              (((Real.smoothTransition.contDiff (n := (2 : ℕ∞))).continuous_deriv (by simp)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
              ((tendsto_const_nhds (x := (0 : ℝ))).congr' (hcl.mono fun _ h => h.symm))
          have hb : HasDerivAt (fun x : ℝ => Real.smoothTransition (x / (1 / 32))) 0 (1 / 32) := by
            have h1 := v5c_hasDerivAt_smoothTransition_affine 0 (1 / 32) (1 / 32)
            have harg : ((1 / 32 : ℝ) - 0) / (1 / 32) = 1 := by norm_num
            have hfun : (fun x : ℝ => Real.smoothTransition ((x - 0) / (1 / 32))) =
                fun x : ℝ => Real.smoothTransition (x / (1 / 32)) := by funext x; simp
            rw [hfun, harg, h0, zero_mul] at h1; exact h1
          have h2 := ((hasDerivAt_const (1 / 32 : ℝ) (1 : ℝ)).fun_sub hb).fun_add (hb.mul_const lam0)
          have h2' : HasDerivAt (v5cUTurnLambda lam0) ((0 - 0) + 0 * lam0) (1 / 32) := h2
          have hzero : ((0 : ℝ) - 0) + 0 * lam0 = 0 := by ring
          rwa [hzero] at h2'
      have hDF_G : HasFDerivAt (fun q : ℝ × ℝ => v5cUTurnG h δ₂ q.1 q.2)
          (fderiv ℝ (fun q : ℝ × ℝ => v5cUTurnG h δ₂ q.1 q.2) (s, v5cUTurnLambda lam0 s * w1))
          (s, v5cUTurnLambda lam0 s * w1) :=
        ((contDiff_v5cUTurnG h δ₂).differentiable (by simp) _).hasFDerivAt
      have hΨ_hd : HasFDerivAt (fun p : ℝ × ℝ => (p.1, v5cUTurnLambda lam0 p.1 * p.2))
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (lam0 • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, w1) := by
        have h1 : HasFDerivAt (fun p : ℝ × ℝ => v5cUTurnLambda lam0 p.1) (0 : ℝ × ℝ →L[ℝ] ℝ) (s, w1) := by
          refine (hlam_hd.comp_hasFDerivAt (s, w1) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).congr_fderiv ?_
          exact ContinuousLinearMap.ext fun ⟨a, b⟩ => by simp
        have h2 := h1.fun_mul (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
        refine (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk (h2.congr_fderiv ?_)
        exact ContinuousLinearMap.ext fun ⟨a, b⟩ => by simp [hlam_eq]
      have hcomp := hDF_G.comp (s, w1) hΨ_hd
      have hf_eq : (fun p : ℝ × ℝ => v5cUTurnXY h δ₂ lam0 p.1 p.2) =
          (fun q : ℝ × ℝ => v5cUTurnG h δ₂ q.1 q.2) ∘ fun p : ℝ × ℝ => (p.1, v5cUTurnLambda lam0 p.1 * p.2) := rfl
      rw [hf_eq, hcomp.fderiv, hlam_eq]
      have h10 : ((fderiv ℝ (fun q : ℝ × ℝ => v5cUTurnG h δ₂ q.1 q.2) (s, lam0 * w1)).comp
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (lam0 • ContinuousLinearMap.snd ℝ ℝ ℝ))) (1, 0) =
          fderiv ℝ (fun q : ℝ × ℝ => v5cUTurnG h δ₂ q.1 q.2) (s, lam0 * w1) (1, 0) := by simp
      have h01 : ((fderiv ℝ (fun q : ℝ × ℝ => v5cUTurnG h δ₂ q.1 q.2) (s, lam0 * w1)).comp
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (lam0 • ContinuousLinearMap.snd ℝ ℝ ℝ))) (0, 1) =
          lam0 • fderiv ℝ (fun q : ℝ × ℝ => v5cUTurnG h δ₂ q.1 q.2) (s, lam0 * w1) (0, 1) := by
        simp [ContinuousLinearMap.comp_apply, ← map_smul]
      rw [h10, h01]
      have hdet_sc :
          (fderiv ℝ (fun q : ℝ × ℝ => v5cUTurnG h δ₂ q.1 q.2) (s, lam0 * w1) (1, 0)).1 *
              (lam0 * (fderiv ℝ (fun q : ℝ × ℝ => v5cUTurnG h δ₂ q.1 q.2) (s, lam0 * w1) (0, 1)).2) -
            (fderiv ℝ (fun q : ℝ × ℝ => v5cUTurnG h δ₂ q.1 q.2) (s, lam0 * w1) (1, 0)).2 *
              (lam0 * (fderiv ℝ (fun q : ℝ × ℝ => v5cUTurnG h δ₂ q.1 q.2) (s, lam0 * w1) (0, 1)).1) =
          lam0 * v5cUTurnGDet h δ₂ (s, lam0 * w1) := by unfold v5cUTurnGDet; ring
      simpa [Prod.smul_fst, Prod.smul_snd, hdet_sc] using mul_neg_of_pos_of_neg hlam0 hok.1
    unfold v5cUTurnXY; rw [hlam_eq]
    exact ⟨hdet, hok.2.1, hok.2.2.1, hok.2.2.2.1, fun _ h38 => hok.2.2.2.2.1 h38,
      hok.2.2.2.2.2.1, fun _ => hok.2.2.2.2.2.2⟩
  · push Not at hs32
    have hev : (fun p : ℝ × ℝ => v5cUTurnXY h δ₂ lam0 p.1 p.2) =ᶠ[𝓝 (s, w1)]
        fun p => ((SwarmV5Geom.cliffR0 + (16 * h / 3) * p.1) * Real.cos (Real.pi / 4 - v5cUTurnLambda lam0 p.1 * p.2 / 8),
                  (SwarmV5Geom.cliffR0 + (16 * h / 3) * p.1) * Real.sin (Real.pi / 4 - v5cUTurnLambda lam0 p.1 * p.2 / 8)) :=
      Filter.eventually_of_mem ((isOpen_lt continuous_fst continuous_const).mem_nhds hs32) fun p (hp : p.1 < 1 / 32) => by
        have hc1 : v5cUTurnChi1 p.1 = 0 :=
          Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
        unfold v5cUTurnXY v5cUTurnG
        dsimp only
        rw [hc1, v5cUTurnRho_eq_linear (by linarith)]; simp
    have hhs0 : 0 ≤ (16 * h / 3) * s := mul_nonneg (by linarith) hs0
    have hρ_val : SwarmV5Geom.cliffR0 + (16 * h / 3) * s > 0 := by linarith [SwarmV5Geom.cliffR0_pos]
    have hlam_pos : 0 < v5cUTurnLambda lam0 s := v5cUTurnLambda_pos hlam0
    have hlam_le : v5cUTurnLambda lam0 s ≤ 1 := by
      have hb0 := Real.smoothTransition.nonneg (s / (1 / 32))
      have hb1 := Real.smoothTransition.le_one (s / (1 / 32))
      unfold v5cUTurnLambda; nlinarith only [hb0, hb1, hlam0, hlam1]
    have hxy_eq : v5cUTurnXY h δ₂ lam0 s w1 =
        ((SwarmV5Geom.cliffR0 + (16 * h / 3) * s) * Real.cos (Real.pi / 4 - v5cUTurnLambda lam0 s * w1 / 8),
         (SwarmV5Geom.cliffR0 + (16 * h / 3) * s) * Real.sin (Real.pi / 4 - v5cUTurnLambda lam0 s * w1 / 8)) :=
      hev.self_of_nhds
    have hsq_eq : (v5cUTurnXY h δ₂ lam0 s w1).1 ^ 2 + (v5cUTurnXY h δ₂ lam0 s w1).2 ^ 2 =
        (SwarmV5Geom.cliffR0 + (16 * h / 3) * s) ^ 2 := by
      rw [hxy_eq]
      have hsc := Real.sin_sq_add_cos_sq (Real.pi / 4 - v5cUTurnLambda lam0 s * w1 / 8)
      calc _ = (SwarmV5Geom.cliffR0 + (16 * h / 3) * s) ^ 2 * (Real.sin _ ^ 2 + Real.cos _ ^ 2) := by ring
        _ = _ := by rw [hsc]; ring
    have hsin_pos : 0 < Real.sin (Real.pi / 4 - v5cUTurnLambda lam0 s * w1 / 8) := by
      have hpi := Real.two_le_pi; have hpi4 := Real.pi_le_four
      have habs : |v5cUTurnLambda lam0 s * w1| ≤ 1 := by
        rw [abs_mul, abs_of_pos hlam_pos]; nlinarith only [hlam_pos, hlam_le, hw1, abs_nonneg w1]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [(abs_le.mp habs).2]) (by linarith [(abs_le.mp habs).1])
    have hdet :
        (fderiv ℝ (fun p : ℝ × ℝ => v5cUTurnXY h δ₂ lam0 p.1 p.2) (s, w1) (1, 0)).1 *
          (fderiv ℝ (fun p : ℝ × ℝ => v5cUTurnXY h δ₂ lam0 p.1 p.2) (s, w1) (0, 1)).2 -
        (fderiv ℝ (fun p : ℝ × ℝ => v5cUTurnXY h δ₂ lam0 p.1 p.2) (s, w1) (1, 0)).2 *
          (fderiv ℝ (fun p : ℝ × ℝ => v5cUTurnXY h δ₂ lam0 p.1 p.2) (s, w1) (0, 1)).1 < 0 := by
      rw [hev.fderiv_eq]
      let ρf : ℝ × ℝ → ℝ := fun p => SwarmV5Geom.cliffR0 + (16 * h / 3) * p.1
      let αf : ℝ × ℝ → ℝ := fun p => Real.pi / 4 - v5cUTurnLambda lam0 p.1 * p.2 / 8
      have hρ_hd : HasFDerivAt ρf ((16 * h / 3) • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, w1) := by
        refine (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul (16 * h / 3)).const_add SwarmV5Geom.cliffR0).congr_fderiv ?_
        exact ContinuousLinearMap.ext fun ⟨a, b⟩ => by simp
      have hlam_fd : HasFDerivAt (fun p : ℝ × ℝ => v5cUTurnLambda lam0 p.1)
          (deriv (v5cUTurnLambda lam0) s • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, w1) := by
        refine (((contDiff_v5cUTurnLambda lam0).differentiable (by simp) s).hasDerivAt.comp_hasFDerivAt (s, w1)
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).congr_fderiv ?_
        exact ContinuousLinearMap.ext fun ⟨a, b⟩ => by simp [mul_comm]
      have hα_hd : HasFDerivAt αf
          (-((1 / 8 : ℝ) • ((w1 * deriv (v5cUTurnLambda lam0) s) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            v5cUTurnLambda lam0 s • ContinuousLinearMap.snd ℝ ℝ ℝ))) (s, w1) := by
        have hm0 : HasFDerivAt (fun p : ℝ × ℝ => (1 / 8 : ℝ) * (v5cUTurnLambda lam0 p.1 * p.2)) _ (s, w1) :=
          (hlam_fd.fun_mul (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).const_mul (1 / 8 : ℝ)
        have hfun : (fun p : ℝ × ℝ => (1 / 8 : ℝ) * (v5cUTurnLambda lam0 p.1 * p.2)) =
            fun p => v5cUTurnLambda lam0 p.1 * p.2 / 8 := by funext p; ring
        rw [hfun] at hm0
        have hs' := (hasFDerivAt_const (Real.pi / 4) (s, w1)).fun_sub hm0
        refine hs'.congr_fderiv ?_
        exact ContinuousLinearMap.ext fun ⟨a, b⟩ => by simp; ring
      have hcos_fd : HasFDerivAt (fun p : ℝ × ℝ => Real.cos (αf p)) _ (s, w1) :=
        (Real.hasDerivAt_cos (αf (s, w1))).comp_hasFDerivAt (s, w1) hα_hd
      have hsin_fd : HasFDerivAt (fun p : ℝ × ℝ => Real.sin (αf p)) _ (s, w1) :=
        (Real.hasDerivAt_sin (αf (s, w1))).comp_hasFDerivAt (s, w1) hα_hd
      have h1 : HasFDerivAt (fun p : ℝ × ℝ => (ρf p * Real.cos (αf p), ρf p * Real.sin (αf p))) _ (s, w1) :=
        (hρ_hd.fun_mul hcos_fd).prodMk (hρ_hd.fun_mul hsin_fd)
      change (fderiv ℝ (fun p : ℝ × ℝ => (ρf p * Real.cos (αf p), ρf p * Real.sin (αf p))) (s, w1) (1, 0)).1 * _ - _ < 0
      rw [h1.fderiv]
      have hsc := Real.sin_sq_add_cos_sq (αf (s, w1))
      dsimp only [ρf, αf]
      simp only [ContinuousLinearMap.prod_apply, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_neg,
        Pi.add_apply, Pi.smul_apply, Pi.neg_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul]
      have hneg : -((16 * h / 3) * (SwarmV5Geom.cliffR0 + 16 * h / 3 * s) * (v5cUTurnLambda lam0 s / 8) *
          (Real.sin (Real.pi / 4 - v5cUTurnLambda lam0 s * w1 / 8) ^ 2 +
           Real.cos (Real.pi / 4 - v5cUTurnLambda lam0 s * w1 / 8) ^ 2)) < 0 := by
        rw [hsc, mul_one]
        have hp1 : 0 < (16 * h / 3) * (SwarmV5Geom.cliffR0 + 16 * h / 3 * s) := mul_pos (by linarith) hρ_val
        have hp2 : 0 < v5cUTurnLambda lam0 s / 8 := by linarith
        nlinarith only [hp1, hp2]
      convert hneg using 1; ring
    refine ⟨hdet, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hxy_eq]; exact mul_pos hρ_val hsin_pos
    · rw [hsq_eq]; nlinarith only [SwarmV5Geom.cliffR0_pos, hhs0]
    · rw [hsq_eq]
      have hhs_lt : (16 * h / 3) * s < 2 * h := by nlinarith only [hh0, hs32]
      nlinarith only [SwarmV5Geom.cliffR0_pos, hh0, hhs0, hhs_lt]
    · intro hp _; rw [hsq_eq]
      have hhs_pos : 0 < (16 * h / 3) * s := mul_pos (by linarith) hp
      nlinarith only [SwarmV5Geom.cliffR0_pos, hhs_pos]
    · intro h316; linarith
    · intro hp β _ hEq
      have hsq' : (v5cUTurnXY h δ₂ lam0 s w1).1 ^ 2 + (v5cUTurnXY h δ₂ lam0 s w1).2 ^ 2 =
          SwarmV5Geom.cliffR0 ^ 2 := by
        rw [hEq]
        have := Real.sin_sq_add_cos_sq (Real.pi / 4 - β)
        calc _ = SwarmV5Geom.cliffR0 ^ 2 * (Real.sin _ ^ 2 + Real.cos _ ^ 2) := by ring
          _ = _ := by rw [this]; ring
      rw [hsq_eq] at hsq'
      have hhs_pos : 0 < (16 * h / 3) * s := mul_pos (by linarith) hp
      nlinarith only [SwarmV5Geom.cliffR0_pos, hhs_pos, hsq']

private lemma v5cUTurnExt4D_general_bijective_fderiv
    {δ₂ : ℝ} (hδ0 : 0 < δ₂)
    {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ ∞ F)
    {G : Euc4 → Euc4} (hG_eq : ∀ q : Euc4, G q =
      euc2ProdToEuc4
        (((1 + (F ((1 - ‖euc4FstCLM q‖) / δ₂, euc4SndCLM q 1)).1) / ‖euc4FstCLM q‖) •
          swarmDiskShift2D (-euc4FstCLM q),
         (1 + (F ((1 - ‖euc4FstCLM q‖) / δ₂, euc4SndCLM q 1)).2) •
          rotAngle2D (swarmShiftAngle (euc4SndCLM q 0 / 8)) torusBaseE0))
    (hG_cd : ContDiffOn ℝ ∞ G {q : Euc4 | 0 < ‖euc4FstCLM q‖})
    {z : Euc4}
    (hr_pos : 0 < ‖euc4FstCLM z‖)
    (h1X_pos : 0 < 1 + (F ((1 - ‖euc4FstCLM z‖) / δ₂, euc4SndCLM z 1)).1)
    (h1Y_pos : 0 < 1 + (F ((1 - ‖euc4FstCLM z‖) / δ₂, euc4SndCLM z 1)).2)
    (hdet :
      (fderiv ℝ F ((1 - ‖euc4FstCLM z‖) / δ₂, euc4SndCLM z 1) (1, 0)).1 *
        (fderiv ℝ F ((1 - ‖euc4FstCLM z‖) / δ₂, euc4SndCLM z 1) (0, 1)).2 -
      (fderiv ℝ F ((1 - ‖euc4FstCLM z‖) / δ₂, euc4SndCLM z 1) (1, 0)).2 *
        (fderiv ℝ F ((1 - ‖euc4FstCLM z‖) / δ₂, euc4SndCLM z 1) (0, 1)).1 < 0) :
    Function.Bijective (fderiv ℝ G z) := by
  let u := euc4FstCLM z
  let w := euc4SndCLM z
  let r := ‖u‖
  let s := (1 - r) / δ₂
  have hnorm1 : ‖euc4FstCLM (G z)‖ = 1 + (F (s, w 1)).1 := by
    rw [hG_eq z, euc4FstCLM_euc2ProdToEuc4, norm_smul, norm_swarmDiskShift2D, norm_neg,
      Real.norm_of_nonneg (div_nonneg h1X_pos.le hr_pos.le)]
    exact div_mul_cancel₀ _ hr_pos.ne'
  have hnorm2 : ‖euc4SndCLM (G z)‖ = 1 + (F (s, w 1)).2 := by
    rw [hG_eq z, euc4SndCLM_euc2ProdToEuc4, norm_smul, norm_rotAngle2D, norm_torusBaseE0, mul_one,
      Real.norm_of_nonneg h1Y_pos.le]
  have hinj : Function.Injective (fderiv ℝ G z) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hF_diff : DifferentiableAt ℝ G z :=
      ((hG_cd.contDiffAt ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds hr_pos)).differentiableAt (by simp))
    have hF1_pos : 0 < ‖euc4FstCLM (G z)‖ := by rw [hnorm1]; exact h1X_pos
    have hF2_pos : 0 < ‖euc4SndCLM (G z)‖ := by rw [hnorm2]; exact h1Y_pos
    have hnorm1_fd : HasFDerivAt (fun q : Euc4 => ‖euc4FstCLM (G q)‖)
        (((‖euc4FstCLM (G z)‖⁻¹ • innerSL ℝ (euc4FstCLM (G z))).comp euc4FstCLM).comp (fderiv ℝ G z)) z :=
      ((v5c_hasFDerivAt_norm_euc2_02c3 (norm_pos_iff.mp hF1_pos)).comp _ euc4FstCLM.hasFDerivAt).comp z hF_diff.hasFDerivAt
    have hnorm2_fd : HasFDerivAt (fun q : Euc4 => ‖euc4SndCLM (G q)‖)
        (((‖euc4SndCLM (G z)‖⁻¹ • innerSL ℝ (euc4SndCLM (G z))).comp euc4SndCLM).comp (fderiv ℝ G z)) z :=
      ((v5c_hasFDerivAt_norm_euc2_02c3 (norm_pos_iff.mp hF2_pos)).comp _ euc4SndCLM.hasFDerivAt).comp z hF_diff.hasFDerivAt
    have hnhd_open : IsOpen {q : Euc4 | 0 < ‖euc4FstCLM q‖ ∧
        0 < 1 + (F ((1 - ‖euc4FstCLM q‖) / δ₂, euc4SndCLM q 1)).1 ∧
        0 < 1 + (F ((1 - ‖euc4FstCLM q‖) / δ₂, euc4SndCLM q 1)).2} := by
      have hc_xy : Continuous fun q : Euc4 => F ((1 - ‖euc4FstCLM q‖) / δ₂, euc4SndCLM q 1) :=
        hF.continuous.comp
          (((continuous_const.sub euc4FstCLM.continuous.norm).div_const δ₂).prodMk
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4SndCLM.continuous))
      exact (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
        ((isOpen_lt continuous_const (continuous_const.add (continuous_fst.comp hc_xy))).inter
         (isOpen_lt continuous_const (continuous_const.add (continuous_snd.comp hc_xy))))
    have hev_n1 : (fun q : Euc4 => ‖euc4FstCLM (G q)‖) =ᶠ[𝓝 z]
        fun q => 1 + (F ((1 - ‖euc4FstCLM q‖) / δ₂, euc4SndCLM q 1)).1 :=
      Filter.eventually_of_mem (hnhd_open.mem_nhds ⟨hr_pos, h1X_pos, h1Y_pos⟩) fun q hq => by
        dsimp only
        rw [hG_eq q, euc4FstCLM_euc2ProdToEuc4, norm_smul, norm_swarmDiskShift2D, norm_neg,
          Real.norm_of_nonneg (div_nonneg hq.2.1.le hq.1.le), div_mul_cancel₀ _ hq.1.ne']
    have hev_n2 : (fun q : Euc4 => ‖euc4SndCLM (G q)‖) =ᶠ[𝓝 z]
        fun q => 1 + (F ((1 - ‖euc4FstCLM q‖) / δ₂, euc4SndCLM q 1)).2 :=
      Filter.eventually_of_mem (hnhd_open.mem_nhds ⟨hr_pos, h1X_pos, h1Y_pos⟩) fun q hq => by
        dsimp only
        rw [hG_eq q, euc4SndCLM_euc2ProdToEuc4, norm_smul, norm_rotAngle2D, norm_torusBaseE0, mul_one,
          Real.norm_of_nonneg hq.2.2.le]
    let dr_v : ℝ := ‖u‖⁻¹ * inner ℝ u (euc4FstCLM v)
    let ds_v : ℝ := -dr_v / δ₂
    let dw1_v : ℝ := euc4SndCLM v 1
    have hsw_fd : HasFDerivAt (fun q : Euc4 => ((1 - ‖euc4FstCLM q‖) / δ₂, euc4SndCLM q 1))
        ((((-(δ₂⁻¹) : ℝ) • ((‖u‖⁻¹ • innerSL ℝ u).comp euc4FstCLM)).prod
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM))) z := by
      have hnr : HasFDerivAt (fun q : Euc4 => ‖euc4FstCLM q‖)
          ((‖u‖⁻¹ • innerSL ℝ u).comp euc4FstCLM) z :=
        (v5c_hasFDerivAt_norm_euc2_02c3 (norm_pos_iff.mp hr_pos)).comp z euc4FstCLM.hasFDerivAt
      have hs0 := ((hasFDerivAt_const (1 : ℝ) z).fun_sub hnr).const_mul δ₂⁻¹
      have hs1 : (fun q : Euc4 => δ₂⁻¹ * (1 - ‖euc4FstCLM q‖)) = fun q => (1 - ‖euc4FstCLM q‖) / δ₂ := by
        funext q; ring
      rw [hs1] at hs0
      refine (hs0.congr_fderiv ?_).prodMk (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM).hasFDerivAt)
      exact ContinuousLinearMap.ext fun x => by simp
    have hxy_fd := (hF.differentiable (by simp) (s, w 1)).hasFDerivAt.comp z hsw_fd
    have hsw_val :
        (((-(δ₂⁻¹) : ℝ) • ((‖u‖⁻¹ • innerSL ℝ u).comp euc4FstCLM)).prod
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM)) v = (ds_v, dw1_v) := by
      ext
      · simp only [ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply,
          ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul, ds_v, dr_v, div_eq_mul_inv]
        ring
      · simp [dw1_v]
    have hDF_eq0 : fderiv ℝ F (s, w 1) (ds_v, dw1_v) = (0, 0) := by
      have h1eq := (hnorm1_fd.congr_of_eventuallyEq hev_n1.symm).unique
        ((hasFDerivAt_const (1 : ℝ) z).fun_add ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp z hxy_fd))
      have h2eq := (hnorm2_fd.congr_of_eventuallyEq hev_n2.symm).unique
        ((hasFDerivAt_const (1 : ℝ) z).fun_add ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp z hxy_fd))
      have hv1 := congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) h1eq
      have hv2 := congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) h2eq
      simp only [ContinuousLinearMap.comp_apply, hv, map_zero, zero_add,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hsw_val] at hv1 hv2
      exact Prod.ext hv1.symm hv2.symm
    have hds_dw1 : ds_v = 0 ∧ dw1_v = 0 := by
      set DF := fderiv ℝ F (s, w 1)
      have hlin : DF (ds_v, dw1_v) = ds_v • DF (1, 0) + dw1_v • DF (0, 1) := by
        have : (ds_v, dw1_v) = ds_v • ((1 : ℝ), (0 : ℝ)) + dw1_v • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        rw [this, map_add, map_smul, map_smul]
      rw [hlin] at hDF_eq0
      have he1 : ds_v * (DF (1, 0)).1 + dw1_v * (DF (0, 1)).1 = 0 := by
        simpa using congrArg Prod.fst hDF_eq0
      have he2 : ds_v * (DF (1, 0)).2 + dw1_v * (DF (0, 1)).2 = 0 := by
        simpa using congrArg Prod.snd hDF_eq0
      have h1 : ds_v * ((DF (1, 0)).1 * (DF (0, 1)).2 - (DF (1, 0)).2 * (DF (0, 1)).1) = 0 := by
        calc _ = (ds_v * (DF (1, 0)).1 + dw1_v * (DF (0, 1)).1) * (DF (0, 1)).2 -
                (ds_v * (DF (1, 0)).2 + dw1_v * (DF (0, 1)).2) * (DF (0, 1)).1 := by ring
          _ = 0 := by rw [he1, he2]; ring
      have h2 : dw1_v * ((DF (1, 0)).1 * (DF (0, 1)).2 - (DF (1, 0)).2 * (DF (0, 1)).1) = 0 := by
        calc _ = (DF (1, 0)).1 * (ds_v * (DF (1, 0)).2 + dw1_v * (DF (0, 1)).2) -
                (DF (1, 0)).2 * (ds_v * (DF (1, 0)).1 + dw1_v * (DF (0, 1)).1) := by ring
          _ = 0 := by rw [he1, he2]; ring
      exact ⟨(mul_eq_zero.mp h1).resolve_right hdet.ne, (mul_eq_zero.mp h2).resolve_right hdet.ne⟩
    have hdr0 : dr_v = 0 := by
      have := hds_dw1.1; dsimp only [ds_v] at this; rw [div_eq_zero_iff] at this
      have := this.resolve_right hδ0.ne'; linarith
    have hdw0 : euc4SndCLM v 0 = 0 := by
      have hsnd_fd : HasFDerivAt (fun q : Euc4 => euc4SndCLM (G q))
          (euc4SndCLM.comp (fderiv ℝ G z)) z :=
        euc4SndCLM.hasFDerivAt.comp z hF_diff.hasFDerivAt
      have hrot_fun : (fun q : Euc4 => euc4SndCLM (G q)) =
          fun q => (1 + (F ((1 - ‖euc4FstCLM q‖) / δ₂, euc4SndCLM q 1)).2) •
            rotAngle2D (swarmShiftAngle (euc4SndCLM q 0 / 8)) torusBaseE0 := by
        funext q; rw [hG_eq q, euc4SndCLM_euc2ProdToEuc4]
      have hrot_hd : HasFDerivAt (fun q : Euc4 => rotAngle2D (swarmShiftAngle (euc4SndCLM q 0 / 8)) torusBaseE0)
          (((deriv swarmShiftAngle (w 0 / 8) / 8) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM)).smulRight
            (rotAngle2D (swarmShiftAngle (w 0 / 8) + Real.pi / 2) torusBaseE0)) z := by
        have hw0_fd : HasFDerivAt (fun q : Euc4 => euc4SndCLM q 0 / 8)
            ((1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM)) z := by
          have h0 : HasFDerivAt (fun q : Euc4 => (1 / 8 : ℝ) * euc4SndCLM q 0)
              ((1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM)) z :=
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM).hasFDerivAt.const_mul (1 / 8 : ℝ)
          have hf0 : (fun q : Euc4 => (1 / 8 : ℝ) * euc4SndCLM q 0) = fun q => euc4SndCLM q 0 / 8 := by funext q; ring
          rw [hf0] at h0; exact h0
        have hsh : HasFDerivAt (fun q : Euc4 => swarmShiftAngle (euc4SndCLM q 0 / 8))
            ((deriv swarmShiftAngle (euc4SndCLM z 0 / 8) / 8) •
              ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM)) z := by
          have h0 := (contDiff_swarmShiftAngle.differentiable (by simp) (euc4SndCLM z 0 / 8)).hasDerivAt.comp_hasFDerivAt z hw0_fd
          refine h0.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
          simp [div_eq_mul_inv]; ring
        have hr' : HasDerivAt (fun θ : ℝ => rotAngle2D θ torusBaseE0)
            (rotAngle2D (swarmShiftAngle (euc4SndCLM z 0 / 8) + Real.pi / 2) torusBaseE0)
            (swarmShiftAngle (euc4SndCLM z 0 / 8)) := by
          have h0 : HasDerivAt (fun θ : ℝ => Real.cos θ)
              (-Real.sin (swarmShiftAngle (euc4SndCLM z 0 / 8))) (swarmShiftAngle (euc4SndCLM z 0 / 8)) :=
            Real.hasDerivAt_cos _
          have h1 : HasDerivAt (fun θ : ℝ => Real.sin θ)
              (Real.cos (swarmShiftAngle (euc4SndCLM z 0 / 8))) (swarmShiftAngle (euc4SndCLM z 0 / 8)) :=
            Real.hasDerivAt_sin _
          have hpi0 : HasDerivAt (fun θ : ℝ => ![Real.cos θ, Real.sin θ])
              ![-Real.sin (swarmShiftAngle (euc4SndCLM z 0 / 8)), Real.cos (swarmShiftAngle (euc4SndCLM z 0 / 8))]
              (swarmShiftAngle (euc4SndCLM z 0 / 8)) :=
            hasDerivAt_pi.mpr fun i => by fin_cases i; exact h0; exact h1
          have hpi := (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt
            (swarmShiftAngle (euc4SndCLM z 0 / 8)) hpi0
          convert hpi using 1
          · funext θ; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
          · ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
        refine (hr'.hasFDerivAt.comp z hsh).congr_fderiv ?_
        exact ContinuousLinearMap.ext fun x => by ext i; simp [w]; ring
      have hY_fd := (hasFDerivAt_const (1 : ℝ) z).fun_add ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp z hxy_fd)
      have hprod := hY_fd.fun_smul hrot_hd
      rw [hrot_fun] at hsnd_fd
      have heq := congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L v) (hsnd_fd.unique hprod)
      have hY_v0 : (((0 : Euc4 →L[ℝ] ℝ) + (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          ((fderiv ℝ F (s, w 1)).comp
            ((-(δ₂⁻¹) • ((‖u‖⁻¹ • innerSL ℝ u).comp euc4FstCLM)).prod
              ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM)))) v) = 0 := by
        change 0 + (fderiv ℝ F (s, w 1)
          (((-(δ₂⁻¹) • ((‖u‖⁻¹ • innerSL ℝ u).comp euc4FstCLM)).prod
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM)) v)).2 = 0
        rw [hsw_val, hDF_eq0]; simp
      simp only [ContinuousLinearMap.comp_apply, hv, map_zero, FunLike.coe_add, Pi.add_apply,
        ContinuousLinearMap.smulRight_apply, hY_v0, zero_smul, add_zero,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at heq
      have hnorm_rot : ‖rotAngle2D (swarmShiftAngle (w 0 / 8) + Real.pi / 2) torusBaseE0‖ = 1 := by
        rw [norm_rotAngle2D, norm_torusBaseE0]
      have hsh_pos : 0 < deriv swarmShiftAngle (w 0 / 8) := by
        have h1 := (((hasDerivAt_id' (w 0 / 8)).fun_sub
          ((Real.hasDerivAt_sin (w 0 / 8)).const_mul (7 / 8 : ℝ))).const_add (1 / 16 : ℝ))
        have hfun : (fun x : ℝ => (1 / 16 : ℝ) + (x - (7 / 8 : ℝ) * Real.sin x)) = swarmShiftAngle := by
          funext x; unfold swarmShiftAngle; ring
        rw [hfun] at h1
        rw [h1.deriv]; linarith [Real.cos_le_one (w 0 / 8)]
      have hsc0 : (1 + (F (s, w 1)).2) * (deriv swarmShiftAngle (w 0 / 8) / 8 * euc4SndCLM v 0) = 0 := by
        have h0 := congrArg norm heq.symm
        rw [norm_zero, norm_smul, norm_smul, hnorm_rot, mul_one, ← norm_mul, norm_eq_zero] at h0
        simpa [mul_assoc] using h0
      have hfac_ne : (1 + (F (s, w 1)).2) * (deriv swarmShiftAngle (w 0 / 8) / 8) ≠ 0 := by positivity
      have : ((1 + (F (s, w 1)).2) * (deriv swarmShiftAngle (w 0 / 8) / 8)) * euc4SndCLM v 0 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hfac_ne
    have hfst_v0 : euc4FstCLM v = 0 := by
      have hfst_fd : HasFDerivAt (fun q : Euc4 => euc4FstCLM (G q))
          (euc4FstCLM.comp (fderiv ℝ G z)) z :=
        euc4FstCLM.hasFDerivAt.comp z hF_diff.hasFDerivAt
      have hfst_fun : (fun q : Euc4 => euc4FstCLM (G q)) =
          fun q => ((1 + (F ((1 - ‖euc4FstCLM q‖) / δ₂, euc4SndCLM q 1)).1) / ‖euc4FstCLM q‖) •
            swarmDiskShift2D (-euc4FstCLM q) := by
        funext q; rw [hG_eq q, euc4FstCLM_euc2ProdToEuc4]
      have hX_fd : HasFDerivAt (fun q : Euc4 => 1 + (F ((1 - ‖euc4FstCLM q‖) / δ₂, euc4SndCLM q 1)).1)
          ((0 : Euc4 →L[ℝ] ℝ) + (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            ((fderiv ℝ F (s, w 1)).comp
              ((-(δ₂⁻¹) • ((‖u‖⁻¹ • innerSL ℝ u).comp euc4FstCLM)).prod
                ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM)))) z :=
        (hasFDerivAt_const (1 : ℝ) z).fun_add ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp z hxy_fd)
      have hr_fd : HasFDerivAt (fun q : Euc4 => ‖euc4FstCLM q‖)
          ((‖u‖⁻¹ • innerSL ℝ u).comp euc4FstCLM) z :=
        (v5c_hasFDerivAt_norm_euc2_02c3 (norm_pos_iff.mp hr_pos)).comp z euc4FstCLM.hasFDerivAt
      have hinv_fd : HasFDerivAt (fun q : Euc4 => ‖euc4FstCLM q‖⁻¹)
          (-(r ^ 2)⁻¹ • ((‖u‖⁻¹ • innerSL ℝ u).comp euc4FstCLM)) z := by
        refine ((hasDerivAt_inv hr_pos.ne').comp_hasFDerivAt z hr_fd).congr_fderiv ?_
        exact ContinuousLinearMap.ext fun x => by simp [r, u]
      have hsc_fd : HasFDerivAt (fun q : Euc4 =>
          (1 + (F ((1 - ‖euc4FstCLM q‖) / δ₂, euc4SndCLM q 1)).1) / ‖euc4FstCLM q‖)
          (r⁻¹ • ((0 : Euc4 →L[ℝ] ℝ) + (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
              ((fderiv ℝ F (s, w 1)).comp
                ((-(δ₂⁻¹) • ((‖u‖⁻¹ • innerSL ℝ u).comp euc4FstCLM)).prod
                  ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM)))) +
            (1 + (F (s, w 1)).1) • (-(r ^ 2)⁻¹ • ((‖u‖⁻¹ • innerSL ℝ u).comp euc4FstCLM))) z := by
        have hm := hX_fd.fun_mul hinv_fd
        have hfun : (fun q : Euc4 => (1 + (F ((1 - ‖euc4FstCLM q‖) / δ₂, euc4SndCLM q 1)).1) * ‖euc4FstCLM q‖⁻¹) =
            fun q => (1 + (F ((1 - ‖euc4FstCLM q‖) / δ₂, euc4SndCLM q 1)).1) / ‖euc4FstCLM q‖ := by
          funext q; exact (div_eq_mul_inv _ _).symm
        rw [hfun] at hm
        refine hm.congr_fderiv ?_
        exact ContinuousLinearMap.ext fun x => by simp [r, u, s, w]; ring
      have hsh_fd := (contDiff_swarmDiskShift2D.differentiable (by simp) (-u)).hasFDerivAt.comp z euc4FstCLM.hasFDerivAt.fun_neg
      have hprod := hsc_fd.fun_smul hsh_fd
      rw [hfst_fun] at hfst_fd
      have heq := congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L v) (hfst_fd.unique hprod)
      have hr_v0 : (((‖u‖⁻¹ • innerSL ℝ u).comp euc4FstCLM) v) = 0 := by
        simpa [dr_v] using hdr0
      simp only [ContinuousLinearMap.comp_apply, hv, map_zero, FunLike.coe_add, Pi.add_apply,
        ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_neg, Pi.neg_apply,
        ContinuousLinearMap.coe_fst', zero_apply, hsw_val, hDF_eq0, hr_v0,
        smul_eq_mul, mul_zero, add_zero, zero_smul] at heq
      have hdiv_pos : 0 < (1 + (F (s, w 1)).1) / r := div_pos h1X_pos hr_pos
      have hsh0 : fderiv ℝ swarmDiskShift2D (-u) (-euc4FstCLM v) = 0 :=
        (smul_eq_zero.mp (show ((1 + (F (s, w 1)).1) / r) • fderiv ℝ swarmDiskShift2D (-u) (-euc4FstCLM v) = 0 from
          heq.symm)).resolve_left hdiv_pos.ne'
      have hneg0 : -euc4FstCLM v = 0 :=
        (injective_iff_map_eq_zero _).mp (swarmDiskShift2D_bijective_fderiv (-u)).1 (-euc4FstCLM v) hsh0
      exact neg_eq_zero.mp hneg0
    have hsnd_v0 : euc4SndCLM v = 0 := by
      ext i; fin_cases i
      · exact hdw0
      · exact hds_dw1.2
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod v]
    change euc2ProdToEuc4 (euc4FstCLM v, euc4SndCLM v) = 0
    rw [hfst_v0, hsnd_v0]; exact euc2ProdToEuc4CLM.map_zero
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Bijective `fderiv` and full geometric clearances of `v5cUTurnExt4D`! -/
theorem v5cUTurnExt4D_regular_and_clear {h δ₂ lam0 : ℝ}
    (hh0 : 0 < h) (hh1 : h ≤ 1 / 64) (hδ0 : 0 < δ₂) (hδ1 : δ₂ ≤ 1 / 1024)
    (hlam0 : 0 < lam0) (hlam1 : lam0 ≤ 1 / 64)
    (hG_ok : ∀ s τ : ℝ, 1 / 32 ≤ s → s ≤ 1 → |τ| ≤ lam0 →
      v5cUTurnGDet h δ₂ (s, τ) < 0 ∧
      0 < (v5cUTurnG h δ₂ s τ).2 ∧
      (SwarmV5Geom.cliffR0 / 2) ^ 2 < (v5cUTurnG h δ₂ s τ).1 ^ 2 + (v5cUTurnG h δ₂ s τ).2 ^ 2 ∧
      (v5cUTurnG h δ₂ s τ).1 ^ 2 + (v5cUTurnG h δ₂ s τ).2 ^ 2 < (SwarmV5Geom.cliffR0 + 2 * h) ^ 2 ∧
      (s ≤ 3 / 8 → SwarmV5Geom.cliffR0 ^ 2 < (v5cUTurnG h δ₂ s τ).1 ^ 2 + (v5cUTurnG h δ₂ s τ).2 ^ 2) ∧
      (3 / 16 ≤ s → s ≤ 3 / 8 → (SwarmV5Geom.cliffR0 + h / 2) ^ 2 ≤ (v5cUTurnG h δ₂ s τ).1 ^ 2 + (v5cUTurnG h δ₂ s τ).2 ^ 2) ∧
      (∀ β : ℝ, |β| ≤ 1 / 8 →
        v5cUTurnG h δ₂ s τ ≠
          (SwarmV5Geom.cliffR0 * Real.cos (Real.pi / 4 - β), SwarmV5Geom.cliffR0 * Real.sin (Real.pi / 4 - β))))
    {z : Euc4} (hr_lo : 1 - δ₂ ≤ ‖euc4FstCLM z‖) (hr_hi : ‖euc4FstCLM z‖ ≤ 1)
    (hw : ‖euc4SndCLM z‖ ≤ 1) :
    Function.Bijective (fderiv ℝ (v5cUTurnExt4D h δ₂ lam0) z) ∧
    (SwarmV5Geom.cliffR0 / 2) ^ 2 < SwarmV5Geom.cliffRhoSq (v5cUTurnExt4D h δ₂ lam0 z) ∧
    SwarmV5Geom.cliffRhoSq (v5cUTurnExt4D h δ₂ lam0 z) < (SwarmV5Geom.cliffR0 + 2 * h) ^ 2 ∧
    0 < (v5cUTurnExt4D h δ₂ lam0 z) 2 ∧ 0 < (v5cUTurnExt4D h δ₂ lam0 z) 3 ∧
    1 < ‖euc4SndCLM (v5cUTurnExt4D h δ₂ lam0 z)‖ ∧
    v5cUTurnExt4D h δ₂ lam0 z ∈ Metric.ball (0 : Euc4) 2 ∧
    (1 - 3 * δ₂ / 8 ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ < 1 →
      SwarmV5Geom.cliffR0 ^ 2 < SwarmV5Geom.cliffRhoSq (v5cUTurnExt4D h δ₂ lam0 z)) ∧
    (1 - 3 * δ₂ / 8 ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 1 - 3 * δ₂ / 16 →
      (SwarmV5Geom.cliffR0 + h / 2) ^ 2 ≤ SwarmV5Geom.cliffRhoSq (v5cUTurnExt4D h δ₂ lam0 z)) ∧
    (‖euc4FstCLM z‖ < 1 → ∀ q : StandardHandle, ‖(q.1 : Euc 2)‖ = 1 →
      v5cUTurnExt4D h δ₂ lam0 z ≠ swarmMeridianAExt (handleToEuc4 q)) := by
  let u := euc4FstCLM z
  let w := euc4SndCLM z
  let r := ‖u‖
  let s := (1 - r) / δ₂
  have hr_pos : 0 < r := by dsimp only [r, u]; linarith
  have hs0 : 0 ≤ s := div_nonneg (by dsimp only [r, u]; linarith) hδ0.le
  have hs1 : s ≤ 1 := (div_le_one hδ0).mpr (by dsimp only [r, u]; linarith)
  have hw0 : |w 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hw
  have hw1 : |w 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hw
  have hxy_props := v5cUTurnXY_props hh0 hh1 hlam0 hlam1 hG_ok hs0 hs1 hw1
  have h1X_pos : 0 < 1 + (v5cUTurnXY h δ₂ lam0 s (w 1)).1 := by
    have hlt := hxy_props.2.2.2.1
    have hsq2 : Real.sqrt 2 < 3 / 2 := by
      have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith [Real.sqrt_nonneg 2]
    have hR0 : SwarmV5Geom.cliffR0 + 2 * h < 1 / 2 := by rw [v5c_cliffR0_eq]; linarith
    nlinarith only [hlt, hR0, SwarmV5Geom.cliffR0_pos, hh0, sq_nonneg (v5cUTurnXY h δ₂ lam0 s (w 1)).2]
  have h1Y_gt1 : 1 < 1 + (v5cUTurnXY h δ₂ lam0 s (w 1)).2 := by linarith [hxy_props.2.1]
  have h1Y_pos : 0 < 1 + (v5cUTurnXY h δ₂ lam0 s (w 1)).2 := by linarith
  have hnorm1 : ‖euc4FstCLM (v5cUTurnExt4D h δ₂ lam0 z)‖ = 1 + (v5cUTurnXY h δ₂ lam0 s (w 1)).1 := by
    unfold v5cUTurnExt4D
    rw [euc4FstCLM_euc2ProdToEuc4, norm_smul, norm_swarmDiskShift2D, norm_neg,
      Real.norm_of_nonneg (div_nonneg h1X_pos.le hr_pos.le)]
    exact div_mul_cancel₀ _ hr_pos.ne'
  have hnorm2 : ‖euc4SndCLM (v5cUTurnExt4D h δ₂ lam0 z)‖ = 1 + (v5cUTurnXY h δ₂ lam0 s (w 1)).2 := by
    unfold v5cUTurnExt4D
    rw [euc4SndCLM_euc2ProdToEuc4, norm_smul, norm_rotAngle2D, norm_torusBaseE0, mul_one,
      Real.norm_of_nonneg h1Y_pos.le]
  have hrho_eq : SwarmV5Geom.cliffRhoSq (v5cUTurnExt4D h δ₂ lam0 z) =
      (v5cUTurnXY h δ₂ lam0 s (w 1)).1 ^ 2 + (v5cUTurnXY h δ₂ lam0 s (w 1)).2 ^ 2 := by
    unfold SwarmV5Geom.cliffRhoSq; rw [hnorm1, hnorm2]; ring
  have hw0_8 : |w 0 / 8| ≤ 1 / 8 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hz2_pos : 0 < (v5cUTurnExt4D h δ₂ lam0 z) 2 := by
    have h2 : (v5cUTurnExt4D h δ₂ lam0 z) 2 =
        (1 + (v5cUTurnXY h δ₂ lam0 s (w 1)).2) * Real.cos (swarmShiftAngle (w 0 / 8)) := by
      unfold v5cUTurnExt4D; dsimp only [u, w, r, s]; simp [euc2ProdToEuc4, rotAngle2D, torusBaseE0]
    rw [h2]; exact mul_pos h1Y_pos (cos_swarmShiftAngle_pos_of_abs_le hw0_8)
  have hz3_pos : 0 < (v5cUTurnExt4D h δ₂ lam0 z) 3 := by
    have h3 : (v5cUTurnExt4D h δ₂ lam0 z) 3 =
        (1 + (v5cUTurnXY h δ₂ lam0 s (w 1)).2) * Real.sin (swarmShiftAngle (w 0 / 8)) := by
      unfold v5cUTurnExt4D; dsimp only [u, w, r, s]; simp [euc2ProdToEuc4, rotAngle2D, torusBaseE0]
    rw [h3]; exact mul_pos h1Y_pos (sin_swarmShiftAngle_pos_of_abs_le hw0_8)
  have hball2 : v5cUTurnExt4D h δ₂ lam0 z ∈ Metric.ball (0 : Euc4) 2 := by
    rw [mem_ball_zero_iff]
    have hsq := euc4_norm_sq_eq_fst_snd (v5cUTurnExt4D h δ₂ lam0 z)
    rw [hnorm1, hnorm2] at hsq
    have hsq2 : Real.sqrt 2 < 3 / 2 := by
      have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith [Real.sqrt_nonneg 2]
    have hR0 : SwarmV5Geom.cliffR0 + 2 * h < 1 / 4 := by rw [v5c_cliffR0_eq]; linarith
    have hlt := hxy_props.2.2.2.1
    have hX_lt : (v5cUTurnXY h δ₂ lam0 s (w 1)).1 < 1 / 4 := by
      nlinarith only [hlt, hR0, SwarmV5Geom.cliffR0_pos, hh0, sq_nonneg (v5cUTurnXY h δ₂ lam0 s (w 1)).2]
    have hY_lt : (v5cUTurnXY h δ₂ lam0 s (w 1)).2 < 1 / 4 := by
      nlinarith only [hlt, hR0, SwarmV5Geom.cliffR0_pos, hh0, sq_nonneg (v5cUTurnXY h δ₂ lam0 s (w 1)).1]
    nlinarith only [hsq, h1X_pos, h1Y_pos, hX_lt, hY_lt, norm_nonneg (v5cUTurnExt4D h δ₂ lam0 z)]
  have hbij : Function.Bijective (fderiv ℝ (v5cUTurnExt4D h δ₂ lam0) z) :=
    v5cUTurnExt4D_general_bijective_fderiv hδ0 (contDiff_v5cUTurnXY h δ₂ lam0) (fun _ => rfl)
      (contDiffOn_v5cUTurnExt4D h δ₂ lam0) hr_pos h1X_pos h1Y_pos hxy_props.1
  refine ⟨hbij, hrho_eq ▸ hxy_props.2.2.1, hrho_eq ▸ hxy_props.2.2.2.1,
    hz2_pos, hz3_pos, hnorm2 ▸ h1Y_gt1, hball2, ?_, ?_, ?_⟩
  · intro hlo hlt
    rw [hrho_eq]
    exact hxy_props.2.2.2.2.1 (div_pos (by dsimp only [r, u]; linarith) hδ0)
      ((div_le_iff₀ hδ0).mpr (by dsimp only [r, u]; linarith))
  · intro hlo hhi
    rw [hrho_eq]
    exact hxy_props.2.2.2.2.2.1
      ((le_div_iff₀ hδ0).mpr (by dsimp only [r, u]; linarith))
      ((div_le_iff₀ hδ0).mpr (by dsimp only [r, u]; linarith))
  · intro hlt q hq1 hEq
    have hs_pos : 0 < s := div_pos (by dsimp only [r, u]; linarith) hδ0
    have hmul : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
      rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hq_norm1 : ‖euc4FstCLM (swarmMeridianAExt (handleToEuc4 q))‖ =
        1 + SwarmV5Geom.cliffR0 * Real.cos (Real.pi / 4 - (q.2 : Euc 2) 1 / 8) := by
      have h1 : euc4FstCLM (handleToEuc4 q) = q.1.1 := euc4FstCLM_euc2ProdToEuc4 (_, _)
      have h2 : euc4SndCLM (handleToEuc4 q) = q.2.1 := euc4SndCLM_euc2ProdToEuc4 (_, _)
      have hcos : SwarmV5Geom.cliffR0 * Real.cos (Real.pi / 4 - (q.2 : Euc 2) 1 / 8) =
          (Real.cos ((q.2 : Euc 2) 1 / 8) + Real.sin ((q.2 : Euc 2) 1 / 8)) / 64 := by
        rw [v5c_cliffR0_eq, Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
        calc Real.sqrt 2 / 64 * (Real.sqrt 2 / 2 * Real.cos ((q.2 : Euc 2) 1 / 8) +
                Real.sqrt 2 / 2 * Real.sin ((q.2 : Euc 2) 1 / 8))
            = (Real.sqrt 2 * (Real.sqrt 2 / 2)) *
                (Real.cos ((q.2 : Euc 2) 1 / 8) + Real.sin ((q.2 : Euc 2) 1 / 8)) / 64 := by ring
          _ = _ := by rw [hmul, one_mul]
      have hp : 0 < 1 + (Real.cos ((q.2 : Euc 2) 1 / 8) + Real.sin ((q.2 : Euc 2) 1 / 8)) / 64 := by
        linarith [(abs_le.mp (Real.abs_cos_le_one ((q.2 : Euc 2) 1 / 8))).1,
          (abs_le.mp (Real.abs_sin_le_one ((q.2 : Euc 2) 1 / 8))).1]
      unfold swarmMeridianAExt; dsimp only; rw [h1, h2, euc4FstCLM_euc2ProdToEuc4, norm_smul,
        norm_swarmDiskShift2D, norm_neg, hq1, mul_one, Real.norm_of_nonneg hp.le, hcos]
    have hq_norm2 : ‖euc4SndCLM (swarmMeridianAExt (handleToEuc4 q))‖ =
        1 + SwarmV5Geom.cliffR0 * Real.sin (Real.pi / 4 - (q.2 : Euc 2) 1 / 8) := by
      have h2 : euc4SndCLM (handleToEuc4 q) = q.2.1 := euc4SndCLM_euc2ProdToEuc4 (_, _)
      have hsin : SwarmV5Geom.cliffR0 * Real.sin (Real.pi / 4 - (q.2 : Euc 2) 1 / 8) =
          (Real.cos ((q.2 : Euc 2) 1 / 8) - Real.sin ((q.2 : Euc 2) 1 / 8)) / 64 := by
        rw [v5c_cliffR0_eq, Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
        calc Real.sqrt 2 / 64 * (Real.sqrt 2 / 2 * Real.cos ((q.2 : Euc 2) 1 / 8) -
                Real.sqrt 2 / 2 * Real.sin ((q.2 : Euc 2) 1 / 8))
            = (Real.sqrt 2 * (Real.sqrt 2 / 2)) *
                (Real.cos ((q.2 : Euc 2) 1 / 8) - Real.sin ((q.2 : Euc 2) 1 / 8)) / 64 := by ring
          _ = _ := by rw [hmul, one_mul]
      have hp : 0 < 1 + (Real.cos ((q.2 : Euc 2) 1 / 8) - Real.sin ((q.2 : Euc 2) 1 / 8)) / 64 := by
        linarith [(abs_le.mp (Real.abs_cos_le_one ((q.2 : Euc 2) 1 / 8))).1,
          (abs_le.mp (Real.abs_sin_le_one ((q.2 : Euc 2) 1 / 8))).2]
      unfold swarmMeridianAExt; dsimp only; rw [h2, euc4SndCLM_euc2ProdToEuc4, norm_smul,
        norm_rotAngle2D, norm_torusBaseE0, mul_one, Real.norm_of_nonneg hp.le, hsin]
    have hβ : |(q.2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
      have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (q.2 : Euc 2) 1).trans (mem_closedBall_zero_iff.mp q.2.2)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
    have hn1 := congrArg (fun x => ‖euc4FstCLM x‖) hEq
    have hn2 := congrArg (fun x => ‖euc4SndCLM x‖) hEq
    rw [hnorm1, hq_norm1] at hn1; rw [hnorm2, hq_norm2] at hn2
    exact hxy_props.2.2.2.2.2.2 hs_pos ((q.2 : Euc 2) 1 / 8) hβ (Prod.ext (by linarith) (by linarith))

end UTurnRegularity

#print axioms v5cUTurnExt4D_regular_and_clear

end SwarmV5Close

end Poincare4DModern.Core
