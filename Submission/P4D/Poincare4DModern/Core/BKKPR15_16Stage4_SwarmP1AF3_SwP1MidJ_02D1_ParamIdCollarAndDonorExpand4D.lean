/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_01A_UnitWidthNormalReparam4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_02A_UniformRadialCollarMatch4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_02B_ParamShearAndPoleCollar4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwPosGenus_04A1_PureShearAndIdCollar4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Path Alpha — Module `SwP1MidJ_02D1`: 1-Parameter `A = id` Collar, Monotone Donor Expand & Split-Ramp Building Blocks
(`BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_02D1_ParamIdCollarAndDonorExpand4D`)

Compact Euclidean + donor-chart building blocks for `#456`/`#457` Gap #1:
1. **`swP1MidJ_02D1_param_idA_collar_euc`**: 1-parameter `α`-uniform `A = id` Hadamard collar
   (`59/64 → 1`, **ZERO `exp(-M)` shrinkage**) with exact two-sided open-annulus bounds AND tail
   lower bound `(63.5 / 64) * r < ‖(H α (r • y, ρ • w)).1‖` for all `1 ≤ ‖y‖ ≤ R_tail`.
2. **`swP1MidJ_02D1_donor_width_and_expand_annulus`**: single explicit strictly-monotone-radius
   `Cdx25B2RegularAnnulus M` on `T_don` from `H_ref (r_1 • refl_q θ, ρ_w • refl_w ξ)` directly to
   `H_don ((1/4) • refl_q θ, refl_w ξ)` with `r_1 ≤ ‖q‖ ≤ 1/4` (`r_1 < ‖q‖ < 1/4` on `openAnnulus`,
   zero `δ_box` dip, zero re-entry into `modelPuncturedTorus4D`).
3. **`swP1MidJ_02D1_vert_rot_annulus`**: vertical lift `R_in → R_sync` smoothly unwinding
   `SwP1Wire_03A`'s arbitrary `tgReflY2D flipW (tgReflX2D b_pole ξ)` into pure `tgReflX2D (flipW == b_pole) ξ`.
4. **`swP1MidJ_02D1_shared_shear_and_climb_annuli`**: shared-profile `A_shear` (`R_sync → R_mid`)
   with explicit `α`-independent bump `swP1MidJ_02D1_shearBump R_sync R_mid ‖v‖ ∈ [0, 1]` and
   already-sheared `A_climb` (`R_mid → R_col`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SwP1MidJ02D1Helpers

private lemma swP1MidJ_02D1_ball_prod_mem_nhds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a0 a : ℝ} {z0 z : E} {ra rz : ℝ}
    (h1 : a ∈ Metric.ball a0 ra) (h2 : z ∈ Metric.ball z0 rz) :
    Metric.ball a0 ra ×ˢ Metric.ball z0 rz ∈ 𝓝 (a, z) := by
  let δ : ℝ := min (ra - dist a a0) (rz - dist z z0)
  have hδ : 0 < δ := lt_min (sub_pos.mpr (mem_ball.mp h1)) (sub_pos.mpr (mem_ball.mp h2))
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (a, z) hδ) fun q hq => ⟨?_, ?_⟩
  · exact mem_ball.mpr ((dist_triangle q.1 a a0).trans_lt
      (by linarith [(le_max_left _ _).trans_lt (mem_ball.mp hq), min_le_left (ra - dist a a0) (rz - dist z z0)]))
  · exact mem_ball.mpr ((dist_triangle q.2 z z0).trans_lt
      (by linarith [(le_max_right _ _).trans_lt (mem_ball.mp hq), min_le_right (ra - dist a a0) (rz - dist z z0)]))

private lemma swP1MidJ_02D1_norm_split (x : Euc4) :
    ‖euc4FstCLM x‖ ≤ ‖x‖ ∧ ‖euc4SndCLM x‖ ≤ ‖x‖ := by
  have hsq : ‖x‖ ^ 2 = ‖euc4FstCLM x‖ ^ 2 + ‖euc4SndCLM x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs]; ring
  exact ⟨by nlinarith only [hsq, norm_nonneg x, norm_nonneg (euc4FstCLM x), sq_nonneg ‖euc4SndCLM x‖],
    by nlinarith only [hsq, norm_nonneg x, norm_nonneg (euc4SndCLM x), sq_nonneg ‖euc4FstCLM x‖]⟩

private lemma swP1MidJ_02D1_norm_prod (u v : Euc 2) :
    ‖euc2ProdToEuc4 (u, v)‖ ≤ ‖u‖ + ‖v‖ := by
  have hsq : ‖euc2ProdToEuc4 (u, v)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs]; ring
  nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (u, v)), norm_nonneg u, norm_nonneg v]

private lemma swP1MidJ_02D1_rot_comp (a b : ℝ) (u : Euc 2) :
    rotAngle2D a (rotAngle2D b u) = rotAngle2D (a + b) u := by
  ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_add, Real.sin_add] <;> ring

private lemma swP1MidJ_02D1_rot_add (a : ℝ) (u v : Euc 2) :
    rotAngle2D a (u + v) = rotAngle2D a u + rotAngle2D a v := by
  ext i; fin_cases i <;> simp [rotAngle2D] <;> ring

private lemma swP1MidJ_02D1_rot_smul (a c : ℝ) (u : Euc 2) :
    rotAngle2D a (c • u) = c • rotAngle2D a u := by
  ext i; fin_cases i <;> simp [rotAngle2D] <;> ring

private lemma swP1MidJ_02D1_rot_zero_vec (a : ℝ) : rotAngle2D a 0 = 0 := by
  ext i; fin_cases i <;> simp [rotAngle2D]

private lemma swP1MidJ_02D1_fst_mk (u v : Euc 2) : euc4FstCLM (euc2ProdToEuc4 (u, v)) = u := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).1 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma swP1MidJ_02D1_snd_mk (u v : Euc 2) : euc4SndCLM (euc2ProdToEuc4 (u, v)) = v := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).2 = v; rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma swP1MidJ_02D1_hasFDerivAt_norm_euc2 {u : Euc 2} (hu : u ≠ 0) :
    HasFDerivAt (fun x : Euc 2 => ‖x‖) ((‖u‖⁻¹ : ℝ) • innerSL ℝ u) u := by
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

private lemma swP1MidJ_02D1_radMap_fderiv_bij {rFn : ℝ → ℝ} {u : Euc 2} {d : ℝ}
    (hu : u ≠ 0) (hr0 : 0 < rFn ‖u‖) (hdr : HasDerivAt rFn d ‖u‖) (hd0 : 0 < d) :
    Function.Bijective (fderiv ℝ (fun x : Euc 2 => (rFn ‖x‖ / ‖x‖) • x) u) := by
  have hn_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnorm_fd : HasFDerivAt (fun x : Euc 2 => ‖x‖) ((‖u‖⁻¹ : ℝ) • innerSL ℝ u) u :=
    swP1MidJ_02D1_hasFDerivAt_norm_euc2 hu
  have hr_fd : HasFDerivAt (fun x : Euc 2 => rFn ‖x‖) (d • ((‖u‖⁻¹ : ℝ) • innerSL ℝ u)) u :=
    hdr.comp_hasFDerivAt u hnorm_fd
  have hinv_fd : HasFDerivAt (fun x : Euc 2 => ‖x‖⁻¹) ((-(‖u‖ ^ 2)⁻¹) • ((‖u‖⁻¹ : ℝ) • innerSL ℝ u)) u :=
    (hasDerivAt_inv hn_pos.ne').comp_hasFDerivAt u hnorm_fd
  have hquot_fd : HasFDerivAt (fun x : Euc 2 => rFn ‖x‖ / ‖x‖)
      (((d * ‖u‖ - rFn ‖u‖) / ‖u‖ ^ 3) • innerSL ℝ u) u := by
    have hmul := hr_fd.mul hinv_fd
    have hmul' : HasFDerivAt (fun x : Euc 2 => rFn ‖x‖ / ‖x‖)
        (rFn ‖u‖ • (-(‖u‖ ^ 2)⁻¹ • ‖u‖⁻¹ • innerSL ℝ u) + ‖u‖⁻¹ • (d • ‖u‖⁻¹ • innerSL ℝ u)) u :=
      hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp [div_eq_mul_inv])
    exact hmul'.congr_fderiv (ContinuousLinearMap.ext fun v => by
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
      field_simp [hn_pos.ne']; ring)
  have hfull : HasFDerivAt (fun x : Euc 2 => (rFn ‖x‖ / ‖x‖) • x)
      ((((d * ‖u‖ - rFn ‖u‖) / ‖u‖ ^ 3) • innerSL ℝ u).smulRight u +
        (rFn ‖u‖ / ‖u‖) • ContinuousLinearMap.id ℝ (Euc 2)) u :=
    (hquot_fd.smul (hasFDerivAt_id u)).congr_fderiv (add_comm _ _)
  rw [hfull.fderiv]
  have hinj : Function.Injective ((((d * ‖u‖ - rFn ‖u‖) / ‖u‖ ^ 3) • innerSL ℝ u).smulRight u +
      (rFn ‖u‖ / ‖u‖) • ContinuousLinearMap.id ℝ (Euc 2)) := by
    rw [injective_iff_map_eq_zero]; intro v hv
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul] at hv
    have hinn := congrArg (fun w : Euc 2 => inner ℝ u w) hv
    rw [inner_zero_right, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq] at hinn
    have hcoeff : ((d * ‖u‖ - rFn ‖u‖) / ‖u‖ ^ 3 * inner ℝ u v) * ‖u‖ ^ 2 + (rFn ‖u‖ / ‖u‖) * inner ℝ u v =
        d * inner ℝ u v := by
      have hne : ‖u‖ ≠ 0 := hn_pos.ne'
      have hne3 : ‖u‖ ^ 3 ≠ 0 := pow_ne_zero 3 hne
      have h1 : (d * ‖u‖ - rFn ‖u‖) / ‖u‖ ^ 3 * ‖u‖ ^ 2 + rFn ‖u‖ / ‖u‖ = d := by
        rw [div_mul_eq_mul_div, div_add_div _ _ hne3 hne, div_eq_iff (mul_ne_zero hne3 hne)]
        ring
      calc ((d * ‖u‖ - rFn ‖u‖) / ‖u‖ ^ 3 * inner ℝ u v) * ‖u‖ ^ 2 + (rFn ‖u‖ / ‖u‖) * inner ℝ u v
          = ((d * ‖u‖ - rFn ‖u‖) / ‖u‖ ^ 3 * ‖u‖ ^ 2 + rFn ‖u‖ / ‖u‖) * inner ℝ u v := by ring
        _ = d * inner ℝ u v := by rw [h1]
    rw [hcoeff] at hinn
    have huv0 : inner ℝ u v = 0 := (mul_eq_zero.mp hinn).resolve_left hd0.ne'
    rw [huv0, mul_zero, zero_smul, zero_add] at hv
    exact smul_right_injective (Euc 2) (div_ne_zero hr0.ne' hn_pos.ne') (by simpa using hv)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private lemma swP1MidJ_02D1_param_derivs {H : ℝ → Euc4 → Euc4} {α_H r_H : ℝ}
    (hH_cd : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => H p.1 p.2)
      (Metric.ball (0 : ℝ) α_H ×ˢ Metric.ball (0 : Euc4) r_H)) :
    let U_prod : Set (ℝ × Euc4) := Metric.ball (0 : ℝ) α_H ×ˢ Metric.ball (0 : Euc4) r_H
    let inr4 : Euc4 →L[ℝ] ℝ × Euc4 := ContinuousLinearMap.inr ℝ ℝ Euc4
    let D1 : ℝ × Euc4 → (Euc4 →L[ℝ] Euc4) := fun p => (fderiv ℝ (fun q : ℝ × Euc4 => H q.1 q.2) p).comp inr4
    let D2 : ℝ × Euc4 → (Euc4 →L[ℝ] Euc4 →L[ℝ] Euc4) := fun p => (fderiv ℝ D1 p).comp inr4
    ContDiffOn ℝ ∞ D1 U_prod ∧
    ContinuousOn D2 U_prod ∧
    (∀ α ∈ Metric.ball (0 : ℝ) α_H, ∀ x ∈ Metric.ball (0 : Euc4) r_H, fderiv ℝ (H α) x = D1 (α, x)) ∧
    (∀ α ∈ Metric.ball (0 : ℝ) α_H, ∀ x ∈ Metric.ball (0 : Euc4) r_H, fderiv ℝ (fderiv ℝ (H α)) x = D2 (α, x)) := by
  intro U_prod inr4 D1 D2
  have hUprod_open : IsOpen U_prod :=
    isOpen_iff_mem_nhds.mpr fun p hp => swP1MidJ_02D1_ball_prod_mem_nhds hp.1 hp.2
  have hD1_eq : ∀ α ∈ Metric.ball (0 : ℝ) α_H, ∀ x ∈ Metric.ball (0 : Euc4) r_H,
      fderiv ℝ (H α) x = D1 (α, x) := fun α hα x hx => by
    have hd : DifferentiableAt ℝ (fun q : ℝ × Euc4 => H q.1 q.2) (α, x) :=
      (hH_cd.contDiffAt (swP1MidJ_02D1_ball_prod_mem_nhds hα hx)).differentiableAt (by simp)
    have hmap : HasFDerivAt (fun y : Euc4 => (α, y)) inr4 x := (hasFDerivAt_const α x).prodMk (hasFDerivAt_id x)
    exact (hd.hasFDerivAt.comp x hmap).fderiv
  have hD1_cd : ContDiffOn ℝ ∞ D1 U_prod :=
    (hH_cd.fderiv_of_isOpen hUprod_open (by simp)).clm_comp contDiffOn_const
  have hD2_cont : ContinuousOn D2 U_prod :=
    (hD1_cd.continuousOn_fderiv_of_isOpen hUprod_open (by simp)).clm_comp continuousOn_const
  have hD2_eq : ∀ α ∈ Metric.ball (0 : ℝ) α_H, ∀ x ∈ Metric.ball (0 : Euc4) r_H,
      fderiv ℝ (fderiv ℝ (H α)) x = D2 (α, x) := fun α hα x hx => by
    have hd : DifferentiableAt ℝ D1 (α, x) :=
      (hD1_cd.contDiffAt (swP1MidJ_02D1_ball_prod_mem_nhds hα hx)).differentiableAt (by simp)
    have hmap : HasFDerivAt (fun y : Euc4 => (α, y)) inr4 x := (hasFDerivAt_const α x).prodMk (hasFDerivAt_id x)
    have hev : fderiv ℝ (H α) =ᶠ[𝓝 x] fun y => D1 (α, y) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun y hy => hD1_eq α hα y hy
    rw [hev.fderiv_eq]; exact (hd.hasFDerivAt.comp x hmap).fderiv
  exact ⟨hD1_cd, hD2_cont, hD1_eq, hD2_eq⟩

/-- **1-Parameter `α`-Uniform `A = id` Hadamard Radial Collar (Zero `exp(-M)` Shrinkage)**
(`swP1MidJ_02D1_param_idA_collar_euc`):
Given a jointly `C^∞` 1-parameter family `H(α, z)` with `H α 0 = 0`, `(H α (u, 0)).2 = 0`,
`fderiv_y (H 0) 0 = id`, and `det2D (fderiv_w (H 0) 0) > 0`, produces uniform `(α_cut, C_bd, r_max)`
such that for every `α ∈ ball 0 α_cut`, `0 < r ≤ r_max`, `0 < ρ ≤ ρ_max`:
1. On the entire tail `1 ≤ ‖y‖ ≤ R_tail`, `‖w‖ ≤ 1`: `(63.5 / 64) * r < ‖(H α (r • y, ρ • w)).1‖`;
2. `A_col` runs from `(((59/64) * r) • θ, ρ • ξ)` to `H α (r • θ, ρ • ξ)` with strict
   open-annulus bounds `(59/64) * r < ‖(A_col.F z).1‖` and either `‖(A_col.F z).1‖ < (63.25/64) * r`
   or `∃ y, ‖y‖ < r ∧ A_col.F z = H α (y, ρ • z.2)` (100% disjoint from the `1 ≤ ‖y‖ ≤ R_tail` tail!). -/
theorem swP1MidJ_02D1_param_idA_collar_euc
    {H : ℝ → Euc4 → Euc4} {α_H r_H R_tail : ℝ}
    (hαH : 0 < α_H) (hrH : 0 < r_H) (hRtail : 2 ≤ R_tail)
    (hH_cd : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => H p.1 p.2)
      (Metric.ball (0 : ℝ) α_H ×ˢ Metric.ball (0 : Euc4) r_H))
    (hH0 : ∀ α ∈ Metric.ball (0 : ℝ) α_H, H α 0 = 0)
    (hH2_zero : ∀ α ∈ Metric.ball (0 : ℝ) α_H, ∀ u : Euc 2, ‖u‖ < r_H →
      (euc4ToEuc2Prod (H α (euc2ProdToEuc4 (u, 0)))).2 = 0)
    (hA_id : euc4FstCLM.comp ((fderiv ℝ (H 0) 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))) =
      ContinuousLinearMap.id ℝ (Euc 2))
    (hC_det : 0 < det2D (euc4SndCLM.comp ((fderiv ℝ (H 0) 0).comp (euc2ProdToEuc4CLM.comp
      ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2))))))) :
    ∃ (α_cut C_bd r_max : ℝ), 0 < α_cut ∧ α_cut ≤ α_H ∧ 0 < C_bd ∧ 0 < r_max ∧
      ∀ α ∈ Metric.ball (0 : ℝ) α_cut, ∀ r : ℝ, 0 < r → r ≤ r_max →
        ∃ ρ_max : ℝ, 0 < ρ_max ∧ ρ_max ≤ r ∧
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ_max →
            (∀ y w : Euc 2, 1 ≤ ‖y‖ → ‖y‖ ≤ R_tail → ‖w‖ ≤ 1 →
              euc2ProdToEuc4 (r • y, ρ • w) ∈ Metric.ball (0 : Euc4) r_H ∧
              (63.5 / 64 : ℝ) * r < ‖(euc4ToEuc2Prod (H α (euc2ProdToEuc4 (r • y, ρ • w)))).1‖) ∧
            ∃ A_col : Cdx25B2RegularAnnulus Euc4,
              (∀ q : attachingRegion,
                A_col.F (handleToEuc4 q.1) =
                  euc2ProdToEuc4 (((59 / 64 : ℝ) * r) • q.1.1.1, ρ • q.1.2.1)) ∧
              (∀ q : attachingRegion,
                A_col.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
                  H α (euc2ProdToEuc4 (r • q.1.1.1, ρ • q.1.2.1))) ∧
              (∀ z ∈ cdx25B_annulus,
                (59 / 64 : ℝ) * r ≤ ‖(euc4ToEuc2Prod (A_col.F z)).1‖ ∧
                ‖(euc4ToEuc2Prod (A_col.F z)).1‖ ≤ (65 / 64 : ℝ) * r ∧
                ‖(euc4ToEuc2Prod (A_col.F z)).2‖ ≤ C_bd * ρ ∧
                (z ∈ cdx25B_openAnnulus →
                  ‖(euc4ToEuc2Prod (A_col.F z)).1‖ < (63.25 / 64 : ℝ) * r ∨
                    ∃ y w' : Euc 2, ‖y‖ < r ∧ ‖w'‖ ≤ 1 ∧
                      A_col.F z = H α (euc2ProdToEuc4 (y, ρ • w')))) := by
  let L₀ : Euc4 →L[ℝ] Euc4 := fderiv ℝ (H 0) 0
  let ι₁ : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
  let ι₂ : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))
  let A : Euc 2 →L[ℝ] Euc 2 := euc4FstCLM.comp (L₀.comp ι₁)
  have hA_eq : A = ContinuousLinearMap.id ℝ (Euc 2) := hA_id
  let C : Euc 2 →L[ℝ] Euc 2 := euc4SndCLM.comp (L₀.comp ι₂)
  let L : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((A.comp euc4FstCLM).prod (C.comp euc4SndCLM))
  obtain ⟨γC, hγC_cd, hγC0, hγC1, hγC_bij⟩ := exists_gl2_pos_path_to_id C hC_det
  let U_col : Set Euc4 := {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ < 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ < 3 / 2}
  let K_col : Set Euc4 := {z : Euc4 | 57 / 64 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 65 / 64 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 5 / 4}
  have hUcol_open : IsOpen U_col :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hKcol_cpt : IsCompact K_col := Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
      ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const)))
    ((Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 3)).subset fun z hz => by
      rw [mem_closedBall_zero_iff]
      have hpr := swP1MidJ_02D1_norm_prod (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2
      rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hpr; linarith [hz.2.1, hz.2.2])
  have hKcol_sub : K_col ⊆ U_col := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hUcol_ne0 : ∀ z ∈ U_col, euc4FstCLM z ≠ 0 := fun z hz => norm_ne_zero_iff.mp (by
    have h1 : 1 / 2 < ‖euc4FstCLM z‖ := hz.1; linarith)
  let Φ : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (euc4FstCLM z, γC (radialCollarPsi ‖euc4FstCLM z‖) (euc4SndCLM z))
  have hΦ_cd : ContDiffOn ℝ ∞ Φ U_col := fun z hz => by
    have hψ : ContDiffAt ℝ ∞ (fun w : Euc4 => radialCollarPsi ‖euc4FstCLM w‖) z :=
      contDiff_radialCollarPsi.contDiffAt.comp _ ((contDiffAt_norm ℝ (hUcol_ne0 z hz)).comp z euc4FstCLM.contDiff.contDiffAt)
    have h2 : ContDiffAt ℝ ∞ (fun w : Euc4 => γC (radialCollarPsi ‖euc4FstCLM w‖) (euc4SndCLM w)) z :=
      hγC_cd.contDiffAt.comp z (hψ.prodMk euc4SndCLM.contDiff.contDiffAt)
    exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z (euc4FstCLM.contDiff.contDiffAt.prodMk h2)).contDiffWithinAt
  have hΦ_inj : Set.InjOn Φ U_col := fun z₁ _ z₂ _ hEq => by
    have hp := congrArg euc4ToEuc2Prod hEq
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hp
    have h1 := congrArg Prod.fst hp
    have h2 := congrArg Prod.snd hp
    dsimp only at h1 h2; rw [h1] at h2
    have h2' := (hγC_bij _ (radialCollarPsi_mem_Icc _)).1 h2
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    congr 1; exact Prod.ext h1 h2'
  have hΦ_bij : ∀ z ∈ U_col, Function.Bijective (fderiv ℝ Φ z) := fun z hz => by
    have hdΦ : DifferentiableAt ℝ Φ z := (hΦ_cd.contDiffAt (hUcol_open.mem_nhds hz)).differentiableAt (by simp)
    have hinj : Function.Injective (fderiv ℝ Φ z) := by
      rw [injective_iff_map_eq_zero]; intro v hv
      have hfst_fd : HasFDerivAt (euc4FstCLM ∘ Φ) euc4FstCLM z := by
        have hfun : euc4FstCLM ∘ Φ = euc4FstCLM := funext fun w => by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hfun]; exact euc4FstCLM.hasFDerivAt
      have h1 : euc4FstCLM v = 0 := by
        have hu := (euc4FstCLM.hasFDerivAt.comp z hdΦ.hasFDerivAt).unique hfst_fd
        have := congrArg (fun T : Euc4 →L[ℝ] Euc 2 => T v) hu
        simpa [hv] using this.symm
      have hv_eq : v = ι₂ (euc4SndCLM v) := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod v, show euc4ToEuc2Prod v = (0, (euc4ToEuc2Prod v).2) from Prod.ext h1 rfl]; rfl
      have hslice : HasFDerivAt (fun w : Euc 2 => euc4SndCLM (Φ (euc2ProdToEuc4 (euc4FstCLM z, w))))
          (γC (radialCollarPsi ‖euc4FstCLM z‖)) (euc4SndCLM z) := by
        have hfun : (fun w : Euc 2 => euc4SndCLM (Φ (euc2ProdToEuc4 (euc4FstCLM z, w)))) =
            γC (radialCollarPsi ‖euc4FstCLM z‖) := funext fun w => by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _
          rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          have hf' : euc4FstCLM (euc2ProdToEuc4 (euc4FstCLM z, w)) = euc4FstCLM z := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          have hs' : euc4SndCLM (euc2ProdToEuc4 (euc4FstCLM z, w)) = w := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          rw [hf', hs']
        rw [hfun]; exact (γC (radialCollarPsi ‖euc4FstCLM z‖)).hasFDerivAt
      have hin : HasFDerivAt (fun w : Euc 2 => euc2ProdToEuc4 (euc4FstCLM z, w)) ι₂ (euc4SndCLM z) :=
        euc2ProdToEuc4CLM.hasFDerivAt.comp _ ((hasFDerivAt_const (euc4FstCLM z) _).prodMk (hasFDerivAt_id _))
      have hdΦ' : HasFDerivAt Φ (fderiv ℝ Φ z) ((fun w : Euc 2 => euc2ProdToEuc4 (euc4FstCLM z, w)) (euc4SndCLM z)) := by
        change HasFDerivAt Φ (fderiv ℝ Φ z) (euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z))
        rw [show euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) = z from euc2ProdToEuc4_euc4ToEuc2Prod z]
        exact hdΦ.hasFDerivAt
      have hcomp2 : HasFDerivAt (fun w : Euc 2 => euc4SndCLM (Φ (euc2ProdToEuc4 (euc4FstCLM z, w))))
          (euc4SndCLM.comp ((fderiv ℝ Φ z).comp ι₂)) (euc4SndCLM z) := by
        have hmid := hdΦ'.comp (euc4SndCLM z) hin
        exact euc4SndCLM.hasFDerivAt.comp (euc4SndCLM z) hmid
      have h2 := congrArg (fun T : Euc 2 →L[ℝ] Euc 2 => T (euc4SndCLM v)) (hcomp2.unique hslice)
      simp only [ContinuousLinearMap.comp_apply] at h2
      rw [← hv_eq, hv, map_zero] at h2
      have hs0 : euc4SndCLM v = 0 := (hγC_bij _ (radialCollarPsi_mem_Icc _)).1 (h2.symm.trans (map_zero _).symm)
      rw [hv_eq, hs0, map_zero]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  obtain ⟨ε_stab, δ_nbhd, hε_stab, _, hK1_sub, hstab⟩ :=
    exists_c1_perturbation_injOn_bij hUcol_open hKcol_cpt hKcol_sub hΦ_cd
      (fun z hz => hΦ_bij z (hKcol_sub hz)) (hΦ_inj.mono hKcol_sub)
  let χ4 : Euc4 → ℝ := fun z => radialCollarChi ‖euc4FstCLM z‖
  have hχ4_cd : ContDiffOn ℝ ∞ χ4 U_col := fun z hz =>
    (contDiff_radialCollarChi.contDiffAt.comp _ ((contDiffAt_norm ℝ (hUcol_ne0 z hz)).comp z euc4FstCLM.contDiff.contDiffAt)).contDiffWithinAt
  obtain ⟨Bχ, hBχ⟩ := hKcol_cpt.cthickening.exists_bound_of_continuousOn
    ((hχ4_cd.continuousOn_fderiv_of_isOpen hUcol_open (by simp)).mono hK1_sub)
  let Mχ : ℝ := max 1 Bχ
  have hMχ : 0 < Mχ := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨BΦ, hBΦ⟩ := hKcol_cpt.exists_bound_of_continuousOn (hΦ_cd.continuousOn.mono hKcol_sub)
  let C_bd : ℝ := max 1 BΦ + 1
  let R_dom : ℝ := R_tail + 2
  have hRdom : 3 ≤ R_dom := by dsimp only [R_dom]; linarith
  let ε_H : ℝ := min (min (ε_stab / (4 * Mχ)) (1 / 256)) (1 / 4)
  have hεH_pos : 0 < ε_H := lt_min (lt_min (by positivity) (by norm_num)) (by norm_num)
  let ε₀ : ℝ := ε_H / (8 * (R_dom + 1))
  have hε₀_pos : 0 < ε₀ := by dsimp only [ε₀]; positivity
  let U_prod : Set (ℝ × Euc4) := Metric.ball (0 : ℝ) α_H ×ˢ Metric.ball (0 : Euc4) r_H
  let inr4 : Euc4 →L[ℝ] ℝ × Euc4 := ContinuousLinearMap.inr ℝ ℝ Euc4
  let D1 : ℝ × Euc4 → (Euc4 →L[ℝ] Euc4) := fun p => (fderiv ℝ (fun q : ℝ × Euc4 => H q.1 q.2) p).comp inr4
  let D2 : ℝ × Euc4 → (Euc4 →L[ℝ] Euc4 →L[ℝ] Euc4) := fun p => (fderiv ℝ D1 p).comp inr4
  obtain ⟨hD1_cd, hD2_cont, hD1_eq, hD2_eq⟩ := swP1MidJ_02D1_param_derivs hH_cd
  have hD1_0 : D1 (0, 0) = L₀ := (hD1_eq 0 (mem_ball_self hαH) 0 (mem_ball_self hrH)).symm
  have hD1_cont0 : ContinuousAt D1 (0, 0) :=
    hD1_cd.continuousOn.continuousAt (swP1MidJ_02D1_ball_prod_mem_nhds (mem_ball_self hαH) (mem_ball_self hrH))
  obtain ⟨δ_p, hδp0, hδp_close⟩ := Metric.continuousAt_iff.mp hD1_cont0 ε₀ hε₀_pos
  let α_cut : ℝ := min (α_H / 2) (δ_p / 2)
  let δ_c : ℝ := min (r_H / 2) (δ_p / 2)
  have hαcut0 : 0 < α_cut := lt_min (half_pos hαH) (half_pos hδp0)
  have hδc0 : 0 < δ_c := lt_min (half_pos hrH) (half_pos hδp0)
  have hKprod_sub : Metric.closedBall (0 : ℝ) α_cut ×ˢ Metric.closedBall (0 : Euc4) (r_H / 2) ⊆ U_prod :=
    Set.prod_mono (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hαH)))
      (Metric.closedBall_subset_ball (half_lt_self hrH))
  have hKprod_cpt : IsCompact (Metric.closedBall (0 : ℝ) α_cut ×ˢ Metric.closedBall (0 : Euc4) (r_H / 2)) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨B1, hB1⟩ := hKprod_cpt.exists_bound_of_continuousOn (hD1_cd.continuousOn.mono hKprod_sub)
  obtain ⟨B2, hB2'⟩ := hKprod_cpt.exists_bound_of_continuousOn
    (f := fun p => ‖D2 p‖) ((@ContinuousOn.norm (ℝ × Euc4) (Euc4 →L[ℝ] Euc4 →L[ℝ] Euc4) _ _ D2 _ hD2_cont).mono hKprod_sub)
  let M1 : ℝ := max 1 B1; let M2 : ℝ := max 1 B2
  have hM1 : 0 < M1 := zero_lt_one.trans_le (le_max_left _ _)
  have hM2 : 0 < M2 := zero_lt_one.trans_le (le_max_left _ _)
  let r_max : ℝ := min (δ_c / (4 * (R_dom + 1))) (ε₀ / (2 * M2 * (R_dom + 1)))
  refine ⟨α_cut, C_bd, r_max, hαcut0, (min_le_left _ _).trans (half_le_self hαH.le),
    by dsimp only [C_bd]; positivity, lt_min (by positivity) (by positivity), ?_⟩
  intro α hα r hr0 hrle
  have hα_H : α ∈ Metric.ball (0 : ℝ) α_H :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (half_le_self hαH.le)) hα
  have hHα_cd : ContDiffOn ℝ ∞ (H α) (Metric.ball (0 : Euc4) r_H) := fun x hx =>
    ((hH_cd.contDiffAt (swP1MidJ_02D1_ball_prod_mem_nhds hα_H hx)).comp x
      ((contDiffAt_const (c := α)).prodMk contDiffAt_id)).contDiffWithinAt
  have hfd_close_α : ∀ x : Euc4, ‖x‖ ≤ δ_c → ‖fderiv ℝ (H α) x - L₀‖ ≤ ε₀ := fun x hx => by
    have hxH : x ∈ Metric.ball (0 : Euc4) r_H :=
      mem_ball_zero_iff.mpr (hx.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hrH)))
    rw [hD1_eq α hα_H x hxH, ← hD1_0]
    have hdist : dist (α, x) (0, 0) < δ_p := by
      rw [Prod.dist_eq, dist_zero_right, dist_zero_right]
      exact max_lt ((mem_ball_zero_iff.mp hα).trans_le ((min_le_right _ _).trans (by linarith)))
        (hx.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδp0)))
    have hlt := hδp_close hdist; rw [dist_eq_norm] at hlt; exact hlt.le
  have hB1_α : ∀ x ∈ Metric.closedBall (0 : Euc4) (r_H / 2), ‖fderiv ℝ (H α) x‖ ≤ M1 := fun x hx => by
    rw [hD1_eq α hα_H x (Metric.closedBall_subset_ball (half_lt_self hrH) hx)]
    exact (hB1 (α, x) ⟨Metric.ball_subset_closedBall hα, hx⟩).trans (le_max_right _ _)
  have hB2_α : ∀ x ∈ Metric.closedBall (0 : Euc4) (r_H / 2), ‖fderiv ℝ (fderiv ℝ (H α)) x‖ ≤ M2 := fun x hx => by
    rw [hD2_eq α hα_H x (Metric.closedBall_subset_ball (half_lt_self hrH) hx)]
    have h1 := hB2' (α, x) ⟨Metric.ball_subset_closedBall hα, hx⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1; exact h1.trans (le_max_right _ _)
  let ρ_max : ℝ := min r (r * ε₀ / (2 * M1 * (R_dom + 1)))
  refine ⟨ρ_max, lt_min hr0 (by positivity), min_le_left _ _, fun ρ hρ0 hρle => ?_⟩
  obtain ⟨_, hHsc_cd, hHsc_close⟩ :=
    swP1MidJ_hadamard_rescaled_of_bounds (H := H α) (L₀ := L₀) (R_dom := R_dom) (ε := ε_H)
      hrH hδc0 (min_le_left _ _) hM1 hM2 (by linarith) hεH_pos
      hHα_cd (hH0 α hα_H) (hH2_zero α hα_H) hfd_close_α hB1_α hB2_α r hr0 hrle ρ hρ0 hρle
  let H_sc : Euc4 → Euc4 := fun z =>
    let z' := euc2ProdToEuc4 (r • euc4FstCLM z, ρ • euc4SndCLM z)
    euc2ProdToEuc4 (r⁻¹ • euc4FstCLM (H α z'), ρ⁻¹ • euc4SndCLM (H α z'))
  have hL_fst : ∀ z : Euc4, euc4FstCLM (L z) = euc4FstCLM z := fun z => by
    change euc4FstCLM (euc2ProdToEuc4 (A (euc4FstCLM z), C (euc4SndCLM z))) = _
    rw [swP1MidJ_02D1_fst_mk, hA_eq]; rfl
  have hTail : ∀ y w : Euc 2, 1 ≤ ‖y‖ → ‖y‖ ≤ R_tail → ‖w‖ ≤ 1 →
      euc2ProdToEuc4 (r • y, ρ • w) ∈ Metric.ball (0 : Euc4) r_H ∧
      (63.5 / 64 : ℝ) * r < ‖(euc4ToEuc2Prod (H α (euc2ProdToEuc4 (r • y, ρ • w)))).1‖ := fun y w hy1 hyR hw1 => by
    let z := euc2ProdToEuc4 (y, w)
    have hz_dom : z ∈ Metric.closedBall (0 : Euc4) R_dom := by
      rw [mem_closedBall_zero_iff]
      exact (swP1MidJ_02D1_norm_prod y w).trans (by dsimp only [R_dom]; linarith)
    have hmem_rH : euc2ProdToEuc4 (r • y, ρ • w) ∈ Metric.ball (0 : Euc4) r_H := by
      rw [mem_ball_zero_iff]
      have h1 := swP1MidJ_02D1_norm_prod (r • y) (ρ • w)
      rw [norm_smul, Real.norm_of_nonneg hr0.le, norm_smul, Real.norm_of_nonneg hρ0.le] at h1
      have h2 : r * (4 * (R_dom + 1)) ≤ δ_c := (le_div_iff₀ (by positivity)).mp (hrle.trans (min_le_left _ _))
      have h3 : δ_c < r_H := (min_le_left _ _).trans_lt (half_lt_self hrH)
      have h4 : ρ ≤ r := hρle.trans (min_le_left _ _)
      dsimp only [R_dom] at h2 ⊢; nlinarith only [h1, h2, h3, h4, hr0, hρ0, hyR, hw1, hRtail]
    have hcl := (hHsc_close z hz_dom).1
    have hfst_cl : ‖r⁻¹ • euc4FstCLM (H α (euc2ProdToEuc4 (r • y, ρ • w))) - y‖ < ε_H := by
      have hsp := (swP1MidJ_02D1_norm_split (H_sc z - L z)).1.trans_lt hcl
      have heq : euc4FstCLM (H_sc z - L z) = r⁻¹ • euc4FstCLM (H α (euc2ProdToEuc4 (r • y, ρ • w))) - y := by
        rw [map_sub, hL_fst]
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 - (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        have hf' : euc4FstCLM z = y := by change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hs' : euc4SndCLM z = w := by change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hf', hs']
      rwa [← heq]
    have hε256 : ε_H ≤ 1 / 256 := (min_le_left _ _).trans (min_le_right _ _)
    have hsub := norm_sub_norm_le y (r⁻¹ • euc4FstCLM (H α (euc2ProdToEuc4 (r • y, ρ • w))))
    rw [norm_sub_rev] at hsub
    have hmul : r⁻¹ * ‖(euc4ToEuc2Prod (H α (euc2ProdToEuc4 (r • y, ρ • w)))).1‖ > 63.5 / 64 := by
      have hsm : ‖r⁻¹ • euc4FstCLM (H α (euc2ProdToEuc4 (r • y, ρ • w)))‖ =
          r⁻¹ * ‖(euc4ToEuc2Prod (H α (euc2ProdToEuc4 (r • y, ρ • w)))).1‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le)]; rfl
      linarith
    refine ⟨hmem_rH, ?_⟩
    have := mul_lt_mul_of_pos_left hmul hr0
    rwa [← mul_assoc, mul_inv_cancel₀ hr0.ne', one_mul, mul_comm] at this
  -- Perturbed collar `Θ := D_out ∘ (Φ + χ4 • (H_sc - L))`:
  let Θ_sc : Euc4 → Euc4 := fun z => Φ z + χ4 z • (H_sc z - L z)
  let D_out : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((r • euc4FstCLM).prod (ρ • euc4SndCLM))
  have hDout_apply : ∀ x : Euc4, D_out x = euc2ProdToEuc4 (r • euc4FstCLM x, ρ • euc4SndCLM x) := fun _ => rfl
  have hDout_bij : Function.Bijective D_out := by
    let D_inv : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((r⁻¹ • euc4FstCLM).prod (ρ⁻¹ • euc4SndCLM))
    have hDinv_apply : ∀ x : Euc4, D_inv x = euc2ProdToEuc4 (r⁻¹ • euc4FstCLM x, ρ⁻¹ • euc4SndCLM x) := fun _ => rfl
    have hinj : Function.Injective D_out := Function.LeftInverse.injective (g := D_inv) fun x => by
      rw [hDout_apply, hDinv_apply, swP1MidJ_02D1_fst_mk, swP1MidJ_02D1_snd_mk,
        smul_smul, inv_mul_cancel₀ hr0.ne', one_smul, smul_smul, inv_mul_cancel₀ hρ0.ne', one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod x
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let Θ : Euc4 → Euc4 := fun z => D_out (Θ_sc z)
  have hUcol_ballR : U_col ⊆ Metric.ball (0 : Euc4) (R_dom + 1) := fun z hz => by
    rw [mem_ball_zero_iff]
    have hpr := swP1MidJ_02D1_norm_prod (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2
    rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hpr; linarith [hz.2.1, hz.2.2, hRdom]
  have hUcol_cbR : U_col ⊆ Metric.closedBall (0 : Euc4) R_dom := fun z hz => by
    rw [mem_closedBall_zero_iff]
    have hpr := swP1MidJ_02D1_norm_prod (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2
    rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hpr; linarith [hz.2.1, hz.2.2, hRdom]
  have hΘsc_cd : ContDiffOn ℝ ∞ Θ_sc U_col :=
    hΦ_cd.add (hχ4_cd.smul ((hHsc_cd.mono hUcol_ballR).sub L.contDiff.contDiffOn))
  have hΘsc_close : ∀ z ∈ Metric.cthickening δ_nbhd K_col,
      ‖Θ_sc z - Φ z‖ < ε_stab ∧ ‖fderiv ℝ Θ_sc z - fderiv ℝ Φ z‖ < ε_stab := fun z hz => by
    have hzU : z ∈ U_col := hK1_sub hz
    obtain ⟨h0, h1⟩ := hHsc_close z (hUcol_cbR hzU)
    have hχ_mem := radialCollarChi_mem_Icc ‖euc4FstCLM z‖
    have hεH_le : ε_H ≤ ε_stab / (4 * Mχ) := (min_le_left _ _).trans (min_le_left _ _)
    have hMχ_ge1 : (1 : ℝ) ≤ Mχ := le_max_left _ _
    constructor
    · rw [show Θ_sc z - Φ z = χ4 z • (H_sc z - L z) by dsimp only [Θ_sc]; abel,
        norm_smul, Real.norm_of_nonneg hχ_mem.1]
      have hlt : ε_H < ε_stab := hεH_le.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by nlinarith only [hε_stab, hMχ_ge1]))
      nlinarith only [hχ_mem.1, hχ_mem.2, h0, hlt, norm_nonneg (H_sc z - L z)]
    · have hΦ_d := (hΦ_cd.contDiffAt (hUcol_open.mem_nhds hzU)).differentiableAt (by simp)
      have hχ_d := (hχ4_cd.contDiffAt (hUcol_open.mem_nhds hzU)).differentiableAt (by simp)
      have hHL_d := (((hHsc_cd.mono hUcol_ballR).sub L.contDiff.contDiffOn).contDiffAt (hUcol_open.mem_nhds hzU)).differentiableAt (by simp)
      have hfd_sub : fderiv ℝ Θ_sc z - fderiv ℝ Φ z =
          χ4 z • fderiv ℝ (fun w => H_sc w - L w) z + (fderiv ℝ χ4 z).smulRight (H_sc z - L z) := by
        have h1' := (hΦ_d.hasFDerivAt.add (hχ_d.hasFDerivAt.smul hHL_d.hasFDerivAt)).fderiv
        have hfun : (Φ + χ4 • fun w => H_sc w - L w) = Θ_sc := rfl
        rw [hfun] at h1'
        rw [h1']; abel
      rw [hfd_sub]
      have hHL_fd : fderiv ℝ (fun w => H_sc w - L w) z = fderiv ℝ H_sc z - L := by
        have hHs_d := ((hHsc_cd.mono hUcol_ballR).contDiffAt (hUcol_open.mem_nhds hzU)).differentiableAt (by simp)
        exact (hHs_d.hasFDerivAt.sub L.hasFDerivAt).fderiv
      have ht1 : ‖χ4 z • fderiv ℝ (fun w => H_sc w - L w) z‖ ≤ ε_H := by
        rw [hHL_fd, norm_smul, Real.norm_of_nonneg hχ_mem.1]; nlinarith only [hχ_mem.1, hχ_mem.2, h1, norm_nonneg (fderiv ℝ H_sc z - L)]
      have ht2 : ‖(fderiv ℝ χ4 z).smulRight (H_sc z - L z)‖ ≤ Mχ * ε_H := by
        have hB : ‖fderiv ℝ χ4 z‖ ≤ Mχ := (hBχ z hz).trans (le_max_right _ _)
        calc ‖(fderiv ℝ χ4 z).smulRight (H_sc z - L z)‖
            = ‖fderiv ℝ χ4 z‖ * ‖H_sc z - L z‖ := ContinuousLinearMap.norm_smulRight_apply _ _
          _ ≤ Mχ * ε_H := mul_le_mul hB h0.le (norm_nonneg _) hMχ.le
      have hMε : Mχ * ε_H ≤ ε_stab / 4 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Mχ)).mp hεH_le; linarith
      exact (norm_add_le _ _).trans_lt (by nlinarith only [ht1, ht2, hMε, hεH_pos, hε_stab, hMχ_ge1])
  obtain ⟨hΘsc_inj, hΘsc_bij⟩ := hstab Θ_sc hΘsc_cd hΘsc_close
  obtain ⟨A_lin, hLin_in, hLin_out, hLin_range⟩ :=
    sub24Prot_04B0_normal_scale_annulus_euc (r_1 := 59 / 64) (r_2 := 1) (d_1 := 1) (d_2 := 1)
      (by norm_num) (by norm_num) zero_lt_one zero_lt_one true true
  let U_ci : Set Euc4 := {z : Euc4 | 57 / 64 < ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ < 65 / 64 ∧ ‖(euc4ToEuc2Prod z).2‖ < 5 / 4}
  have hUci_open : IsOpen U_ci :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hUci_K : U_ci ⊆ K_col := fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
  have hLin_sub : A_lin.F '' cdx25B_annulus ⊆ U_ci := by
    rintro _ ⟨z, hz, rfl⟩; obtain ⟨h1, h2, _, h3⟩ := hLin_range z hz; rw [max_self] at h3
    exact ⟨by linarith, by linarith, by linarith⟩
  have hΘ_cd : ContDiffOn ℝ ∞ Θ U_ci := D_out.contDiff.comp_contDiffOn (hΘsc_cd.mono (hUci_K.trans hKcol_sub))
  have hΘ_bij : ∀ z ∈ U_ci, Function.Bijective (fderiv ℝ Θ z) := fun z hz => by
    have hd := (hΘsc_cd.contDiffAt (hUcol_open.mem_nhds (hKcol_sub (hUci_K hz)))).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ (D_out ∘ Θ_sc) z)
    rw [fderiv_comp z D_out.differentiableAt hd, D_out.fderiv]
    exact hDout_bij.comp (hΘsc_bij z (hUci_K hz))
  have hΘ_inj : Set.InjOn Θ U_ci := fun z₁ hz₁ z₂ hz₂ hEq =>
    hΘsc_inj (hUci_K hz₁) (hUci_K hz₂) (hDout_bij.1 hEq)
  let A_col : Cdx25B2RegularAnnulus Euc4 :=
    cdx25B2_postcomp_regular A_lin hUci_open (contMDiffOn_iff_contDiffOn.mpr hΘ_cd)
      (fun z hz => by simpa [chartAt, Function.comp_def] using hΘ_bij z hz) hΘ_inj hLin_sub
  have hRefl_true : ∀ x : Euc 2, tgReflX2D true x = x := fun x => by ext i; fin_cases i <;> simp [tgReflX2D]
  have hΘ_lo_eq : ∀ y w : Euc 2, ‖y‖ ≤ 61 / 64 →
      euc4FstCLM (Θ (euc2ProdToEuc4 (y, w))) = r • y := fun y w hy => by
    have hχ0 : χ4 (euc2ProdToEuc4 (y, w)) = 0 := by
      dsimp only [χ4]; apply radialCollarChi_eq_zero
      rw [swP1MidJ_02D1_fst_mk]; exact hy
    change euc4FstCLM (D_out (Φ (euc2ProdToEuc4 (y, w)) + χ4 (euc2ProdToEuc4 (y, w)) • _)) = _
    rw [hχ0, zero_smul, add_zero, hDout_apply, swP1MidJ_02D1_fst_mk]
    dsimp only [Φ]; rw [swP1MidJ_02D1_fst_mk, swP1MidJ_02D1_fst_mk]
  have hΘ_hi_eq : ∀ y w : Euc 2, 63 / 64 ≤ ‖y‖ →
      Θ (euc2ProdToEuc4 (y, w)) = H α (euc2ProdToEuc4 (r • y, ρ • w)) := fun y w hy => by
    have hψ1 : radialCollarPsi ‖euc4FstCLM (euc2ProdToEuc4 (y, w))‖ = 1 := by
      apply radialCollarPsi_eq_one; rw [swP1MidJ_02D1_fst_mk]; linarith
    have hχ1 : χ4 (euc2ProdToEuc4 (y, w)) = 1 := by
      dsimp only [χ4]; apply radialCollarChi_eq_one; rw [swP1MidJ_02D1_fst_mk]; exact hy
    have hΦ_eq_L : Φ (euc2ProdToEuc4 (y, w)) = L (euc2ProdToEuc4 (y, w)) := by
      dsimp only [Φ, L]; rw [hψ1, hγC1]
      congr 1; ext1
      · change euc4FstCLM (euc2ProdToEuc4 (y, w)) = A (euc4FstCLM (euc2ProdToEuc4 (y, w)))
        rw [hA_eq]; rfl
      · rfl
    have hΘsc_eq : Θ_sc (euc2ProdToEuc4 (y, w)) = H_sc (euc2ProdToEuc4 (y, w)) := by
      dsimp only [Θ_sc]; rw [hχ1, one_smul, hΦ_eq_L, add_sub_cancel]
    change D_out (Θ_sc (euc2ProdToEuc4 (y, w))) = _
    rw [hΘsc_eq]
    have hD_Hsc : D_out (H_sc (euc2ProdToEuc4 (y, w))) = H α (euc2ProdToEuc4 (r • y, ρ • w)) := by
      dsimp only [H_sc]
      rw [swP1MidJ_02D1_fst_mk, swP1MidJ_02D1_snd_mk, hDout_apply, swP1MidJ_02D1_fst_mk, swP1MidJ_02D1_snd_mk,
        smul_smul, mul_inv_cancel₀ hr0.ne', one_smul, smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod _
    exact hD_Hsc
  refine ⟨hTail, A_col, ?_, ?_, ?_⟩
  · intro q
    change Θ (A_lin.F (handleToEuc4 q.1)) = _
    rw [hLin_in q]; simp only [hRefl_true, one_smul]
    have hnorm : ‖(59 / 64 : ℝ) • q.1.1.1‖ = 59 / 64 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 59 / 64), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hψ0 : radialCollarPsi ‖euc4FstCLM (euc2ProdToEuc4 ((59 / 64 : ℝ) • q.1.1.1, q.1.2.1))‖ = 0 := by
      apply radialCollarPsi_eq_zero; rw [swP1MidJ_02D1_fst_mk, hnorm]
    have hχ0 : χ4 (euc2ProdToEuc4 ((59 / 64 : ℝ) • q.1.1.1, q.1.2.1)) = 0 := by
      dsimp only [χ4]; apply radialCollarChi_eq_zero; rw [swP1MidJ_02D1_fst_mk, hnorm]; norm_num
    change D_out (Φ _ + χ4 _ • _) = _
    rw [hχ0, zero_smul, add_zero]; dsimp only [Φ]; rw [hψ0, hγC0]
    rw [hDout_apply, swP1MidJ_02D1_fst_mk, swP1MidJ_02D1_snd_mk,
      swP1MidJ_02D1_fst_mk, swP1MidJ_02D1_snd_mk, smul_smul, mul_comm]; rfl
  · intro q
    change Θ (A_lin.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) = _
    rw [hLin_out q]; simp only [hRefl_true, one_smul]
    exact hΘ_hi_eq q.1.1.1 q.1.2.1 (by rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num)
  · intro z hz
    set w := A_lin.F z
    have hw_U : w ∈ U_ci := hLin_sub ⟨z, hz, rfl⟩
    have hw_K : w ∈ K_col := hUci_K hw_U
    obtain ⟨hw1, hw2, hw_open, hw3⟩ := hLin_range z hz; rw [max_self] at hw3
    have hcl := (hHsc_close w (hUcol_cbR (hKcol_sub hw_K))).1
    have hχ_mem := radialCollarChi_mem_Icc ‖euc4FstCLM w‖
    have hε256 : ε_H ≤ 1 / 256 := (min_le_left _ _).trans (min_le_right _ _)
    have hdiff_sc : ‖Θ_sc w - Φ w‖ < ε_H := by
      rw [show Θ_sc w - Φ w = χ4 w • (H_sc w - L w) by dsimp only [Θ_sc]; abel,
        norm_smul, Real.norm_of_nonneg hχ_mem.1]
      nlinarith only [hχ_mem.1, hχ_mem.2, hcl, norm_nonneg (H_sc w - L w)]
    have hfst_diff : ‖euc4FstCLM (Θ_sc w) - euc4FstCLM w‖ < ε_H := by
      have h1 := (swP1MidJ_02D1_norm_split (Θ_sc w - Φ w)).1.trans_lt hdiff_sc
      rw [map_sub] at h1
      have hΦ1 : euc4FstCLM (Φ w) = euc4FstCLM w := swP1MidJ_02D1_fst_mk _ _
      rwa [hΦ1] at h1
    have hwf : ‖euc4FstCLM w‖ = ‖(euc4ToEuc2Prod w).1‖ := rfl
    have hfst_Θ : ‖(euc4ToEuc2Prod (A_col.F z)).1‖ = r * ‖euc4FstCLM (Θ_sc w)‖ := by
      change ‖euc4FstCLM (D_out (Θ_sc w))‖ = _
      rw [hDout_apply, swP1MidJ_02D1_fst_mk, norm_smul, Real.norm_of_nonneg hr0.le]
    have hsnd_Θ : ‖(euc4ToEuc2Prod (A_col.F z)).2‖ = ρ * ‖euc4SndCLM (Θ_sc w)‖ := by
      change ‖euc4SndCLM (D_out (Θ_sc w))‖ = _
      rw [hDout_apply, swP1MidJ_02D1_snd_mk, norm_smul, Real.norm_of_nonneg hρ0.le]
    have hlow : (59 / 64 : ℝ) * r ≤ ‖(euc4ToEuc2Prod (A_col.F z)).1‖ := by
      by_cases h61 : ‖(euc4ToEuc2Prod w).1‖ ≤ 61 / 64
      · have heq := hΘ_lo_eq (euc4ToEuc2Prod w).1 (euc4ToEuc2Prod w).2 h61
        rw [euc2ProdToEuc4_euc4ToEuc2Prod] at heq
        change _ ≤ ‖euc4FstCLM (Θ w)‖
        rw [heq, norm_smul, Real.norm_of_nonneg hr0.le]; nlinarith only [hw1, hr0]
      · push Not at h61
        have htri := norm_sub_norm_le (euc4FstCLM w) (euc4FstCLM (Θ_sc w))
        rw [norm_sub_rev, hwf] at htri
        rw [hfst_Θ]; nlinarith only [h61, htri, hfst_diff, hε256, hr0]
    have hhi : ‖(euc4ToEuc2Prod (A_col.F z)).1‖ ≤ (65 / 64 : ℝ) * r := by
      have htri := norm_sub_norm_le (euc4FstCLM (Θ_sc w)) (euc4FstCLM w)
      rw [hwf] at htri
      rw [hfst_Θ]; nlinarith only [hw2, htri, hfst_diff, hε256, hr0]
    have hbd2 : ‖(euc4ToEuc2Prod (A_col.F z)).2‖ ≤ C_bd * ρ := by
      have h1 : ‖Θ_sc w‖ ≤ BΦ + ε_H := by
        have htri := norm_sub_norm_le (Θ_sc w) (Φ w)
        linarith [hBΦ w hw_K]
      have h2 : ‖euc4SndCLM (Θ_sc w)‖ ≤ C_bd := by
        have := (swP1MidJ_02D1_norm_split (Θ_sc w)).2.trans h1
        have hε1 : ε_H ≤ 1 := (min_le_right _ _).trans (by norm_num)
        dsimp only [C_bd]; linarith [le_max_right (1 : ℝ) BΦ]
      rw [hsnd_Θ]; nlinarith only [h2, hρ0]
    refine ⟨hlow, hhi, hbd2, fun hopen => ?_⟩
    have hw_lt1 : ‖(euc4ToEuc2Prod w).1‖ < 1 := hw_open hopen
    by_cases h63 : ‖(euc4ToEuc2Prod w).1‖ < 63 / 64
    · left
      have htri := norm_sub_norm_le (euc4FstCLM (Θ_sc w)) (euc4FstCLM w)
      rw [hwf] at htri
      rw [hfst_Θ]; nlinarith only [h63, htri, hfst_diff, hε256, hr0]
    · right; push Not at h63
      refine ⟨r • (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2, ?_, hw3, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg hr0.le]; nlinarith only [hw_lt1, hr0]
      · change Θ w = _
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod w]; exact hΘ_hi_eq _ _ h63

/-- Exact derivative of `swP1MidJ_normReparam w_don` at `0`: `diag(1, 1 / (32 * w_don))`. -/
private lemma swP1MidJ_02D1_normReparam_fderiv_zero {w_don : ℝ} (hw0 : 0 < w_don) :
    fderiv ℝ (swP1MidJ_normReparam w_don) 0 =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi
          ![EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2),
            (1 / (32 * w_don)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)]) := by
  let L : Euc 2 →L[ℝ] Euc 2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi
        ![EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2),
          (1 / (32 * w_don)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)])
  have hp0 : HasFDerivAt (fun x : Euc 2 => x 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hp1 : HasFDerivAt (fun x : Euc 2 => x 1 / 2)
      ((1 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 := by
    convert ((1 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := (0 : Euc 2)) using 1
    funext x; simp [div_eq_mul_inv, mul_comm]
  have hg : HasFDerivAt (fun x : Euc 2 => Real.arcsin (x 1 / 2) / (32 * w_don))
      ((1 / (64 * w_don)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 := by
    have h0 : ((fun x : Euc 2 => x 1 / 2) 0) = 0 := by simp
    have hd : HasDerivAt Real.arcsin 1 ((fun x : Euc 2 => x 1 / 2) 0) := by
      rw [h0]; simpa using Real.hasDerivAt_arcsin (by norm_num : (0 : ℝ) ≠ -1) (by norm_num : (0 : ℝ) ≠ 1)
    have harc : HasFDerivAt (fun x : Euc 2 => Real.arcsin (x 1 / 2))
        ((1 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 := by
      change HasFDerivAt (Real.arcsin ∘ fun x : Euc 2 => x 1 / 2)
        ((1 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0
      exact (hd.comp_hasFDerivAt (0 : Euc 2) hp1).congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
    have hdiv := harc.mul_const (1 / (32 * w_don))
    have hdiv' : HasFDerivAt (fun x : Euc 2 => Real.arcsin (x 1 / 2) * (1 / (32 * w_don)))
        ((1 / (64 * w_don)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 :=
      hdiv.congr_fderiv (ContinuousLinearMap.ext fun v => by simp; field_simp [hw0.ne']; ring)
    convert hdiv' using 1
    funext x; simp [div_eq_mul_inv]
  have hcos : HasFDerivAt (fun x : Euc 2 => Real.cos (Real.arcsin (x 1 / 2) / (32 * w_don)))
      (0 : Euc 2 →L[ℝ] ℝ) 0 := by
    have h0 : ((fun x : Euc 2 => Real.arcsin (x 1 / 2) / (32 * w_don)) 0) = 0 := by simp
    have hd : HasDerivAt Real.cos 0 ((fun x : Euc 2 => Real.arcsin (x 1 / 2) / (32 * w_don)) 0) := by
      rw [h0]; simpa using Real.hasDerivAt_cos 0
    change HasFDerivAt (Real.cos ∘ fun x : Euc 2 => Real.arcsin (x 1 / 2) / (32 * w_don)) (0 : Euc 2 →L[ℝ] ℝ) 0
    exact (hd.comp_hasFDerivAt (0 : Euc 2) hg).congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
  have hsq : HasFDerivAt (fun x : Euc 2 => Real.sqrt (1 - (x 1 / 2) ^ 2)) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
    have hpow : HasFDerivAt (fun x : Euc 2 => 1 - (x 1 / 2) ^ 2) (0 : Euc 2 →L[ℝ] ℝ) 0 :=
      ((hasFDerivAt_const (1 : ℝ) (0 : Euc 2)).sub (hp1.pow 2)).congr_fderiv
        (ContinuousLinearMap.ext fun v => by simp)
    have h0 : ((fun x : Euc 2 => 1 - (x 1 / 2) ^ 2) 0) = 1 := by simp
    have hd : HasDerivAt Real.sqrt (1 / 2) ((fun x : Euc 2 => 1 - (x 1 / 2) ^ 2) 0) := by
      rw [h0]; simpa using Real.hasDerivAt_sqrt (by norm_num : (1 : ℝ) ≠ 0)
    change HasFDerivAt (Real.sqrt ∘ fun x : Euc 2 => 1 - (x 1 / 2) ^ 2) (0 : Euc 2 →L[ℝ] ℝ) 0
    exact (hd.comp_hasFDerivAt (0 : Euc 2) hpow).congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
  have hc0 : HasFDerivAt (fun x : Euc 2 =>
      x 0 * Real.cos (Real.arcsin (x 1 / 2) / (32 * w_don)) / Real.sqrt (1 - (x 1 / 2) ^ 2))
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 := by
    have hinv : HasFDerivAt (fun x : Euc 2 => (Real.sqrt (1 - (x 1 / 2) ^ 2))⁻¹) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
      have hd : HasDerivAt Inv.inv (-(1 : ℝ) ^ 2)⁻¹ ((fun x : Euc 2 => Real.sqrt (1 - (x 1 / 2) ^ 2)) 0) := by
        simpa using hasDerivAt_inv (by norm_num : (1 : ℝ) ≠ 0)
      change HasFDerivAt (Inv.inv ∘ fun x : Euc 2 => Real.sqrt (1 - (x 1 / 2) ^ 2)) (0 : Euc 2 →L[ℝ] ℝ) 0
      exact (hd.comp_hasFDerivAt (0 : Euc 2) hsq).congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
    have hprod' : HasFDerivAt (fun x : Euc 2 =>
        x 0 * Real.cos (Real.arcsin (x 1 / 2) / (32 * w_don)) * (Real.sqrt (1 - (x 1 / 2) ^ 2))⁻¹)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 :=
      ((hp0.mul hcos).mul hinv).congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
    convert hprod' using 1
    funext x; simp [div_eq_mul_inv]
  have hc1 : HasFDerivAt (fun x : Euc 2 => 2 * Real.sin (Real.arcsin (x 1 / 2) / (32 * w_don)))
      ((1 / (32 * w_don)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 := by
    have h0 : ((fun x : Euc 2 => Real.arcsin (x 1 / 2) / (32 * w_don)) 0) = 0 := by simp
    have hd : HasDerivAt Real.sin 1 ((fun x : Euc 2 => Real.arcsin (x 1 / 2) / (32 * w_don)) 0) := by
      rw [h0]; simpa using Real.hasDerivAt_sin 0
    have hsin : HasFDerivAt (fun x : Euc 2 => Real.sin (Real.arcsin (x 1 / 2) / (32 * w_don)))
        ((1 / (64 * w_don)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 := by
      change HasFDerivAt (Real.sin ∘ fun x : Euc 2 => Real.arcsin (x 1 / 2) / (32 * w_don))
        ((1 / (64 * w_don)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0
      exact (hd.comp_hasFDerivAt (0 : Euc 2) hg).congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
    exact (hsin.const_mul (2 : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun v => by simp; field_simp [hw0.ne']; ring)
  have hpi : HasFDerivAt (fun x : Euc 2 => fun i : Fin 2 =>
      ![x 0 * Real.cos (Real.arcsin (x 1 / 2) / (32 * w_don)) / Real.sqrt (1 - (x 1 / 2) ^ 2),
        2 * Real.sin (Real.arcsin (x 1 / 2) / (32 * w_don))] i)
      (ContinuousLinearMap.pi
        ![EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2),
          (1 / (32 * w_don)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)]) 0 := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i <;> [simpa using hc0; simpa using hc1]
  exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp (0 : Euc 2) hpi).fderiv

/-- Postcomposition of a regular annulus map with a chart. For arbitrary maps `H` and `F`: for explicit ones the kernel
would compare the two differently bracketed compositions factor by factor. -/
private lemma swP1MidJ_02D1_postcompose
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U V : Set Euc4} {F : Euc4 → Euc4} {H : Euc4 → M}
    (hU : IsOpen U) (hSub : cdx25B_annulus ⊆ U) (hF : ContDiffOn ℝ ∞ F U)
    (hFbij : ∀ z ∈ U, Function.Bijective (fderiv ℝ F z))
    (hV : IsOpen V) (hH : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ H V)
    (hHbij : ∀ z ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 (H z) ∘ H) z))
    (hmap : ∀ z ∈ cdx25B_annulus, F z ∈ V)
    (hinj : ∀ z₁ ∈ cdx25B_annulus, ∀ z₂ ∈ cdx25B_annulus, H (F z₁) = H (F z₂) → z₁ = z₂) :
    ∃ A : Cdx25B2RegularAnnulus M, ∀ z, A.F z = H (F z) :=
  ⟨{ U := U ∩ F ⁻¹' V
     F := fun z => H (F z)
     hU := hF.continuousOn.isOpen_inter_preimage hU hV
     hSub := fun z hz => ⟨hSub hz, hmap z hz⟩
     hcd := fun z hz => ((hH.contMDiffAt (hV.mem_nhds hz.2)).comp z
       ((contMDiffOn_iff_contDiffOn.mpr hF).contMDiffAt (hU.mem_nhds hz.1))).contMDiffWithinAt
     hbij := fun z hz => by
       have h1 := hHbij (F z) hz.2; have h2 := hFbij z hz.1
       have hd1 : DifferentiableAt ℝ (chartAt Euc4 (H (F z)) ∘ H) (F z) :=
         (contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_extChartAt (x := H (F z))).comp (F z)
           (hH.contMDiffAt (hV.mem_nhds hz.2)))).differentiableAt (by simp)
       have hd2 : DifferentiableAt ℝ F z := (hF.contDiffAt (hU.mem_nhds hz.1)).differentiableAt (by simp)
       change Function.Bijective (fderiv ℝ ((chartAt Euc4 (H (F z)) ∘ H) ∘ F) z)
       rw [fderiv_comp z hd1 hd2]; exact h1.comp h2
     hinj := fun z₁ hz₁ z₂ hz₂ hEq => hinj z₁ hz₁ z₂ hz₂ hEq }, fun _ => rfl⟩

/-- **Single Strictly-Monotone Donor Width-Reparam + Expansion Annulus (`swP1MidJ_02D1_donor_width_and_expand_annulus`)**:
Replaces `A_w + A_exp` with ONE explicit `Cdx25B2RegularAnnulus M` on `T_don` (`r_1 → 1/4`, **zero `δ_box` dip**):
- `s = 1`: `H_ref (r_1 • tgReflX2D b_q θ, ρ_w • tgReflX2D b_w ξ)`
- `s = 3/2`: `H_don ((1/4) • tgReflX2D b_q θ, tgReflX2D b_w ξ)`
- `cdx25B_annulus ⊆ H_don '' {r_1 ≤ ‖q‖ ≤ 1/4, ‖v‖ ≤ 1} ⊆ T_don.torusMap '' swarmFullThickTorus4D`
- `cdx25B_openAnnulus ⊆ H_don '' {r_1 < ‖q‖ < 1/4, ‖v‖ ≤ 1}` (100% disjoint from `modelPuncturedTorus4D`!). -/
theorem swP1MidJ_02D1_donor_width_and_expand_annulus
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {l : Qv.Q.S.κ} {α w_don : ℝ} {hα : |α| ≤ 1 / 16} {hw0 : 0 < w_don} {hw32 : w_don ≤ 1 / 32}
    (T_don : SwarmV5.SwarmLiftedParallelTorus Qv l false α w_don hα hw0 hw32)
    (T_ref : SwarmV5.SwarmLiftedParallelTorus Qv l false α (1 / 32) hα (by norm_num) le_rfl)
    {r_1 : ℝ} (hr1_pos : 0 < r_1) (hr1_lt8 : r_1 < 1 / 8) (b_q b_w : Bool) :
    let H_ref := (T_ref.torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap
    let H_don := (T_don.torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap
    ∃ ρ_max : ℝ, 0 < ρ_max ∧ ρ_max ≤ 4 * w_don ∧
      ∀ {ρ_w : ℝ}, 0 < ρ_w → ρ_w ≤ ρ_max →
        ∃ A : Cdx25B2RegularAnnulus M,
          (∀ q : attachingRegion,
            A.F (handleToEuc4 q.1) =
              H_ref (euc2ProdToEuc4 (r_1 • tgReflX2D b_q q.1.1.1, ρ_w • tgReflX2D b_w q.1.2.1))) ∧
          (∀ q : attachingRegion,
            A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              H_don (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D b_q q.1.1.1, tgReflX2D b_w q.1.2.1))) ∧
          A.F '' cdx25B_annulus ⊆
            H_don '' {z : Euc4 | r_1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 4 ∧
              ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ∧
          A.F '' cdx25B_openAnnulus ⊆
            H_don '' {z : Euc4 | r_1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1 / 4 ∧
              ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ∧
          A.F '' cdx25B_annulus ⊆ T_don.torusMap '' swarmFullThickTorus4D ∧
          Disjoint (A.F '' cdx25B_openAnnulus)
            ((T_don.torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D) := by
  intro H_ref H_don
  have hr1_lt : r_1 < 1 / 4 := by linarith
  let ψ := swP1MidJ_normReparam w_don
  have hψ_cd : ContDiffOn ℝ ∞ ψ (Metric.ball (0 : Euc 2) (8 * w_don)) :=
    swP1MidJ_normReparam_contDiffOn hw0 hw32
  have hfd_cont : ContinuousAt (fderiv ℝ ψ) 0 :=
    (hψ_cd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)).continuousAt
      (Metric.isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
  obtain ⟨δ_ψ, hδψ0, hδψ_close⟩ := Metric.continuousAt_iff.mp hfd_cont (1 / 2 : ℝ) (by norm_num)
  let ρ_max : ℝ := min (min (δ_ψ / 2) (4 * w_don)) (1 / 2)
  refine ⟨ρ_max, lt_min (lt_min (half_pos hδψ0) (by positivity)) (by norm_num),
    (min_le_left _ _).trans (min_le_right _ _), fun {ρ_w} hρ0 hρle => ?_⟩
  have hρ_lt1 : ρ_w < 1 := (hρle.trans (min_le_right _ _)).trans_lt (by norm_num)
  have hρ_4w : ρ_w ≤ 4 * w_don := hρle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρ_δ : 2 * ρ_w ≤ δ_ψ := by
    have := hρle.trans ((min_le_left _ _).trans (min_le_left _ _)); linarith
  let L_w : Euc 2 →L[ℝ] Euc 2 := fderiv ℝ ψ 0
  have hLw_eq := swP1MidJ_02D1_normReparam_fderiv_zero hw0
  have hlam_ge1 : (1 : ℝ) ≤ 1 / (32 * w_don) := by
    rw [one_le_div (by positivity)]; linarith
  have hLw_lower : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : Euc 2,
      ((1 - t) * ρ_w + t) * ‖v‖ ≤ ‖((1 - t) * ρ_w) • L_w v + t • v‖ := fun t ht v => by
    have h1t : 0 ≤ (1 - t) * ρ_w := mul_nonneg (by linarith [ht.2]) hρ0.le
    have ha : 0 ≤ (1 - t) * ρ_w + t := by linarith [ht.1]
    have hb : (1 - t) * ρ_w + t ≤ (1 - t) * ρ_w * (1 / (32 * w_don)) + t := by
      nlinarith only [h1t, hlam_ge1]
    have hLw0 : (L_w v) 0 = v 0 := by
      dsimp only [L_w]; rw [hLw_eq]; rfl
    have hLw1 : (L_w v) 1 = (1 / (32 * w_don)) * v 1 := by
      dsimp only [L_w]; rw [hLw_eq]; rfl
    have hsq : ‖((1 - t) * ρ_w) • L_w v + t • v‖ ^ 2 =
        (((1 - t) * ρ_w + t) * v 0) ^ 2 + (((1 - t) * ρ_w * (1 / (32 * w_don)) + t) * v 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hLw0, hLw1, Real.norm_eq_abs, sq_abs]
      ring
    have hvsq : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
    have hge : (((1 - t) * ρ_w + t) * ‖v‖) ^ 2 ≤ ‖((1 - t) * ρ_w) • L_w v + t • v‖ ^ 2 := by
      rw [mul_pow, hvsq, hsq]
      have hsq_ab : ((1 - t) * ρ_w + t) ^ 2 ≤ ((1 - t) * ρ_w * (1 / (32 * w_don)) + t) ^ 2 := by
        nlinarith only [ha, hb]
      nlinarith only [hsq_ab, sq_nonneg (v 0), sq_nonneg (v 1)]
    nlinarith only [hge, ha, norm_nonneg v, norm_nonneg (((1 - t) * ρ_w) • L_w v + t • v)]
  let rFn : ℝ → ℝ := fun s => r_1 + (1 / 4 - r_1) * (2 * (s - 1))
  let σFn : ℝ → ℝ := fun s => Real.smoothTransition (2 * (s - 1))
  let g_hom : ℝ → Euc 2 → Euc 2 := fun t x => (1 - t) • ψ (ρ_w • x) + t • x
  have hgt_lip : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Metric.ball (0 : Euc 2) (3 / 2),
      ∀ y ∈ Metric.ball (0 : Euc 2) (3 / 2),
      (ρ_w / 2) * ‖x - y‖ ≤ ‖g_hom t x - g_hom t y‖ := fun t ht x hx y hy => by
    let err : Euc 2 → Euc 2 := fun u => ψ (ρ_w • u) - ρ_w • L_w u
    have herr_mv : ‖err x - err y‖ ≤ (ρ_w / 2) * ‖x - y‖ := by
      have hconv : Convex ℝ (Metric.ball (0 : Euc 2) (3 / 2)) := convex_ball _ _
      exact hconv.norm_image_sub_le_of_norm_fderiv_le (f := err) (C := ρ_w / 2)
        (fun u hu => by
          have hu' : ρ_w • u ∈ Metric.ball (0 : Euc 2) (8 * w_don) := by
            rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ0.le]
            have := mem_ball_zero_iff.mp hu; nlinarith only [this, hρ0, hρ_4w, hw0]
          exact ((hψ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hu')).differentiableAt (by simp)).comp u
            (differentiableAt_id.const_smul ρ_w) |>.sub (L_w.differentiableAt.const_smul ρ_w))
        (fun u hu => by
          have hu_norm : ‖ρ_w • u‖ < δ_ψ := by
            rw [norm_smul, Real.norm_of_nonneg hρ0.le]
            have := mem_ball_zero_iff.mp hu; nlinarith only [this, hρ0, hρ_δ]
          have hu' : ρ_w • u ∈ Metric.ball (0 : Euc 2) (8 * w_don) := by
            rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ0.le]
            have := mem_ball_zero_iff.mp hu; nlinarith only [this, hρ0, hρ_4w, hw0]
          have hd : DifferentiableAt ℝ ψ (ρ_w • u) :=
            (hψ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hu')).differentiableAt (by simp)
          have hsc : HasFDerivAt (fun v : Euc 2 => ρ_w • v) (ρ_w • ContinuousLinearMap.id ℝ (Euc 2)) u :=
            (hasFDerivAt_id u).const_smul ρ_w
          have hfd : HasFDerivAt err (ρ_w • (fderiv ℝ ψ (ρ_w • u) - L_w)) u :=
            ((hd.hasFDerivAt.comp u hsc).sub (L_w.hasFDerivAt.const_smul ρ_w)).congr_fderiv
              (ContinuousLinearMap.ext fun v => by simp [smul_sub])
          rw [hfd.fderiv, norm_smul, Real.norm_of_nonneg hρ0.le]
          have hcl := hδψ_close (by rw [dist_zero_right]; exact hu_norm)
          rw [dist_eq_norm] at hcl; nlinarith only [hcl, hρ0]) hy hx
    have hsplit : g_hom t x - g_hom t y =
        (((1 - t) * ρ_w) • L_w (x - y) + t • (x - y)) + (1 - t) • (err x - err y) := by
      simp only [g_hom, err, map_sub, smul_sub, smul_smul]; abel
    rw [hsplit]
    have h1 := hLw_lower t ht (x - y)
    have h2 : ‖(1 - t) • (err x - err y)‖ ≤ (1 - t) * (ρ_w / 2) * ‖x - y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
      have h1t : 0 ≤ 1 - t := by linarith [ht.2]
      calc (1 - t) * ‖err x - err y‖ ≤ (1 - t) * ((ρ_w / 2) * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left herr_mv h1t
        _ = (1 - t) * (ρ_w / 2) * ‖x - y‖ := by ring
    have htri := norm_sub_norm_le (((1 - t) * ρ_w) • L_w (x - y) + t • (x - y)) (-((1 - t) • (err x - err y)))
    rw [sub_neg_eq_add, norm_neg] at htri
    have hcoef : ρ_w / 2 ≤ ((1 - t) * ρ_w + t) - (1 - t) * (ρ_w / 2) := by
      nlinarith only [ht.1, ht.2, hρ0, hρ_lt1]
    have hmul : (ρ_w / 2) * ‖x - y‖ ≤ (((1 - t) * ρ_w + t) - (1 - t) * (ρ_w / 2)) * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
    linarith [h1, h2, htri, hmul]
  have hgt_bij : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Metric.ball (0 : Euc 2) (3 / 2),
      Function.Bijective (fderiv ℝ (g_hom t) x) := fun t ht x hx => by
    have hx' : ρ_w • x ∈ Metric.ball (0 : Euc 2) (8 * w_don) := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ0.le]
      have := mem_ball_zero_iff.mp hx; nlinarith only [this, hρ0, hρ_4w, hw0]
    have hdψ : DifferentiableAt ℝ ψ (ρ_w • x) :=
      (hψ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hx')).differentiableAt (by simp)
    have hfd : fderiv ℝ (g_hom t) x =
        ((1 - t) * ρ_w) • fderiv ℝ ψ (ρ_w • x) + t • ContinuousLinearMap.id ℝ (Euc 2) := by
      have hsc : HasFDerivAt (fun v : Euc 2 => ρ_w • v) (ρ_w • ContinuousLinearMap.id ℝ (Euc 2)) x :=
        (hasFDerivAt_id x).const_smul ρ_w
      have h1 := ((hdψ.hasFDerivAt.comp x hsc).const_smul (1 - t)).add ((hasFDerivAt_id x).const_smul t)
      exact (h1.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [smul_smul])).fderiv
    have hinj : Function.Injective (fderiv ℝ (g_hom t) x) := by
      rw [injective_iff_map_eq_zero]; intro v hv
      rw [hfd] at hv
      have hcl : ‖fderiv ℝ ψ (ρ_w • x) - L_w‖ < 1 / 2 := by
        have hdx : dist (ρ_w • x) 0 < δ_ψ := by
          rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hρ0.le]
          have := mem_ball_zero_iff.mp hx; nlinarith only [this, hρ0, hρ_δ]
        have hlt := hδψ_close hdx
        rwa [dist_eq_norm] at hlt
      have h1 := hLw_lower t ht v
      have h2 : ‖((1 - t) * ρ_w) • (fderiv ℝ ψ (ρ_w • x) - L_w) v‖ ≤ (1 - t) * (ρ_w / 2) * ‖v‖ := by
        have h1t : 0 ≤ (1 - t) * ρ_w := mul_nonneg (by linarith [ht.2]) hρ0.le
        rw [norm_smul, Real.norm_of_nonneg h1t]
        have hop : ‖(fderiv ℝ ψ (ρ_w • x) - L_w) v‖ ≤ (1 / 2 : ℝ) * ‖v‖ :=
          ((fderiv ℝ ψ (ρ_w • x) - L_w).le_opNorm v).trans (mul_le_mul_of_nonneg_right hcl.le (norm_nonneg v))
        calc (1 - t) * ρ_w * ‖(fderiv ℝ ψ (ρ_w • x) - L_w) v‖
            ≤ (1 - t) * ρ_w * ((1 / 2 : ℝ) * ‖v‖) := mul_le_mul_of_nonneg_left hop h1t
          _ = (1 - t) * (ρ_w / 2) * ‖v‖ := by ring
      have hsplit : (((1 - t) * ρ_w) • fderiv ℝ ψ (ρ_w • x) + t • ContinuousLinearMap.id ℝ (Euc 2)) v =
          (((1 - t) * ρ_w) • L_w v + t • v) + ((1 - t) * ρ_w) • (fderiv ℝ ψ (ρ_w • x) - L_w) v := by
        simp [smul_sub]; abel
      rw [hsplit] at hv
      have htri := norm_sub_norm_le (((1 - t) * ρ_w) • L_w v + t • v) (-(((1 - t) * ρ_w) • (fderiv ℝ ψ (ρ_w • x) - L_w) v))
      rw [sub_neg_eq_add, hv, norm_zero, norm_neg] at htri
      have hcoef : ρ_w / 2 ≤ ((1 - t) * ρ_w + t) - (1 - t) * (ρ_w / 2) := by
        nlinarith only [ht.1, ht.2, hρ0, hρ_lt1]
      have hmul : (ρ_w / 2) * ‖v‖ ≤ (((1 - t) * ρ_w + t) - (1 - t) * (ρ_w / 2)) * ‖v‖ :=
        mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
      have hv0 : ‖v‖ ≤ 0 := by nlinarith only [h1, h2, htri, hmul, hρ0, norm_nonneg v]
      exact norm_le_zero_iff.mp hv0
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Build Euclidean annulus `A_euc` on open `U_e := {3/4 < ‖euc4FstCLM z‖ < 7/4, ‖euc4SndCLM z‖ < 3/2, 0 < rFn ‖euc4FstCLM z‖}`:
  let U_e : Set Euc4 := {z : Euc4 | 3 / 4 < ‖euc4FstCLM z‖ ∧
    ‖euc4FstCLM z‖ < 7 / 4 ∧ 0 < rFn ‖euc4FstCLM z‖ ∧ ‖euc4SndCLM z‖ < 3 / 2}
  have hUe_open : IsOpen U_e :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
        ((isOpen_lt continuous_const (by fun_prop : Continuous fun z : Euc4 => rFn ‖euc4FstCLM z‖)).inter
          (isOpen_lt euc4SndCLM.continuous.norm continuous_const)))
  let F_e : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((rFn ‖euc4FstCLM z‖ / ‖euc4FstCLM z‖) • tgReflX2D b_q (euc4FstCLM z),
      g_hom (σFn ‖euc4FstCLM z‖) (tgReflX2D b_w (euc4SndCLM z)))
  have hFe_cd : ContDiffOn ℝ ∞ F_e U_e := fun z hz => by
    have hne : euc4FstCLM z ≠ 0 := norm_ne_zero_iff.mp (by linarith [hz.1])
    have hn_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖euc4FstCLM w‖) z :=
      (contDiffAt_norm ℝ hne).comp z euc4FstCLM.contDiff.contDiffAt
    have hrFn_cd : ContDiff ℝ ∞ rFn :=
      contDiff_const.add (contDiff_const.mul (contDiff_const.mul (contDiff_id.sub contDiff_const)))
    have hr_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => rFn ‖euc4FstCLM w‖ / ‖euc4FstCLM w‖) z :=
      (hrFn_cd.contDiffAt.comp z hn_cd).div hn_cd (norm_ne_zero_iff.mpr hne)
    have hσFn_cd : ContDiff ℝ ∞ σFn :=
      Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
    have hσ_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => σFn ‖euc4FstCLM w‖) z :=
      hσFn_cd.contDiffAt.comp z hn_cd
    have hξ_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => tgReflX2D b_w (euc4SndCLM w)) z :=
      ((tgReflX2D b_w).contDiff.comp euc4SndCLM.contDiff).contDiffAt
    have hρξ_mem : ρ_w • tgReflX2D b_w (euc4SndCLM z) ∈ Metric.ball (0 : Euc 2) (8 * w_don) := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ0.le, tgReflX2D_norm]
      nlinarith only [hz.2.2.2, hρ0, hρ_4w, hw0]
    have hψ_at : ContDiffAt ℝ ∞ (fun w : Euc4 => ψ (ρ_w • tgReflX2D b_w (euc4SndCLM w))) z :=
      ContDiffAt.comp (g := ψ) z (hψ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hρξ_mem)) (hξ_cd.const_smul ρ_w)
    have h1 : ContDiffAt ℝ ∞ (fun w : Euc4 => (rFn ‖euc4FstCLM w‖ / ‖euc4FstCLM w‖) • tgReflX2D b_q (euc4FstCLM w)) z :=
      hr_cd.smul ((tgReflX2D b_q).contDiff.comp euc4FstCLM.contDiff).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun w : Euc4 => g_hom (σFn ‖euc4FstCLM w‖) (tgReflX2D b_w (euc4SndCLM w))) z :=
      ((contDiffAt_const.sub hσ_cd).smul hψ_at).add (hσ_cd.smul hξ_cd)
    exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z (h1.prodMk h2)).contDiffWithinAt
  have hFe_inj : Set.InjOn F_e U_e := fun z₁ hz₁ z₂ hz₂ hEq => by
    have hp := congrArg euc4ToEuc2Prod hEq
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hp
    have h1 : (rFn ‖euc4FstCLM z₁‖ / ‖euc4FstCLM z₁‖) • tgReflX2D b_q (euc4FstCLM z₁) =
        (rFn ‖euc4FstCLM z₂‖ / ‖euc4FstCLM z₂‖) • tgReflX2D b_q (euc4FstCLM z₂) := congrArg Prod.fst hp
    have hnorm1 : ‖(rFn ‖euc4FstCLM z₁‖ / ‖euc4FstCLM z₁‖) • tgReflX2D b_q (euc4FstCLM z₁)‖ = rFn ‖euc4FstCLM z₁‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hz₁.2.2.1.le (norm_nonneg _)), tgReflX2D_norm,
        div_mul_cancel₀ _ (by linarith [hz₁.1])]
    have hnorm2 : ‖(rFn ‖euc4FstCLM z₂‖ / ‖euc4FstCLM z₂‖) • tgReflX2D b_q (euc4FstCLM z₂)‖ = rFn ‖euc4FstCLM z₂‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hz₂.2.2.1.le (norm_nonneg _)), tgReflX2D_norm,
        div_mul_cancel₀ _ (by linarith [hz₂.1])]
    have hr_eq : rFn ‖euc4FstCLM z₁‖ = rFn ‖euc4FstCLM z₂‖ := by rw [← hnorm1, ← hnorm2, h1]
    have hn_eq : ‖euc4FstCLM z₁‖ = ‖euc4FstCLM z₂‖ := by dsimp only [rFn] at hr_eq; nlinarith only [hr_eq, hr1_lt]
    rw [hn_eq] at h1
    have hfst_eq : euc4FstCLM z₁ = euc4FstCLM z₂ := by
      have hsc := smul_right_injective (Euc 2) (div_ne_zero hz₂.2.2.1.ne' (by linarith [hz₂.1])) h1
      have := congrArg (tgReflX2D b_q) hsc; rwa [tgReflX2D_invol, tgReflX2D_invol] at this
    have h2 : g_hom (σFn ‖euc4FstCLM z₁‖) (tgReflX2D b_w (euc4SndCLM z₁)) =
        g_hom (σFn ‖euc4FstCLM z₂‖) (tgReflX2D b_w (euc4SndCLM z₂)) := congrArg Prod.snd hp
    rw [hn_eq] at h2
    have hσ_mem : σFn ‖euc4FstCLM z₂‖ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hlip := hgt_lip _ hσ_mem (tgReflX2D b_w (euc4SndCLM z₁))
      (by rw [mem_ball_zero_iff, tgReflX2D_norm]; exact hz₁.2.2.2)
      (tgReflX2D b_w (euc4SndCLM z₂)) (by rw [mem_ball_zero_iff, tgReflX2D_norm]; exact hz₂.2.2.2)
    rw [h2, sub_self, norm_zero] at hlip
    have hdiff0 : tgReflX2D b_w (euc4SndCLM z₁) - tgReflX2D b_w (euc4SndCLM z₂) = 0 :=
      norm_le_zero_iff.mp (by nlinarith only [hlip, hρ0, norm_nonneg (tgReflX2D b_w (euc4SndCLM z₁) - tgReflX2D b_w (euc4SndCLM z₂))])
    have hsnd_eq : euc4SndCLM z₁ = euc4SndCLM z₂ := by
      have := congrArg (tgReflX2D b_w) (sub_eq_zero.mp hdiff0)
      rwa [tgReflX2D_invol, tgReflX2D_invol] at this
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    congr 1; exact Prod.ext hfst_eq hsnd_eq
  have hFe_bij : ∀ z ∈ U_e, Function.Bijective (fderiv ℝ F_e z) := fun z hz => by
    have hdF : DifferentiableAt ℝ F_e z := (hFe_cd.contDiffAt (hUe_open.mem_nhds hz)).differentiableAt (by simp)
    have hrad_bij : Function.Bijective (fderiv ℝ (fun u : Euc 2 => (rFn ‖u‖ / ‖u‖) • tgReflX2D b_q u) (euc4FstCLM z)) := by
      let ρ_map : Euc 2 → Euc 2 := fun u => (rFn ‖u‖ / ‖u‖) • u
      have hne : euc4FstCLM z ≠ 0 := norm_ne_zero_iff.mp (by linarith [hz.1])
      have hdiff_r : HasDerivAt rFn (2 * (1 / 4 - r_1)) ‖euc4FstCLM z‖ := by
        have h1 : HasDerivAt (fun s : ℝ => r_1 + (1 / 4 - r_1) * (2 * (s - 1)))
            (0 + (1 / 4 - r_1) * (2 * (1 - 0))) ‖euc4FstCLM z‖ :=
          (hasDerivAt_const ‖euc4FstCLM z‖ r_1).add
            ((((hasDerivAt_id ‖euc4FstCLM z‖).sub (hasDerivAt_const _ 1)).const_mul 2).const_mul (1 / 4 - r_1))
        convert h1 using 1; ring
      have hbij_ρ := swP1MidJ_02D1_radMap_fderiv_bij hne hz.2.2.1 hdiff_r (by linarith)
      have hfun : (fun u : Euc 2 => (rFn ‖u‖ / ‖u‖) • tgReflX2D b_q u) = tgReflX2D b_q ∘ ρ_map :=
        funext fun u => by simp [ρ_map, map_smul]
      have hd_ρ : DifferentiableAt ℝ ρ_map (euc4FstCLM z) := by
        have hn_cd : ContDiffAt ℝ ∞ (fun u : Euc 2 => ‖u‖) (euc4FstCLM z) := contDiffAt_norm ℝ hne
        have hn := hn_cd.differentiableAt (by simp)
        have hq_d : DifferentiableAt ℝ (fun u : Euc 2 => rFn ‖u‖ / ‖u‖) (euc4FstCLM z) :=
          ((hdiff_r.differentiableAt.comp _ hn).mul (hn.inv (norm_ne_zero_iff.mpr hne))).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun u => by simp [div_eq_mul_inv])
        exact hq_d.smul differentiableAt_id
      rw [hfun, fderiv_comp _ (tgReflX2D b_q).differentiableAt hd_ρ, (tgReflX2D b_q).fderiv]
      have hrefl_bij : Function.Bijective (tgReflX2D b_q) :=
        ⟨fun a b hab => by have := congrArg (tgReflX2D b_q) hab; rwa [tgReflX2D_invol, tgReflX2D_invol] at this,
         fun y => ⟨tgReflX2D b_q y, tgReflX2D_invol b_q y⟩⟩
      exact hrefl_bij.comp hbij_ρ
    let ι₂ : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))
    have hinj : Function.Injective (fderiv ℝ F_e z) := by
      rw [injective_iff_map_eq_zero]; intro v hv
      have hfst_d : DifferentiableAt ℝ (fun u : Euc 2 => (rFn ‖u‖ / ‖u‖) • tgReflX2D b_q u) (euc4FstCLM z) := by
        have hne : euc4FstCLM z ≠ 0 := norm_ne_zero_iff.mp (by linarith [hz.1])
        have hn_cd : ContDiffAt ℝ ∞ (fun u : Euc 2 => ‖u‖) (euc4FstCLM z) := contDiffAt_norm ℝ hne
        have hn := hn_cd.differentiableAt (by simp)
        have hr_d : DifferentiableAt ℝ (fun u : Euc 2 => rFn ‖u‖) (euc4FstCLM z) :=
          (differentiableAt_const r_1).add ((differentiableAt_const (1 / 4 - r_1)).mul
            ((differentiableAt_const (2 : ℝ)).mul (hn.sub (differentiableAt_const 1))))
        have hq_d : DifferentiableAt ℝ (fun u : Euc 2 => rFn ‖u‖ / ‖u‖) (euc4FstCLM z) :=
          (hr_d.mul (hn.inv (norm_ne_zero_iff.mpr hne))).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun u => by simp [div_eq_mul_inv])
        exact hq_d.smul (tgReflX2D b_q).differentiableAt
      have heq_f : euc4FstCLM ∘ F_e = (fun u : Euc 2 => (rFn ‖u‖ / ‖u‖) • tgReflX2D b_q u) ∘ euc4FstCLM :=
        funext fun w => swP1MidJ_02D1_fst_mk _ _
      have hu1 := (euc4FstCLM.hasFDerivAt.comp z hdF.hasFDerivAt).unique
        (by rw [heq_f]; exact hfst_d.hasFDerivAt.comp z euc4FstCLM.hasFDerivAt)
      have h1 : fderiv ℝ (fun u : Euc 2 => (rFn ‖u‖ / ‖u‖) • tgReflX2D b_q u) (euc4FstCLM z) (euc4FstCLM v) = 0 := by
        have := congrArg (fun T : Euc4 →L[ℝ] Euc 2 => T v) hu1; simpa [hv] using this.symm
      have hf0 : euc4FstCLM v = 0 := hrad_bij.1 (h1.trans (map_zero _).symm)
      have hv_eq : v = ι₂ (euc4SndCLM v) := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod v, show euc4ToEuc2Prod v = (0, (euc4ToEuc2Prod v).2) from Prod.ext hf0 rfl]; rfl
      have hslice_eq : (fun w : Euc 2 => euc4SndCLM (F_e (euc2ProdToEuc4 (euc4FstCLM z, w)))) =
          g_hom (σFn ‖euc4FstCLM z‖) ∘ tgReflX2D b_w := funext fun w => by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hf' : euc4FstCLM (euc2ProdToEuc4 (euc4FstCLM z, w)) = euc4FstCLM z := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hs' : euc4SndCLM (euc2ProdToEuc4 (euc4FstCLM z, w)) = w := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hf', hs']; rfl
      have hin : HasFDerivAt (fun w : Euc 2 => euc2ProdToEuc4 (euc4FstCLM z, w)) ι₂ (euc4SndCLM z) :=
        euc2ProdToEuc4CLM.hasFDerivAt.comp _ ((hasFDerivAt_const (euc4FstCLM z) _).prodMk (hasFDerivAt_id _))
      have hdF' : HasFDerivAt F_e (fderiv ℝ F_e z) ((fun w : Euc 2 => euc2ProdToEuc4 (euc4FstCLM z, w)) (euc4SndCLM z)) := by
        change HasFDerivAt F_e (fderiv ℝ F_e z) (euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z))
        rw [show euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) = z from euc2ProdToEuc4_euc4ToEuc2Prod z]
        exact hdF.hasFDerivAt
      have hdg : DifferentiableAt ℝ (g_hom (σFn ‖euc4FstCLM z‖)) (tgReflX2D b_w (euc4SndCLM z)) := by
        have hmem : ρ_w • tgReflX2D b_w (euc4SndCLM z) ∈ Metric.ball (0 : Euc 2) (8 * w_don) := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ0.le, tgReflX2D_norm]
          nlinarith only [hz.2.2.2, hρ0, hρ_4w, hw0]
        have hd1 : DifferentiableAt ℝ (fun u : Euc 2 => (1 - σFn ‖euc4FstCLM z‖) • ψ (ρ_w • u)) (tgReflX2D b_w (euc4SndCLM z)) :=
          (((hψ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hmem)).differentiableAt (by simp)).comp _
            (differentiableAt_id.const_smul ρ_w)).const_smul (1 - σFn ‖euc4FstCLM z‖)
        exact hd1.add (differentiableAt_id.const_smul (σFn ‖euc4FstCLM z‖))
      have hcomp2 : HasFDerivAt (fun w : Euc 2 => euc4SndCLM (F_e (euc2ProdToEuc4 (euc4FstCLM z, w))))
          (euc4SndCLM.comp ((fderiv ℝ F_e z).comp ι₂)) (euc4SndCLM z) := by
        have hmid := hdF'.comp (euc4SndCLM z) hin
        exact euc4SndCLM.hasFDerivAt.comp (euc4SndCLM z) hmid
      have h2 := congrArg (fun T : Euc 2 →L[ℝ] Euc 2 => T (euc4SndCLM v))
        (hcomp2.unique (by rw [hslice_eq]; exact hdg.hasFDerivAt.comp _ (tgReflX2D b_w).hasFDerivAt))
      simp only [ContinuousLinearMap.comp_apply] at h2
      rw [← hv_eq, hv, map_zero] at h2
      have hσ_mem : σFn ‖euc4FstCLM z‖ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      have hgb := hgt_bij _ hσ_mem (tgReflX2D b_w (euc4SndCLM z))
        (by rw [mem_ball_zero_iff, tgReflX2D_norm]; exact hz.2.2.2)
      have hs0' := hgb.1 (h2.symm.trans (map_zero _).symm)
      have hs0 : euc4SndCLM v = 0 := by
        have := congrArg (tgReflX2D b_w) hs0'; rwa [tgReflX2D_invol, map_zero] at this
      rw [hv_eq, hs0, map_zero]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hSubUe : cdx25B_annulus ⊆ U_e := fun z hz => by
    have h1 : 1 ≤ ‖euc4FstCLM z‖ := hz.1
    have h2 : ‖euc4FstCLM z‖ ≤ 3 / 2 := hz.2.1
    have h3 : ‖euc4SndCLM z‖ ≤ 1 := hz.2.2
    exact ⟨by linarith, by linarith, by dsimp only [rFn]; nlinarith only [h1, hr1_pos, hr1_lt], by linarith⟩
  let A_euc : Cdx25B2RegularAnnulus Euc4 := {
    U := U_e
    F := F_e
    hU := hUe_open
    hSub := hSubUe
    hcd := contMDiffOn_iff_contDiffOn.mpr hFe_cd
    hbij := fun z hz => by simpa [chartAt, Function.comp_def] using hFe_bij z hz
    hinj := hFe_inj.mono hSubUe }
  -- Postcompose `A_euc` with `H_don`:
  let U₀ := torusThickOpenDom ∩ torusNormalScale (1 / 2) ⁻¹' T_don.torusOpenDom
  obtain ⟨hU₀, hFcd, hFbij⟩ := cdx25B2_precomp_regular isOpen_torusThickOpenDom T_don.htor_open
    T_don.htor_cd T_don.htor_bij (contDiffOn_torusNormalScale (1 / 2))
    (fun _ hz => torusNormalScale_bijective_fderiv (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hz)
  let U₁ := chordDomA3 ∩ torusChordMap ⁻¹' U₀
  obtain ⟨hU₁, hHcd, hHbij⟩ := cdx25B2_precomp_regular isOpen_chordDomA3 hU₀
    hFcd hFbij chordMap_smooth_A3 chordMap_bijective_fderiv_A3
  have hHalf : ∀ {w : Euc4}, w ∈ swarmFullThickTorus4D → torusNormalScale (1 / 2) w ∈ swarmFullThickTorus4D := by
    rintro _ ⟨θ, φ, v, hθ, hφ, hv, rfl⟩
    rw [torusNormalScale_torusThickMap hθ hφ hv]
    exact ⟨θ, φ, (1 / 2 : ℝ) • v, hθ, hφ, by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith, rfl⟩
  have hmem_U₁ : ∀ w : Euc4, ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 → ‖(euc4ToEuc2Prod w).2‖ ≤ 1 →
      w ∈ U₁ ∧ torusChordMap w ∈ swarmFullThickTorus4D := fun w hq hv => by
    have hfull : torusChordMap w ∈ swarmFullThickTorus4D := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod w]
      exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (by change ‖(euc4ToEuc2Prod w).1‖ ≤ 1; linarith) hv
    exact ⟨⟨⟨by change ‖(euc4ToEuc2Prod w).1‖ < 1; linarith, by change ‖(euc4ToEuc2Prod w).2‖ < 3 / 2; linarith⟩,
      ⟨(swarmFullThickTorus4D_subset_openDom hfull).1, T_don.htor_dom_full (hHalf hfull)⟩⟩, hfull⟩
  let B_box : Set Euc4 := {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1}
  have hH_inj : Set.InjOn H_don B_box := fun w₁ hw₁ w₂ hw₂ hEq => by
    have hf1 := (hmem_U₁ w₁ hw₁.1 hw₁.2).2; have hf2 := (hmem_U₁ w₂ hw₂.1 hw₂.2).2
    have hts := T_don.htor_inj_full (hHalf hf1) (hHalf hf2) hEq
    have hcm := torusNormalScale_injOn (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (swarmFullThickTorus4D_subset_openDom hf1).1 (swarmFullThickTorus4D_subset_openDom hf2).1 hts
    have h1 := (torusChordInv_torusChordMap (by linarith [hw₁.1]) (by linarith [hw₁.2])).2
    have h2 := (torusChordInv_torusChordMap (by linarith [hw₂.1]) (by linarith [hw₂.2])).2
    rw [← h1, ← h2, hcm]
  have hFe_box : ∀ z ∈ cdx25B_annulus,
      r_1 ≤ ‖(euc4ToEuc2Prod (F_e z)).1‖ ∧ ‖(euc4ToEuc2Prod (F_e z)).1‖ ≤ 1 / 4 ∧
      ‖(euc4ToEuc2Prod (F_e z)).2‖ ≤ 1 ∧
      (z ∈ cdx25B_openAnnulus → r_1 ≤ ‖(euc4ToEuc2Prod (F_e z)).1‖ ∧ ‖(euc4ToEuc2Prod (F_e z)).1‖ < 1 / 4) := fun z hz => by
    have hz1 : 1 ≤ ‖euc4FstCLM z‖ := hz.1
    have hz2 : ‖euc4FstCLM z‖ ≤ 3 / 2 := hz.2.1
    have hz3 : ‖euc4SndCLM z‖ ≤ 1 := hz.2.2
    have hr_pos : 0 < rFn ‖euc4FstCLM z‖ := by dsimp only [rFn]; nlinarith only [hz1, hr1_pos, hr1_lt]
    have hnorm1 : ‖(euc4ToEuc2Prod (F_e z)).1‖ = rFn ‖euc4FstCLM z‖ := by
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le (norm_nonneg _)),
        tgReflX2D_norm, div_mul_cancel₀ _ (by linarith)]
    have hnorm2 : ‖(euc4ToEuc2Prod (F_e z)).2‖ ≤ 1 := by
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      set t := σFn ‖euc4FstCLM z‖
      have ht0 : 0 ≤ t := Real.smoothTransition.nonneg _; have ht1 : t ≤ 1 := Real.smoothTransition.le_one _
      have hψ1 : ‖ψ (ρ_w • tgReflX2D b_w (euc4SndCLM z))‖ < 1 :=
        swP1MidJ_normReparam_norm_lt_one hw0 hw32 (by
          rw [norm_smul, Real.norm_of_nonneg hρ0.le, tgReflX2D_norm]; nlinarith only [hz3, hρ0, hρ_4w, hw0])
      have hx1 : ‖tgReflX2D b_w (euc4SndCLM z)‖ ≤ 1 := by rw [tgReflX2D_norm]; exact hz3
      exact (norm_add_le _ _).trans (by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_smul, Real.norm_of_nonneg ht0]
        nlinarith only [ht0, ht1, hψ1, hx1])
    refine ⟨by rw [hnorm1]; dsimp only [rFn]; nlinarith only [hz1, hr1_lt],
      by rw [hnorm1]; dsimp only [rFn]; nlinarith only [hz2, hr1_lt], hnorm2, fun ho => ?_⟩
    have ho1 : 1 ≤ ‖euc4FstCLM z‖ := ho.1
    have ho2 : ‖euc4FstCLM z‖ < 3 / 2 := ho.2.1
    rw [hnorm1]; dsimp only [rFn]; exact ⟨by nlinarith only [ho1, hr1_lt], by nlinarith only [ho2, hr1_lt]⟩
  obtain ⟨A_M, hA_M⟩ := swP1MidJ_02D1_postcompose (F := F_e) (H := H_don) hUe_open hSubUe hFe_cd hFe_bij
    hU₁ hHcd hHbij (fun z hz => (hmem_U₁ (F_e z) (hFe_box z hz).2.1 (hFe_box z hz).2.2.1).1)
    (fun z₁ hz₁ z₂ hz₂ hEq =>
      hFe_inj (hSubUe hz₁) (hSubUe hz₂) (hH_inj ⟨(hFe_box z₁ hz₁).2.1, (hFe_box z₁ hz₁).2.2.1⟩
        ⟨(hFe_box z₂ hz₂).2.1, (hFe_box z₂ hz₂).2.2.1⟩ hEq))
  refine ⟨A_M, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    have hq1 : ‖euc4FstCLM (handleToEuc4 q.1)‖ = 1 := by
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1.1, q.1.2.1))).1‖ = 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_sphere_zero_iff_norm.mp q.2
    have hq1_e : euc4FstCLM (handleToEuc4 q.1) = q.1.1.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1.1, q.1.2.1))).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hq2_e : euc4SndCLM (handleToEuc4 q.1) = q.1.2.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1.1, q.1.2.1))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hσ0 : σFn 1 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have hr0' : rFn 1 = r_1 := by dsimp only [rFn]; ring
    rw [hA_M]
    dsimp only [F_e, g_hom]; rw [hq1, hq1_e, hq2_e, hσ0, hr0', div_one, sub_zero, one_smul, zero_smul, add_zero]
    exact swP1MidJ_parTorus_chord_eq_unitWidth T_don T_ref
      (by rw [norm_smul, Real.norm_of_nonneg hr1_pos.le, tgReflX2D_norm, mem_sphere_zero_iff_norm.mp q.2, mul_one]; exact hr1_lt8)
      (by rw [norm_smul, Real.norm_of_nonneg hρ0.le, tgReflX2D_norm]; nlinarith only [mem_closedBall_zero_iff.mp q.1.2.2, hρ0, hρ_4w, hw0])
  · intro q
    have hq1 : ‖euc4FstCLM (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))‖ = 3 / 2 := by
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = 3 / 2
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hq1_e : euc4FstCLM (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = (3 / 2 : ℝ) • q.1.1.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hq2_e : euc4SndCLM (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = q.1.2.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hσ1 : σFn (3 / 2) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have hr32 : rFn (3 / 2) = 1 / 4 := by dsimp only [rFn]; ring
    rw [hA_M]
    dsimp only [F_e, g_hom]
    rw [hq1, hq1_e, hq2_e, hσ1, hr32, sub_self, zero_smul, zero_add, one_smul, map_smul, smul_smul]
    norm_num
  · rintro _ ⟨z, hz, rfl⟩
    rw [hA_M]
    exact ⟨F_e z, ⟨(hFe_box z hz).1, (hFe_box z hz).2.1, (hFe_box z hz).2.2.1⟩, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hz_a : z ∈ cdx25B_annulus := ⟨hz.1, hz.2.1.le, hz.2.2⟩
    have ho := (hFe_box z hz_a).2.2.2 hz
    rw [hA_M]
    exact ⟨F_e z, ⟨ho.1, ho.2, (hFe_box z hz_a).2.2.1⟩, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [hA_M]
    exact ⟨torusNormalScale (1 / 2) (torusChordMap (F_e z)),
      hHalf (hmem_U₁ (F_e z) (hFe_box z hz).2.1 (hFe_box z hz).2.2.1).2, rfl⟩
  · rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hEq⟩
    rw [hA_M] at hEq
    have hz_a : z ∈ cdx25B_annulus := ⟨hz.1, hz.2.1.le, hz.2.2⟩
    have ho := (hFe_box z hz_a).2.2.2 hz
    have hf1 := (hmem_U₁ (F_e z) (hFe_box z hz_a).2.1 (hFe_box z hz_a).2.2.1).2
    rcases hw with ⟨⟨⟨θ, φ⟩, vw⟩, ⟨hp, _⟩, rfl⟩
    have hfull_w : torusThickMap θ.1 φ.1 vw.1 ∈ swarmFullThickTorus4D :=
      ⟨θ.1, φ.1, vw.1, mem_sphere_zero_iff_norm.mp θ.2, mem_sphere_zero_iff_norm.mp φ.2,
        mem_closedBall_zero_iff.mp vw.2, rfl⟩
    have hts := T_don.htor_inj_full (hHalf hf1) (hHalf hfull_w) hEq.symm
    have hcm := torusNormalScale_injOn (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (swarmFullThickTorus4D_subset_openDom hf1).1 (swarmFullThickTorus4D_subset_openDom hfull_w).1 hts
    have hcd := torusChordInv_torusChordMap (w := F_e z) (by linarith [ho.2]) (by linarith [(hFe_box z hz_a).2.2.1])
    have h1 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp vw.2)
    have hsq := torusChordInv_fst_norm_sq (hcm ▸ hcd.1)
    rw [h1.1, h1.2.1, ← hcm, hcd.2] at hsq
    change (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 at hp
    nlinarith only [hp, hsq, ho.2, norm_nonneg (euc4ToEuc2Prod (F_e z)).1]

/-- **Vertical Lift & `flipW`/`b_pole` Unwinding Annulus (`swP1MidJ_02D1_vert_rot_annulus`)**:
Smoothly unwinds `SwP1Wire_03A`'s arbitrary `tgReflY2D flipW (tgReflX2D b_pole ξ)` into pure
`tgReflX2D (flipW == b_pole) ξ` via a smooth 0-or-π `SO(2)` rotation while lifting `‖v‖` from
`R_in` to `R_sync` inside `‖u‖ ≤ ρ_w`. -/
theorem swP1MidJ_02D1_vert_rot_annulus
    {R_in R_sync ρ_w : ℝ} (hRin : 0 < R_in) (hRlt : R_in < R_sync) (hρ0 : 0 < ρ_w)
    (flipW b_pole : Bool) :
    ∃ A_vert : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion,
        A_vert.F (handleToEuc4 q.1) =
          euc2ProdToEuc4 (ρ_w • tgReflY2D flipW (tgReflX2D b_pole q.1.2.1), R_in • q.1.1.1)) ∧
      (∀ q : attachingRegion,
        A_vert.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          euc2ProdToEuc4 (ρ_w • tgReflX2D (flipW == b_pole) q.1.2.1, R_sync • q.1.1.1)) ∧
      (∀ z ∈ cdx25B_annulus,
        R_in ≤ ‖(euc4ToEuc2Prod (A_vert.F z)).2‖ ∧ ‖(euc4ToEuc2Prod (A_vert.F z)).2‖ ≤ R_sync ∧
        (z ∈ cdx25B_openAnnulus → ‖(euc4ToEuc2Prod (A_vert.F z)).2‖ < R_sync) ∧
        (1 < ‖(euc4ToEuc2Prod z).1‖ → R_in < ‖(euc4ToEuc2Prod (A_vert.F z)).2‖) ∧
        ‖(euc4ToEuc2Prod (A_vert.F z)).1‖ ≤ ρ_w) := by
  let b_eff : Bool := (flipW == b_pole)
  let θ_tot : ℝ := if flipW then 0 else Real.pi
  let rFn : ℝ → ℝ := fun s => R_in + (R_sync - R_in) * (2 * (s - 1))
  let αFn : ℝ → ℝ := fun s => θ_tot * (1 - Real.smoothTransition (2 * (s - 1)))
  let U : Set Euc4 := {z : Euc4 | 3 / 4 < ‖euc4FstCLM z‖ ∧ 0 < rFn ‖euc4FstCLM z‖}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      (isOpen_lt continuous_const (by fun_prop : Continuous fun z : Euc4 => rFn ‖euc4FstCLM z‖))
  let F : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (ρ_w • rotAngle2D (αFn ‖euc4FstCLM z‖) (tgReflX2D b_eff (euc4SndCLM z)),
      (rFn ‖euc4FstCLM z‖ / ‖euc4FstCLM z‖) • euc4FstCLM z)
  have hF_cd : ContDiffOn ℝ ∞ F U := fun z hz => by
    have hne : euc4FstCLM z ≠ 0 := norm_ne_zero_iff.mp (by linarith [hz.1])
    have hn : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖euc4FstCLM w‖) z :=
      (contDiffAt_norm ℝ hne).comp z euc4FstCLM.contDiff.contDiffAt
    have hrFn_cd : ContDiff ℝ ∞ rFn :=
      contDiff_const.add (contDiff_const.mul (contDiff_const.mul (contDiff_id.sub contDiff_const)))
    have hr : ContDiffAt ℝ ∞ (fun w : Euc4 => rFn ‖euc4FstCLM w‖ / ‖euc4FstCLM w‖) z :=
      (hrFn_cd.contDiffAt.comp z hn).div hn (norm_ne_zero_iff.mpr hne)
    have hαFn_cd : ContDiff ℝ ∞ αFn :=
      contDiff_const.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
        (contDiff_const.mul (contDiff_id.sub contDiff_const))))
    have hα : ContDiffAt ℝ ∞ (fun w : Euc4 => αFn ‖euc4FstCLM w‖) z := hαFn_cd.contDiffAt.comp z hn
    have hrot : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => rotAngle2D p.1 p.2) := by
      unfold rotAngle2D
      have h0 : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => p.2 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
      have h1 : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => p.2 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      fin_cases i
      · exact ((Real.contDiff_cos.comp contDiff_fst).mul h0).sub ((Real.contDiff_sin.comp contDiff_fst).mul h1)
      · exact ((Real.contDiff_sin.comp contDiff_fst).mul h0).add ((Real.contDiff_cos.comp contDiff_fst).mul h1)
    have hu := (hrot.contDiffAt.comp z (hα.prodMk ((tgReflX2D b_eff).contDiff.comp euc4SndCLM.contDiff).contDiffAt)).const_smul ρ_w
    exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z (hu.prodMk (hr.smul euc4FstCLM.contDiff.contDiffAt))).contDiffWithinAt
  have hF_inj : Set.InjOn F U := fun z₁ hz₁ z₂ hz₂ hEq => by
    have hp := congrArg euc4ToEuc2Prod hEq
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hp
    have h2 : (rFn ‖euc4FstCLM z₁‖ / ‖euc4FstCLM z₁‖) • euc4FstCLM z₁ =
        (rFn ‖euc4FstCLM z₂‖ / ‖euc4FstCLM z₂‖) • euc4FstCLM z₂ := congrArg Prod.snd hp
    have hnorm1 : ‖(rFn ‖euc4FstCLM z₁‖ / ‖euc4FstCLM z₁‖) • euc4FstCLM z₁‖ = rFn ‖euc4FstCLM z₁‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hz₁.2.le (norm_nonneg _)), div_mul_cancel₀ _ (by linarith [hz₁.1])]
    have hnorm2 : ‖(rFn ‖euc4FstCLM z₂‖ / ‖euc4FstCLM z₂‖) • euc4FstCLM z₂‖ = rFn ‖euc4FstCLM z₂‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hz₂.2.le (norm_nonneg _)), div_mul_cancel₀ _ (by linarith [hz₂.1])]
    have hn_eq : ‖euc4FstCLM z₁‖ = ‖euc4FstCLM z₂‖ := by
      have hr : rFn ‖euc4FstCLM z₁‖ = rFn ‖euc4FstCLM z₂‖ := by rw [← hnorm1, ← hnorm2, h2]
      dsimp only [rFn] at hr; nlinarith only [hr, hRlt]
    rw [hn_eq] at h2
    have hfst_eq : euc4FstCLM z₁ = euc4FstCLM z₂ :=
      smul_right_injective (Euc 2) (div_ne_zero hz₂.2.ne' (by linarith [hz₂.1])) h2
    have h1 : ρ_w • rotAngle2D (αFn ‖euc4FstCLM z₁‖) (tgReflX2D b_eff (euc4SndCLM z₁)) =
        ρ_w • rotAngle2D (αFn ‖euc4FstCLM z₂‖) (tgReflX2D b_eff (euc4SndCLM z₂)) := congrArg Prod.fst hp
    rw [hn_eq] at h1
    have h1' := smul_right_injective (Euc 2) hρ0.ne' h1
    have h1'' := congrArg (rotAngle2D (-(αFn ‖euc4FstCLM z₂‖))) h1'
    rw [swP1MidJ_02D1_rot_comp, neg_add_cancel, rotAngle2D_zero, swP1MidJ_02D1_rot_comp, neg_add_cancel, rotAngle2D_zero] at h1''
    have hsnd_eq : euc4SndCLM z₁ = euc4SndCLM z₂ := by
      have := congrArg (tgReflX2D b_eff) h1''; rwa [tgReflX2D_invol, tgReflX2D_invol] at this
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    congr 1; exact Prod.ext hfst_eq hsnd_eq
  have hF_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ F z) := fun z hz => by
    have hdF := (hF_cd.contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by simp)
    have hne : euc4FstCLM z ≠ 0 := norm_ne_zero_iff.mp (by linarith [hz.1])
    have hdiff_r : HasDerivAt rFn (2 * (R_sync - R_in)) ‖euc4FstCLM z‖ := by
      have h1 : HasDerivAt (fun s : ℝ => R_in + (R_sync - R_in) * (2 * (s - 1)))
          (0 + (R_sync - R_in) * (2 * (1 - 0))) ‖euc4FstCLM z‖ :=
        (hasDerivAt_const ‖euc4FstCLM z‖ R_in).add
          ((((hasDerivAt_id ‖euc4FstCLM z‖).sub (hasDerivAt_const _ 1)).const_mul 2).const_mul (R_sync - R_in))
      convert h1 using 1; ring
    have hbij_ρ := swP1MidJ_02D1_radMap_fderiv_bij hne hz.2 hdiff_r (by linarith)
    let ι₂ : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))
    have hinj : Function.Injective (fderiv ℝ F z) := by
      rw [injective_iff_map_eq_zero]; intro v hv
      have hrad_d : DifferentiableAt ℝ (fun u : Euc 2 => (rFn ‖u‖ / ‖u‖) • u) (euc4FstCLM z) := by
        have hn_cd : ContDiffAt ℝ ∞ (fun u : Euc 2 => ‖u‖) (euc4FstCLM z) := contDiffAt_norm ℝ hne
        have hn := hn_cd.differentiableAt (by simp)
        have hq_d : DifferentiableAt ℝ (fun u : Euc 2 => rFn ‖u‖ / ‖u‖) (euc4FstCLM z) :=
          ((hdiff_r.differentiableAt.comp _ hn).mul (hn.inv (norm_ne_zero_iff.mpr hne))).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun u => by simp [div_eq_mul_inv])
        exact hq_d.smul differentiableAt_id
      have heq_f : euc4SndCLM ∘ F = (fun u : Euc 2 => (rFn ‖u‖ / ‖u‖) • u) ∘ euc4FstCLM :=
        funext fun w => swP1MidJ_02D1_snd_mk _ _
      have hu2 := (euc4SndCLM.hasFDerivAt.comp z hdF.hasFDerivAt).unique
        (by rw [heq_f]; exact hrad_d.hasFDerivAt.comp z euc4FstCLM.hasFDerivAt)
      have hf0 : euc4FstCLM v = 0 := hbij_ρ.1 (by
        have := congrArg (fun T : Euc4 →L[ℝ] Euc 2 => T v) hu2; simpa [hv] using this.symm)
      have hv_eq : v = ι₂ (euc4SndCLM v) := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod v, show euc4ToEuc2Prod v = (0, (euc4ToEuc2Prod v).2) from Prod.ext hf0 rfl]; rfl
      let L_s : Euc 2 →L[ℝ] Euc 2 :=
        LinearMap.toContinuousLinearMap
          ({ toFun := fun w => ρ_w • rotAngle2D (αFn ‖euc4FstCLM z‖) (tgReflX2D b_eff w)
             map_add' := fun a b => by rw [map_add, swP1MidJ_02D1_rot_add, smul_add]
             map_smul' := fun c a => by
               simp only [RingHom.id_apply, map_smul, swP1MidJ_02D1_rot_smul, smul_comm c ρ_w] } : Euc 2 →ₗ[ℝ] Euc 2)
      have hslice_eq : (fun w : Euc 2 => euc4FstCLM (F (euc2ProdToEuc4 (euc4FstCLM z, w)))) = L_s := funext fun w => by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hf' : euc4FstCLM (euc2ProdToEuc4 (euc4FstCLM z, w)) = euc4FstCLM z := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hs' : euc4SndCLM (euc2ProdToEuc4 (euc4FstCLM z, w)) = w := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hf', hs']; rfl
      have hin : HasFDerivAt (fun w : Euc 2 => euc2ProdToEuc4 (euc4FstCLM z, w)) ι₂ (euc4SndCLM z) :=
        euc2ProdToEuc4CLM.hasFDerivAt.comp _ ((hasFDerivAt_const (euc4FstCLM z) _).prodMk (hasFDerivAt_id _))
      have hdF' : HasFDerivAt F (fderiv ℝ F z) ((fun w : Euc 2 => euc2ProdToEuc4 (euc4FstCLM z, w)) (euc4SndCLM z)) := by
        change HasFDerivAt F (fderiv ℝ F z) (euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z))
        rw [show euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) = z from euc2ProdToEuc4_euc4ToEuc2Prod z]
        exact hdF.hasFDerivAt
      have hcomp1 : HasFDerivAt (fun w : Euc 2 => euc4FstCLM (F (euc2ProdToEuc4 (euc4FstCLM z, w))))
          (euc4FstCLM.comp ((fderiv ℝ F z).comp ι₂)) (euc4SndCLM z) := by
        have hmid := hdF'.comp (euc4SndCLM z) hin
        exact euc4FstCLM.hasFDerivAt.comp (euc4SndCLM z) hmid
      have h1 := congrArg (fun T : Euc 2 →L[ℝ] Euc 2 => T (euc4SndCLM v))
        (hcomp1.unique (by rw [hslice_eq]; exact L_s.hasFDerivAt))
      simp only [ContinuousLinearMap.comp_apply] at h1
      rw [← hv_eq, hv, map_zero] at h1
      have h0' : rotAngle2D (αFn ‖euc4FstCLM z‖) (tgReflX2D b_eff (euc4SndCLM v)) = 0 :=
        smul_right_injective (Euc 2) hρ0.ne' (by simpa [L_s] using h1.symm)
      have h0'' : tgReflX2D b_eff (euc4SndCLM v) = 0 := by
        have := congrArg (rotAngle2D (-(αFn ‖euc4FstCLM z‖))) h0'
        rw [swP1MidJ_02D1_rot_comp, neg_add_cancel, rotAngle2D_zero, swP1MidJ_02D1_rot_zero_vec] at this; exact this
      have hs0 : euc4SndCLM v = 0 := by
        have := congrArg (tgReflX2D b_eff) h0''; rwa [tgReflX2D_invol, map_zero] at this
      rw [hv_eq, hs0, map_zero]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hSubU : cdx25B_annulus ⊆ U := fun z hz => by
    have h1 : 1 ≤ ‖euc4FstCLM z‖ := hz.1
    exact ⟨by linarith, by dsimp only [rFn]; nlinarith only [h1, hRin, hRlt]⟩
  let A_vert : Cdx25B2RegularAnnulus Euc4 := {
    U := U, F := F, hU := hU_open
    hSub := hSubU
    hcd := contMDiffOn_iff_contDiffOn.mpr hF_cd
    hbij := fun z hz => by simpa [chartAt, Function.comp_def] using hF_bij z hz
    hinj := hF_inj.mono hSubU }
  refine ⟨A_vert, ?_, ?_, ?_⟩
  · intro q
    have hq1 : ‖euc4FstCLM (handleToEuc4 q.1)‖ = 1 := by
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1.1, q.1.2.1))).1‖ = 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_sphere_zero_iff_norm.mp q.2
    have hq1_e : euc4FstCLM (handleToEuc4 q.1) = q.1.1.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1.1, q.1.2.1))).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hq2_e : euc4SndCLM (handleToEuc4 q.1) = q.1.2.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1.1, q.1.2.1))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hα0 : αFn 1 = θ_tot := by
      dsimp only [αFn]; rw [Real.smoothTransition.zero_of_nonpos (by norm_num)]; ring
    have hr0' : rFn 1 = R_in := by dsimp only [rFn]; ring
    have hrot_eq : rotAngle2D θ_tot (tgReflX2D b_eff q.1.2.1) = tgReflY2D flipW (tgReflX2D b_pole q.1.2.1) := by
      cases flipW <;> cases b_pole <;> ext i <;> fin_cases i <;>
        simp [θ_tot, b_eff, rotAngle2D, tgReflX2D, tgReflY2D, Real.cos_pi, Real.sin_pi]
    change F (handleToEuc4 q.1) = _
    dsimp only [F]; rw [hq1, hq1_e, hq2_e, hα0, hr0', div_one, hrot_eq]
  · intro q
    have hq1 : ‖euc4FstCLM (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))‖ = 3 / 2 := by
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = 3 / 2
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hq1_e : euc4FstCLM (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = (3 / 2 : ℝ) • q.1.1.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hq2_e : euc4SndCLM (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = q.1.2.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hα1 : αFn (3 / 2) = 0 := by
      dsimp only [αFn]; rw [Real.smoothTransition.one_of_one_le (by norm_num)]; ring
    have hr32 : rFn (3 / 2) = R_sync := by dsimp only [rFn]; ring
    change F _ = _
    dsimp only [F]; rw [hq1, hq1_e, hq2_e, hα1, hr32, rotAngle2D_zero, smul_smul]; congr 2; field_simp
  · intro z hz
    have hz1 : 1 ≤ ‖euc4FstCLM z‖ := hz.1
    have hz2 : ‖euc4FstCLM z‖ ≤ 3 / 2 := hz.2.1
    have hz3 : ‖euc4SndCLM z‖ ≤ 1 := hz.2.2
    have hr_pos : 0 < rFn ‖euc4FstCLM z‖ := by dsimp only [rFn]; nlinarith only [hz1, hRin, hRlt]
    have hnorm2 : ‖(euc4ToEuc2Prod (F z)).2‖ = rFn ‖euc4FstCLM z‖ := by
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le (norm_nonneg _)),
        div_mul_cancel₀ _ (by linarith)]
    have hnorm1 : ‖(euc4ToEuc2Prod (F z)).1‖ ≤ ρ_w := by
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ ≤ ρ_w
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hρ0.le, norm_rotAngle2D, tgReflX2D_norm]
      nlinarith only [hz3, hρ0]
    refine ⟨by rw [hnorm2]; dsimp only [rFn]; nlinarith only [hz1, hRlt],
      by rw [hnorm2]; dsimp only [rFn]; nlinarith only [hz2, hRlt],
      fun ho => by have ho2 : ‖euc4FstCLM z‖ < 3 / 2 := ho.2.1; rw [hnorm2]; dsimp only [rFn]; nlinarith only [ho2, hRlt],
      fun hgt => by have hgt' : 1 < ‖euc4FstCLM z‖ := hgt; rw [hnorm2]; dsimp only [rFn]; nlinarith only [hgt', hRlt],
      hnorm1⟩

/-- Shared `α`-independent radial shear profile `σ(R_sync, R_mid, s) ∈ [0, 1]` used by ALL indices
on the same base `l` so two `A_shear` tubes at the same height `v` share the exact same `σ(‖v‖)`. -/
def swP1MidJ_02D1_shearBump (R_sync R_mid s : ℝ) : ℝ :=
  let R_0 := R_sync + (R_mid - R_sync) / 4
  let R_1 := R_sync + 3 * (R_mid - R_sync) / 4
  Real.smoothTransition ((s ^ 2 - R_0 ^ 2) / (R_1 ^ 2 - R_0 ^ 2))

lemma swP1MidJ_02D1_shearBump_mem_Icc (R_sync R_mid s : ℝ) :
    swP1MidJ_02D1_shearBump R_sync R_mid s ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- **Shared-Profile Shear Transition `A_shear` (`R_sync → R_mid`) & Already-Sheared Climb `A_climb`
(`R_mid → R_col`) (`swP1MidJ_02D1_shared_shear_and_climb_annuli`)**. -/
theorem swP1MidJ_02D1_shared_shear_and_climb_annuli
    {φ : Euc 2 → Euc 2} (hφ_cd : ContDiff ℝ ∞ φ)
    (S_u : SmoothEucDiffeo 4)
    (hSu_inv : ∀ z : Euc4, S_u.toEquiv.symm z =
      euc2ProdToEuc4 (euc4FstCLM z + φ (euc4SndCLM z), euc4SndCLM z))
    {R_sync R_mid R_col ρ_w : ℝ}
    (hRsync : 0 < R_sync) (hRsm : R_sync < R_mid) (hRmc : R_mid < R_col) (hρ0 : 0 < ρ_w)
    (b_eff : Bool) :
    ∃ (A_shear A_climb : Cdx25B2RegularAnnulus Euc4),
      (∀ q : attachingRegion,
        A_shear.F (handleToEuc4 q.1) =
          euc2ProdToEuc4 (ρ_w • tgReflX2D b_eff q.1.2.1, R_sync • q.1.1.1)) ∧
      (∀ q : attachingRegion,
        A_shear.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          S_u.toEquiv.symm (euc2ProdToEuc4 (ρ_w • tgReflX2D b_eff q.1.2.1, R_mid • q.1.1.1))) ∧
      (∀ z ∈ cdx25B_annulus,
        R_sync ≤ ‖(euc4ToEuc2Prod (A_shear.F z)).2‖ ∧ ‖(euc4ToEuc2Prod (A_shear.F z)).2‖ ≤ R_mid ∧
        (z ∈ cdx25B_openAnnulus → ‖(euc4ToEuc2Prod (A_shear.F z)).2‖ < R_mid) ∧
        (1 < ‖(euc4ToEuc2Prod z).1‖ → R_sync < ‖(euc4ToEuc2Prod (A_shear.F z)).2‖) ∧
        ‖(euc4ToEuc2Prod (A_shear.F z)).1 -
          swP1MidJ_02D1_shearBump R_sync R_mid ‖(euc4ToEuc2Prod (A_shear.F z)).2‖ •
            φ (euc4SndCLM (A_shear.F z))‖ ≤ ρ_w) ∧
      (∀ q : attachingRegion,
        A_climb.F (handleToEuc4 q.1) =
          S_u.toEquiv.symm (euc2ProdToEuc4 (ρ_w • tgReflX2D b_eff q.1.2.1, R_mid • q.1.1.1))) ∧
      (∀ q : attachingRegion,
        A_climb.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          S_u.toEquiv.symm (euc2ProdToEuc4 (ρ_w • tgReflX2D b_eff q.1.2.1, R_col • q.1.1.1))) ∧
      (∀ z ∈ cdx25B_annulus,
        R_mid ≤ ‖(euc4ToEuc2Prod (A_climb.F z)).2‖ ∧ ‖(euc4ToEuc2Prod (A_climb.F z)).2‖ ≤ R_col ∧
        (z ∈ cdx25B_openAnnulus → ‖(euc4ToEuc2Prod (A_climb.F z)).2‖ < R_col) ∧
        (1 < ‖(euc4ToEuc2Prod z).1‖ → R_mid < ‖(euc4ToEuc2Prod (A_climb.F z)).2‖) ∧
        ‖(euc4ToEuc2Prod (S_u.toEquiv (A_climb.F z))).1‖ ≤ ρ_w) := by
  -- 1. Build `A_shear` by postcomposing linear meridian annulus with global shear `(u, v) ↦ (u + σ(‖v‖) φ v, v)`:
  let R_0 := R_sync + (R_mid - R_sync) / 4
  let R_1 := R_sync + 3 * (R_mid - R_sync) / 4
  have hR01 : R_0 ^ 2 < R_1 ^ 2 := by dsimp only [R_0, R_1]; nlinarith only [hRsync, hRsm]
  let σ_v : Euc 2 → ℝ := fun v => swP1MidJ_02D1_shearBump R_sync R_mid ‖v‖
  have hσ_cd : ContDiff ℝ ∞ σ_v := by
    have hnsq : ContDiff ℝ ∞ (fun v : Euc 2 => ‖v‖ ^ 2) := by
      have heq : (fun v : Euc 2 => ‖v‖ ^ 2) = fun v => (v 0) ^ 2 + (v 1) ^ 2 := funext fun v => by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
      rw [heq]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2))
    exact Real.smoothTransition.contDiff.comp ((hnsq.sub contDiff_const).div_const _)
  have hσ_0 : ∀ v : Euc 2, ‖v‖ ≤ R_0 → σ_v v = 0 := fun v hv => by
    dsimp only [σ_v, swP1MidJ_02D1_shearBump]
    refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ ?_)
    · have hR0p : 0 < R_0 := by dsimp only [R_0]; linarith
      have : ‖v‖ ^ 2 ≤ R_0 ^ 2 := by nlinarith only [hv, norm_nonneg v, hR0p]
      dsimp only [R_0] at this; linarith
    · dsimp only [R_0, R_1] at hR01; linarith
  have hσ_1 : ∀ v : Euc 2, R_1 ≤ ‖v‖ → σ_v v = 1 := fun v hv => by
    dsimp only [σ_v, swP1MidJ_02D1_shearBump]
    refine Real.smoothTransition.one_of_one_le ((one_le_div ?_).mpr ?_)
    · dsimp only [R_0, R_1] at hR01; linarith
    · have hR1p : 0 < R_1 := by dsimp only [R_1]; linarith
      have : R_1 ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith only [hv, norm_nonneg v, hR1p]
      dsimp only [R_1] at this; linarith
  let ψ_sh : Euc 2 → Euc 2 := fun v => σ_v v • φ v
  have hψ_sh_cd : ContDiff ℝ ∞ ψ_sh := hσ_cd.smul hφ_cd
  let Sh : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4FstCLM z + ψ_sh (euc4SndCLM z), euc4SndCLM z)
  let Sh_inv : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4FstCLM z - ψ_sh (euc4SndCLM z), euc4SndCLM z)
  have hSh_cd : ContDiff ℝ ∞ Sh :=
    euc2ProdToEuc4CLM.contDiff.comp ((euc4FstCLM.contDiff.add (hψ_sh_cd.comp euc4SndCLM.contDiff)).prodMk euc4SndCLM.contDiff)
  have hSh_inv_cd : ContDiff ℝ ∞ Sh_inv :=
    euc2ProdToEuc4CLM.contDiff.comp ((euc4FstCLM.contDiff.sub (hψ_sh_cd.comp euc4SndCLM.contDiff)).prodMk euc4SndCLM.contDiff)
  have hSh_left : ∀ z, Sh_inv (Sh z) = z := fun z => by
    dsimp only [Sh, Sh_inv]
    have hf : euc4FstCLM (euc2ProdToEuc4 (euc4FstCLM z + ψ_sh (euc4SndCLM z), euc4SndCLM z)) = euc4FstCLM z + ψ_sh (euc4SndCLM z) := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hs : euc4SndCLM (euc2ProdToEuc4 (euc4FstCLM z + ψ_sh (euc4SndCLM z), euc4SndCLM z)) = euc4SndCLM z := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hf, hs, add_sub_cancel_right]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hSh_right : ∀ z, Sh (Sh_inv z) = z := fun z => by
    dsimp only [Sh, Sh_inv]
    have hf : euc4FstCLM (euc2ProdToEuc4 (euc4FstCLM z - ψ_sh (euc4SndCLM z), euc4SndCLM z)) = euc4FstCLM z - ψ_sh (euc4SndCLM z) := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hs : euc4SndCLM (euc2ProdToEuc4 (euc4FstCLM z - ψ_sh (euc4SndCLM z), euc4SndCLM z)) = euc4SndCLM z := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hf, hs, sub_add_cancel]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hSh_bij : ∀ z, Function.Bijective (fderiv ℝ Sh z) := fun z => by
    have hd1 := hSh_cd.differentiable (by simp) z
    have hd2 := hSh_inv_cd.differentiable (by simp) (Sh z)
    have hcomp := (hd2.hasFDerivAt.comp z hd1.hasFDerivAt).unique
      (by have : Sh_inv ∘ Sh = id := funext hSh_left; rw [this]; exact hasFDerivAt_id z)
    have hinj : Function.Injective (fderiv ℝ Sh z) := fun a b hab => by
      have := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T (a - b)) hcomp
      simp [hab] at this; exact sub_eq_zero.mp this.symm
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  obtain ⟨A_lin1, hL1_in, hL1_out, hL1_bd⟩ :=
    swP1MidJ_02D1_vert_rot_annulus hRsync hRsm hρ0 true b_eff
  have htr_eq : ∀ b : Bool, (true == b) = b := fun b => by cases b <;> rfl
  have hRy_true : ∀ x : Euc 2, tgReflY2D true x = x := fun x => by ext i; fin_cases i <;> simp [tgReflY2D]
  let A_shear : Cdx25B2RegularAnnulus Euc4 :=
    cdx25B2_postcomp_regular A_lin1 isOpen_univ hSh_cd.contMDiff.contMDiffOn
      (fun z _ => by simpa [chartAt, Function.comp_def] using hSh_bij z)
      (Function.LeftInverse.injective hSh_left).injOn (subset_univ _)
  -- 2. Build `A_climb` by postcomposing linear meridian annulus (`R_mid → R_col`) with `S_u.symm`:
  have hSu_inv_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ S_u.toEquiv.symm z) := fun z => by
    have hd1 := S_u.contDiff_invFun.differentiable (by simp) z
    have hd2 := S_u.contDiff_toFun.differentiable (by simp) (S_u.toEquiv.symm z)
    have hcomp := (hd2.hasFDerivAt.comp z hd1.hasFDerivAt).unique
      (by have : (S_u.toEquiv : Euc4 → Euc4) ∘ S_u.toEquiv.symm = id := funext S_u.toEquiv.apply_symm_apply
          rw [this]; exact hasFDerivAt_id z)
    have hinj : Function.Injective (fderiv ℝ S_u.toEquiv.symm z) := fun a b hab => by
      have := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T (a - b)) hcomp
      simp [hab] at this; exact sub_eq_zero.mp this.symm
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  obtain ⟨A_lin2, hL2_in, hL2_out, hL2_bd⟩ :=
    swP1MidJ_02D1_vert_rot_annulus (hRsync.trans hRsm) hRmc hρ0 true b_eff
  let A_climb : Cdx25B2RegularAnnulus Euc4 :=
    cdx25B2_postcomp_regular A_lin2 isOpen_univ S_u.contDiff_invFun.contMDiff.contMDiffOn
      (fun z _ => by simpa [chartAt, Function.comp_def] using hSu_inv_bij z)
      S_u.toEquiv.symm.injective.injOn (subset_univ _)
  refine ⟨A_shear, A_climb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    change Sh (A_lin1.F (handleToEuc4 q.1)) = _
    rw [hL1_in q, hRy_true]
    have hnorm : ‖R_sync • q.1.1.1‖ = R_sync := by
      rw [norm_smul, Real.norm_of_nonneg hRsync.le, mem_sphere_zero_iff_norm.mp q.2, mul_one]
    dsimp only [Sh, ψ_sh]
    rw [swP1MidJ_02D1_fst_mk, swP1MidJ_02D1_snd_mk, hσ_0 _ (by rw [hnorm]; dsimp only [R_0]; linarith),
      zero_smul, add_zero]
  · intro q
    change Sh (A_lin1.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) = _
    rw [hL1_out q, htr_eq, hSu_inv]
    have hnorm : ‖R_mid • q.1.1.1‖ = R_mid := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    dsimp only [Sh, ψ_sh]
    rw [swP1MidJ_02D1_fst_mk, swP1MidJ_02D1_snd_mk, hσ_1 _ (by rw [hnorm]; dsimp only [R_1]; linarith), one_smul]
  · intro z hz
    obtain ⟨h1, h2, ho, hgt, h3⟩ := hL1_bd z hz
    have hsnd : (euc4ToEuc2Prod (A_shear.F z)).2 = (euc4ToEuc2Prod (A_lin1.F z)).2 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
    have hfst : (euc4ToEuc2Prod (A_shear.F z)).1 -
        swP1MidJ_02D1_shearBump R_sync R_mid ‖(euc4ToEuc2Prod (A_shear.F z)).2‖ • φ (euc4SndCLM (A_shear.F z)) =
        (euc4ToEuc2Prod (A_lin1.F z)).1 := by
      rw [hsnd]
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (euc4FstCLM (A_lin1.F z) + σ_v (euc4SndCLM (A_lin1.F z)) • φ (euc4SndCLM (A_lin1.F z)), _))).1 -
        σ_v (euc4SndCLM (A_lin1.F z)) • φ (euc4SndCLM (A_lin1.F z)) = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_right]; rfl
    rw [hfst, hsnd]; exact ⟨h1, h2, ho, hgt, h3⟩
  · intro q; change S_u.toEquiv.symm (A_lin2.F (handleToEuc4 q.1)) = _; rw [hL2_in q, hRy_true]
  · intro q; change S_u.toEquiv.symm (A_lin2.F _) = _; rw [hL2_out q, htr_eq]
  · intro z hz
    obtain ⟨h1, h2, ho, hgt, h3⟩ := hL2_bd z hz
    have hsnd : (euc4ToEuc2Prod (A_climb.F z)).2 = (euc4ToEuc2Prod (A_lin2.F z)).2 := by
      change (euc4ToEuc2Prod (S_u.toEquiv.symm (A_lin2.F z))).2 = _
      rw [hSu_inv, euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
    have hfst : (euc4ToEuc2Prod (S_u.toEquiv (A_climb.F z))).1 = (euc4ToEuc2Prod (A_lin2.F z)).1 := by
      change (euc4ToEuc2Prod (S_u.toEquiv (S_u.toEquiv.symm (A_lin2.F z)))).1 = _
      rw [S_u.toEquiv.apply_symm_apply]
    rw [hsnd, hfst]; exact ⟨h1, h2, ho, hgt, h3⟩

end SwP1MidJ02D1Helpers

#print axioms swP1MidJ_02D1_param_idA_collar_euc
#print axioms swP1MidJ_02D1_donor_width_and_expand_annulus
#print axioms swP1MidJ_02D1_vert_rot_annulus
#print axioms swP1MidJ_02D1_shared_shear_and_climb_annuli

end Poincare4DModern.Core
