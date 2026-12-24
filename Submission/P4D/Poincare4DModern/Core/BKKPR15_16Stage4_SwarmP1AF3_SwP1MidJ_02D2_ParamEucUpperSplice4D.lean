/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_02D1_ParamIdCollarAndDonorExpand4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwPosGenus_04A1_PureShearAndIdCollar4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Path Alpha — Module `SwP1MidJ_02D2`: Parametric Zero-`exp(-M)` Full Euclidean Pole-to-Unellipse Splice
(`BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_02D2_ParamEucUpperSplice4D`)

Compact pure-Euclidean engine assembling compiled `SwP1MidJ_02D1` + `SwP1MidJ_02B` + `SwPosGenus_04A1`:
1. **`swP1MidJ_02D2_shear_lip_and_alpha_lip`**:
   Extracts uniform Lipschitz constants `L_φ, L_αv > 0` for any jointly `C^∞` shear family `φ(α, v)`
   with `φ(α, 0) = 0`: `‖φ α v‖ ≤ L_φ * ‖v‖` and `‖φ α₁ v - φ α₂ v‖ ≤ L_αv * |α₁ - α₂| * ‖v‖`.
2. **`swP1MidJ_02D2_param_full_euc_poleToUnell`**:
   Given any jointly `C^∞` 1-parameter local diffeomorphism `H_loc : ℝ → Euc4 → Euc4` near `(0, 0)`
   with `H_loc α 0 = 0`, `Bijective (fderiv (H_loc 0) 0)`, and transverse `A = euc4SndCLM ∘ dH_0 ∘ ι₁`,
   outputs **α-uniform** `(α_cut, r_pole, R_col, r_unell, r_inj, L_φ, L_αv, b_q, b_w_base, φ_cut, S_u)`
   with `R_col = (59/64) * r_pole` (**ZERO `exp(-M)` shrinkage!**) and `r_unell < min (r_inj / 2) (1 / 8)`,
   such that for EVERY `α ∈ ball 0 α_cut`, EVERY `flipW b_pole : Bool`, EVERY `0 < R_in < R_sync < R_mid < R_col`,
   and EVERY thinness cap `0 < d_ref`, builds ONE pre-spliced 5-segment Euclidean annulus
   `A_euc : Cdx25B2RegularAnnulus Euc4` (`A_vert → A_shear → A_climb → A_col → A_unell_scaled`)
   connecting `(ρ_w • tgReflY2D flipW (tgReflX2D b_pole ξ), R_in • θ)` (`s = 1`) directly onto
   `H_loc α (r_unell • tgReflX2D b_q θ, ρ_w • tgReflX2D (b_w_base == (flipW == b_pole)) ξ)` (`s = 3/2`)
   with clean two-zone decomposition (`W_low` with shared `swP1MidJ_02D1_shearBump R_sync R_mid ‖v‖`
   vs `U_inner = H_loc α '' {‖q‖ < r_unell, ‖w‖ < d_ref}` with `R_mid ≤ ‖v‖`) and `R_in ≤ ‖v‖` everywhere!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

section SwP1MidJ02D2

private lemma swP1MidJ_02D2_fst_mk (u v : Euc 2) : euc4FstCLM (euc2ProdToEuc4 (u, v)) = u := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).1 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma swP1MidJ_02D2_snd_mk (u v : Euc 2) : euc4SndCLM (euc2ProdToEuc4 (u, v)) = v := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).2 = v; rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma swP1MidJ_02D2_norm_split (x : Euc4) :
    ‖euc4FstCLM x‖ ≤ ‖x‖ ∧ ‖euc4SndCLM x‖ ≤ ‖x‖ := by
  have hsq : ‖x‖ ^ 2 = ‖euc4FstCLM x‖ ^ 2 + ‖euc4SndCLM x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
  exact ⟨by nlinarith only [hsq, norm_nonneg x, norm_nonneg (euc4FstCLM x), sq_nonneg ‖euc4SndCLM x‖],
    by nlinarith only [hsq, norm_nonneg x, norm_nonneg (euc4SndCLM x), sq_nonneg ‖euc4FstCLM x‖]⟩

private lemma swP1MidJ_02D2_norm_prod (u v : Euc 2) :
    ‖euc2ProdToEuc4 (u, v)‖ ≤ ‖u‖ + ‖v‖ := by
  have hsq : ‖euc2ProdToEuc4 (u, v)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
  nlinarith only [hsq, norm_nonneg u, norm_nonneg v, norm_nonneg (euc2ProdToEuc4 (u, v))]

private lemma swP1MidJ_02D2_ball_prod_mem_nhds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

private lemma swP1MidJ_02D2_ball_univ_mem_nhds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} {z : E} {ra : ℝ} (h1 : a ∈ Metric.ball (0 : ℝ) ra) :
    Metric.ball (0 : ℝ) ra ×ˢ (univ : Set E) ∈ 𝓝 (a, z) := by
  have hδ : 0 < ra - dist a 0 := sub_pos.mpr (mem_ball.mp h1)
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (a, z) hδ) fun q hq => ⟨?_, trivial⟩
  exact mem_ball.mpr ((dist_triangle q.1 a 0).trans_lt (by linarith [(le_max_left _ _).trans_lt (mem_ball.mp hq)]))

/-- Uniform `v`-Lipschitz (`L_φ`) and mixed `(α, v)`-Lipschitz (`L_αv`) bounds for a smooth
1-parameter shear family `φ(α, v)` vanishing at `v = 0`. -/
theorem swP1MidJ_02D2_shear_lip_and_alpha_lip
    {φ : ℝ → Euc 2 → Euc 2} {α_1 : ℝ} (hα1 : 0 < α_1)
    (hφ_cd : ContDiffOn ℝ ∞ (fun p : ℝ × Euc 2 => φ p.1 p.2) (Metric.ball (0 : ℝ) α_1 ×ˢ univ))
    (hφ0 : ∀ α ∈ Metric.ball (0 : ℝ) α_1, φ α 0 = 0) :
    ∃ (L_φ L_αv : ℝ), 0 < L_φ ∧ 0 < L_αv ∧
      (∀ α ∈ Metric.closedBall (0 : ℝ) (α_1 / 2), ∀ v ∈ Metric.closedBall (0 : Euc 2) 1,
        ‖φ α v‖ ≤ L_φ * ‖v‖) ∧
      (∀ α₁ ∈ Metric.closedBall (0 : ℝ) (α_1 / 2), ∀ α₂ ∈ Metric.closedBall (0 : ℝ) (α_1 / 2),
        ∀ v ∈ Metric.closedBall (0 : Euc 2) 1,
        ‖φ α₁ v - φ α₂ v‖ ≤ L_αv * |α₁ - α₂| * ‖v‖) := by
  let U : Set (ℝ × Euc 2) := Metric.ball (0 : ℝ) α_1 ×ˢ univ
  have hU_open : IsOpen U := isOpen_iff_mem_nhds.mpr fun p hp => swP1MidJ_02D2_ball_univ_mem_nhds hp.1
  let K : Set (ℝ × Euc 2) := Metric.closedBall (0 : ℝ) (α_1 / 2) ×ˢ Metric.closedBall (0 : Euc 2) 1
  have hK_cpt : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hK_sub : K ⊆ U := fun p hp => ⟨Metric.closedBall_subset_ball (half_lt_self hα1) hp.1, trivial⟩
  let inl2 : ℝ →L[ℝ] ℝ × Euc 2 := ContinuousLinearMap.inl ℝ ℝ (Euc 2)
  let inr2 : Euc 2 →L[ℝ] ℝ × Euc 2 := ContinuousLinearMap.inr ℝ ℝ (Euc 2)
  let D_v : ℝ × Euc 2 → (Euc 2 →L[ℝ] Euc 2) := fun p => (fderiv ℝ (fun q : ℝ × Euc 2 => φ q.1 q.2) p).comp inr2
  let D_α : ℝ × Euc 2 → Euc 2 := fun p => (fderiv ℝ (fun q : ℝ × Euc 2 => φ q.1 q.2) p) (inl2 1)
  have hDv_cd : ContDiffOn ℝ ∞ D_v U := (hφ_cd.fderiv_of_isOpen hU_open (by simp)).clm_comp contDiffOn_const
  have hDα_cd : ContDiffOn ℝ ∞ D_α U :=
    (ContinuousLinearMap.apply ℝ (Euc 2) (inl2 1)).contDiff.comp_contDiffOn (hφ_cd.fderiv_of_isOpen hU_open (by simp))
  let D_αv : ℝ × Euc 2 → (Euc 2 →L[ℝ] Euc 2) := fun p => (fderiv ℝ D_α p).comp inr2
  have hDαv_cont : ContinuousOn D_αv U := (hDα_cd.continuousOn_fderiv_of_isOpen hU_open (by simp)).clm_comp continuousOn_const
  obtain ⟨B1, hB1⟩ := hK_cpt.exists_bound_of_continuousOn (hDv_cd.continuousOn.mono hK_sub)
  obtain ⟨B2, hB2⟩ := hK_cpt.exists_bound_of_continuousOn (hDαv_cont.mono hK_sub)
  let L_φ : ℝ := max 1 B1
  let L_αv : ℝ := max 1 B2
  have hLφ0 : 0 < L_φ := zero_lt_one.trans_le (le_max_left _ _)
  have hLαv0 : 0 < L_αv := zero_lt_one.trans_le (le_max_left _ _)
  have hDv_eq : ∀ α ∈ Metric.ball (0 : ℝ) α_1, ∀ v : Euc 2, fderiv ℝ (φ α) v = D_v (α, v) := fun α hα v => by
    have hd := (hφ_cd.contDiffAt (swP1MidJ_02D2_ball_univ_mem_nhds (z := v) hα)).differentiableAt (by simp)
    exact (hd.hasFDerivAt.comp v ((hasFDerivAt_const α v).prodMk (hasFDerivAt_id v))).fderiv
  have hDα_eq : ∀ α ∈ Metric.ball (0 : ℝ) α_1, ∀ v : Euc 2, deriv (fun t => φ t v) α = D_α (α, v) := fun α hα v => by
    have hd := (hφ_cd.contDiffAt (swP1MidJ_02D2_ball_univ_mem_nhds (z := v) hα)).differentiableAt (by simp)
    have hpair : HasFDerivAt (fun t : ℝ => (t, v)) inl2 α :=
      (hasFDerivAt_id (𝕜 := ℝ) α).prodMk (hasFDerivAt_const v α)
    have hfd := HasFDerivAt.comp α (g := fun q : ℝ × Euc 2 => φ q.1 q.2) hd.hasFDerivAt hpair
    have h1 : HasDerivAt (fun t : ℝ => φ t v) (D_α (α, v)) α := by
      simpa [D_α, inl2, Function.comp_def] using hfd.hasDerivAt
    exact h1.deriv
  have hDα_zero : ∀ α ∈ Metric.ball (0 : ℝ) α_1, D_α (α, 0) = 0 := fun α hα => by
    rw [← hDα_eq α hα 0]
    have hev : (fun t => φ t 0) =ᶠ[𝓝 α] fun _ => (0 : Euc 2) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hα) fun t ht => hφ0 t ht
    rw [hev.deriv_eq]; exact deriv_const α (0 : Euc 2)
  have hDαv_eq : ∀ α ∈ Metric.ball (0 : ℝ) α_1, ∀ v : Euc 2, fderiv ℝ (fun w => D_α (α, w)) v = D_αv (α, v) := fun α hα v => by
    have hd := (hDα_cd.contDiffAt (swP1MidJ_02D2_ball_univ_mem_nhds (z := v) hα)).differentiableAt (by simp)
    exact (hd.hasFDerivAt.comp v ((hasFDerivAt_const α v).prodMk (hasFDerivAt_id v))).fderiv
  refine ⟨L_φ, L_αv, hLφ0, hLαv0, ?_, ?_⟩
  · intro α hα v hv
    have hα_b : α ∈ Metric.ball (0 : ℝ) α_1 := Metric.closedBall_subset_ball (half_lt_self hα1) hα
    have hmv := (convex_closedBall (0 : Euc 2) 1).norm_image_sub_le_of_norm_fderiv_le (f := φ α) (C := L_φ)
      (fun w _ => ((hφ_cd.contDiffAt (swP1MidJ_02D2_ball_univ_mem_nhds (z := w) hα_b)).comp w
        ((contDiffAt_const (c := α)).prodMk contDiffAt_id)).differentiableAt (by simp))
      (fun w hw => by rw [hDv_eq α hα_b w]; exact (hB1 (α, w) ⟨hα, hw⟩).trans (le_max_right _ _))
      (mem_closedBall_self zero_le_one) hv
    simpa [hφ0 α hα_b] using hmv
  · intro α₁ hα₁ α₂ hα₂ v hv
    have hDα_bd : ∀ α ∈ Metric.closedBall (0 : ℝ) (α_1 / 2), ‖D_α (α, v)‖ ≤ L_αv * ‖v‖ := fun α hα => by
      have hα_b : α ∈ Metric.ball (0 : ℝ) α_1 := Metric.closedBall_subset_ball (half_lt_self hα1) hα
      have hmv := (convex_closedBall (0 : Euc 2) 1).norm_image_sub_le_of_norm_fderiv_le
        (f := fun w => D_α (α, w)) (C := L_αv)
        (fun w _ => ((hDα_cd.contDiffAt (swP1MidJ_02D2_ball_univ_mem_nhds (z := w) hα_b)).comp w
          ((contDiffAt_const (c := α)).prodMk contDiffAt_id)).differentiableAt (by simp))
        (fun w hw => by rw [hDαv_eq α hα_b w]; exact (hB2 (α, w) ⟨hα, hw⟩).trans (le_max_right _ _))
        (mem_closedBall_self zero_le_one) hv
      simpa [hDα_zero α hα_b] using hmv
    have hmv2 := (convex_closedBall (0 : ℝ) (α_1 / 2)).norm_image_sub_le_of_norm_deriv_le
      (f := fun t => φ t v) (C := L_αv * ‖v‖)
      (fun t ht => by
        have ht_b : t ∈ Metric.ball (0 : ℝ) α_1 := Metric.closedBall_subset_ball (half_lt_self hα1) ht
        have hd : DifferentiableAt ℝ (fun s => φ s v) t :=
          ((hφ_cd.contDiffAt (swP1MidJ_02D2_ball_univ_mem_nhds (z := v) ht_b)).comp t
            (contDiffAt_id.prodMk (contDiffAt_const (c := v)))).differentiableAt (by simp)
        exact hd)
      (fun t ht => by
        rw [hDα_eq t (Metric.closedBall_subset_ball (half_lt_self hα1) ht) v]; exact hDα_bd t ht)
      hα₂ hα₁
    simpa [Real.norm_eq_abs, mul_assoc, mul_left_comm, mul_comm] using hmv2

private lemma swP1MidJ_02D2_isOpen_image_euc4 {f : Euc4 → Euc4} {V O : Set Euc4}
    (hV : IsOpen V) (hO : IsOpen O) (hOV : O ⊆ V)
    (hcd : ContDiffOn ℝ ∞ f V) (hbij : ∀ x ∈ V, Function.Bijective (fderiv ℝ f x)) :
    IsOpen (f '' O) := by
  rw [isOpen_iff_mem_nhds]; rintro _ ⟨x, hxO, rfl⟩
  have hbx := hbij x (hOV hxO)
  let eL : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ f x)
    (LinearMap.ker_eq_bot.mpr hbx.1) (LinearMap.range_eq_top.mpr hbx.2)
  have hsf : HasStrictFDerivAt f (eL : Euc4 →L[ℝ] Euc4) x :=
    (hcd.contDiffAt (hV.mem_nhds (hOV hxO))).hasStrictFDerivAt_fderiv (by simp)
  let loc := hsf.toOpenPartialHomeomorph f
  have hN_open : IsOpen (loc.target ∩ loc.symm ⁻¹' O) :=
    loc.continuousOn_symm.isOpen_inter_preimage loc.open_target hO
  have hfx : f x ∈ loc.target ∩ loc.symm ⁻¹' O := by
    refine ⟨loc.map_source hsf.mem_toOpenPartialHomeomorph_source, ?_⟩
    change loc.symm (loc x) ∈ O
    rw [loc.left_inv hsf.mem_toOpenPartialHomeomorph_source]; exact hxO
  refine Filter.mem_of_superset (hN_open.mem_nhds hfx) fun y hy =>
    ⟨loc.symm y, hy.2, loc.right_inv hy.1⟩

private lemma swP1MidJ_02D2_exists_refl_det2D_pos {T : Euc 2 →L[ℝ] Euc 2} (hbij : Function.Bijective T) :
    ∃ b : Bool, 0 < det2D (T.comp (tgReflX2D b)) := by
  have hne := det2D_ne_zero_of_bijective hbij
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine ⟨false, ?_⟩
    have hdet : det2D (T.comp (tgReflX2D false)) = -det2D T := by
      have he0 : tgReflX2D false euc2E0 = -euc2E0 := by ext i; fin_cases i <;> simp [tgReflX2D, euc2E0]
      have he1 : tgReflX2D false euc2E1 = euc2E1 := by ext i; fin_cases i <;> simp [tgReflX2D, euc2E1]
      unfold det2D; simp only [ContinuousLinearMap.comp_apply, he0, he1, map_neg, PiLp.neg_apply]; ring
    linarith
  · refine ⟨true, ?_⟩
    have hdet : det2D (T.comp (tgReflX2D true)) = det2D T := by
      have he0 : tgReflX2D true euc2E0 = euc2E0 := by ext i; fin_cases i <;> simp [tgReflX2D, euc2E0]
      have he1 : tgReflX2D true euc2E1 = euc2E1 := by ext i; fin_cases i <;> simp [tgReflX2D, euc2E1]
      unfold det2D; simp only [ContinuousLinearMap.comp_apply, he0, he1]
    linarith

private lemma swP1MidJ_02D2_refl_comp_eq (b₁ b₂ : Bool) (x : Euc 2) :
    tgReflX2D b₁ (tgReflX2D b₂ x) = tgReflX2D (b₁ == b₂) x := by
  cases b₁ <;> cases b₂ <;> ext i <;> fin_cases i <;> simp [tgReflX2D]

private lemma swP1MidJ_02D2_precomp_reflW (A : Cdx25B2RegularAnnulus Euc4) (b : Bool) :
    ∃ A' : Cdx25B2RegularAnnulus Euc4,
      (∀ z : Euc4, A'.F z = A.F (euc2ProdToEuc4 (euc4FstCLM z, tgReflX2D b (euc4SndCLM z)))) ∧
      A'.F '' cdx25B_annulus = A.F '' cdx25B_annulus ∧
      A'.F '' cdx25B_openAnnulus = A.F '' cdx25B_openAnnulus := by
  let R : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (euc4FstCLM.prod ((tgReflX2D b).comp euc4SndCLM))
  have hR_apply : ∀ z : Euc4, R z = euc2ProdToEuc4 (euc4FstCLM z, tgReflX2D b (euc4SndCLM z)) := fun _ => rfl
  have hR_inv : ∀ z : Euc4, R (R z) = z := fun z => by
    rw [hR_apply, hR_apply, swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk, tgReflX2D_invol]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hR_bij : Function.Bijective R :=
    ⟨Function.LeftInverse.injective hR_inv, Function.RightInverse.surjective hR_inv⟩
  have hR_ann : ∀ z : Euc4, R z ∈ cdx25B_annulus ↔ z ∈ cdx25B_annulus := fun z => by
    simp only [cdx25B_annulus, Set.mem_ofPred_eq, hR_apply, euc4ToEuc2Prod_euc2ProdToEuc4, tgReflX2D_norm]; rfl
  have hR_open : ∀ z : Euc4, R z ∈ cdx25B_openAnnulus ↔ z ∈ cdx25B_openAnnulus := fun z => by
    simp only [cdx25B_openAnnulus, Set.mem_ofPred_eq, hR_apply, euc4ToEuc2Prod_euc2ProdToEuc4, tgReflX2D_norm]; rfl
  let A' : Cdx25B2RegularAnnulus Euc4 := {
    U := R ⁻¹' A.U
    F := A.F ∘ R
    hU := A.hU.preimage R.continuous
    hSub := fun z hz => A.hSub ((hR_ann z).mpr hz)
    hcd := A.hcd.comp R.contDiff.contMDiff.contMDiffOn (fun _ hz => hz)
    hbij := fun z hz => by
      have hd1 : DifferentiableAt ℝ A.F (R z) :=
        ((contMDiffOn_iff_contDiffOn.mp A.hcd).contDiffAt (A.hU.mem_nhds hz)).differentiableAt (by simp)
      have hb1 : Function.Bijective (fderiv ℝ A.F (R z)) := by simpa [chartAt, Function.comp_def] using A.hbij (R z) hz
      change Function.Bijective (fderiv ℝ (chartAt Euc4 (A.F (R z)) ∘ (A.F ∘ R)) z)
      have hchart : chartAt Euc4 (A.F (R z)) ∘ (A.F ∘ R) = A.F ∘ R := rfl
      rw [hchart, fderiv_comp z hd1 R.differentiableAt, R.fderiv]
      exact hb1.comp hR_bij
    hinj := fun z₁ hz₁ z₂ hz₂ hEq =>
      hR_bij.1 (A.hinj ((hR_ann z₁).mpr hz₁) ((hR_ann z₂).mpr hz₂) hEq) }
  refine ⟨A', fun _ => rfl, ?_, ?_⟩
  · ext y; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨R z, (hR_ann z).mpr hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨R z, (hR_ann z).mpr hz, by change A.F (R (R z)) = A.F z; rw [hR_inv]⟩
  · ext y; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨R z, (hR_open z).mpr hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨R z, (hR_open z).mpr hz, by change A.F (R (R z)) = A.F z; rw [hR_inv]⟩

private def swP1MidJ_02D2_mkUShear (g : Euc 2 → Euc 2) (hg : ContDiff ℝ ∞ g) : SmoothEucDiffeo 4 where
  toEquiv := {
    toFun := fun z => euc2ProdToEuc4 (euc4FstCLM z - g (euc4SndCLM z), euc4SndCLM z)
    invFun := fun z => euc2ProdToEuc4 (euc4FstCLM z + g (euc4SndCLM z), euc4SndCLM z)
    left_inv := fun z => by
      dsimp only; rw [swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk, sub_add_cancel]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
    right_inv := fun z => by
      dsimp only; rw [swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk, add_sub_cancel_right]; exact euc2ProdToEuc4_euc4ToEuc2Prod z }
  contDiff_toFun := euc2ProdToEuc4CLM.contDiff.comp
    ((euc4FstCLM.contDiff.sub (hg.comp euc4SndCLM.contDiff)).prodMk euc4SndCLM.contDiff)
  contDiff_invFun := euc2ProdToEuc4CLM.contDiff.comp
    ((euc4FstCLM.contDiff.add (hg.comp euc4SndCLM.contDiff)).prodMk euc4SndCLM.contDiff)

/-- **Parametric Zero-`exp(-M)` Full 5-Segment Euclidean Pole-to-Unellipse Splice
(`swP1MidJ_02D2_param_full_euc_poleToUnell`)**. -/
theorem swP1MidJ_02D2_param_full_euc_poleToUnell
    {H_loc : ℝ → Euc4 → Euc4} {α_H r_H : ℝ} (hαH : 0 < α_H) (hrH : 0 < r_H)
    (hH_cd : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => H_loc p.1 p.2)
      (Metric.ball (0 : ℝ) α_H ×ˢ Metric.ball (0 : Euc4) r_H))
    (hH0 : ∀ α ∈ Metric.ball (0 : ℝ) α_H, H_loc α 0 = 0)
    (hH0_bij : Function.Bijective (fderiv ℝ (H_loc 0) 0))
    (hTrans : Function.Bijective (euc4SndCLM.comp ((fderiv ℝ (H_loc 0) 0).comp
      (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))))) :
    ∃ (α_cut r_pole R_col r_unell r_inj L_φ L_αv : ℝ) (b_q b_w_base : Bool)
      (φ_cut : ℝ → Euc 2 → Euc 2) (S_u : ℝ → SmoothEucDiffeo 4),
      0 < α_cut ∧ α_cut ≤ α_H ∧
      0 < r_pole ∧ R_col = (59 / 64 : ℝ) * r_pole ∧
      0 < r_unell ∧ r_unell < min (r_inj / 2) (1 / 8) ∧ 0 < r_inj ∧ r_inj ≤ r_H ∧
      0 < L_φ ∧ 0 < L_αv ∧
      (∀ α ∈ Metric.ball (0 : ℝ) α_cut, Set.InjOn (H_loc α) (Metric.ball (0 : Euc4) r_inj)) ∧
      (∀ α ∈ Metric.ball (0 : ℝ) α_cut, ∀ v ∈ Metric.closedBall (0 : Euc 2) 1, ‖φ_cut α v‖ ≤ L_φ * ‖v‖) ∧
      (∀ α₁ ∈ Metric.ball (0 : ℝ) α_cut, ∀ α₂ ∈ Metric.ball (0 : ℝ) α_cut,
        ∀ v ∈ Metric.closedBall (0 : Euc 2) 1, ‖φ_cut α₁ v - φ_cut α₂ v‖ ≤ L_αv * |α₁ - α₂| * ‖v‖) ∧
      (∀ α ∈ Metric.ball (0 : ℝ) α_cut, ∀ flipW b_pole : Bool,
        ∀ {R_in R_sync R_mid d_ref : ℝ},
          0 < R_in → R_in < R_sync → R_sync < R_mid → R_mid < R_col → 0 < d_ref →
          ∃ ρ_max : ℝ, 0 < ρ_max ∧ ρ_max ≤ d_ref ∧
            ∀ {ρ_w : ℝ}, 0 < ρ_w → ρ_w ≤ ρ_max →
              ∃ A_euc : Cdx25B2RegularAnnulus Euc4,
                (∀ q : attachingRegion,
                  A_euc.F (handleToEuc4 q.1) =
                    euc2ProdToEuc4 (ρ_w • tgReflY2D flipW (tgReflX2D b_pole q.1.2.1), R_in • q.1.1.1)) ∧
                (∀ q : attachingRegion,
                  A_euc.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
                    H_loc α (euc2ProdToEuc4 (r_unell • tgReflX2D b_q q.1.1.1,
                      ρ_w • tgReflX2D (b_w_base == (flipW == b_pole)) q.1.2.1))) ∧
                (∀ z ∈ cdx25B_annulus,
                  R_in ≤ ‖(euc4ToEuc2Prod (A_euc.F z)).2‖ ∧
                  ((‖(euc4ToEuc2Prod (A_euc.F z)).2‖ ≤ R_mid ∧
                    ‖(euc4ToEuc2Prod (A_euc.F z)).1 -
                      swP1MidJ_02D1_shearBump R_sync R_mid ‖(euc4ToEuc2Prod (A_euc.F z)).2‖ •
                        φ_cut α (euc4SndCLM (A_euc.F z))‖ ≤ 2 * ρ_w) ∨
                   (R_mid ≤ ‖(euc4ToEuc2Prod (A_euc.F z)).2‖ ∧
                    ∃ w ∈ Metric.ball (0 : Euc4) r_inj,
                      ‖(euc4ToEuc2Prod w).1‖ ≤ r_unell ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ d_ref ∧
                      A_euc.F z = H_loc α w))) ∧
                (∀ z ∈ cdx25B_openAnnulus,
                  (‖(euc4ToEuc2Prod (A_euc.F z)).2‖ ≤ R_mid ∧
                    ‖(euc4ToEuc2Prod (A_euc.F z)).1 -
                      swP1MidJ_02D1_shearBump R_sync R_mid ‖(euc4ToEuc2Prod (A_euc.F z)).2‖ •
                        φ_cut α (euc4SndCLM (A_euc.F z))‖ ≤ 2 * ρ_w) ∨
                  (R_mid ≤ ‖(euc4ToEuc2Prod (A_euc.F z)).2‖ ∧
                    ∃ w ∈ Metric.ball (0 : Euc4) r_inj,
                      ‖(euc4ToEuc2Prod w).1‖ < r_unell ∧ ‖(euc4ToEuc2Prod w).2‖ < d_ref ∧
                      A_euc.F z = H_loc α w))) := by
  classical
  let ι₁ : Euc 2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
  let ι₂ : Euc 2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))
  let A_mat : Euc 2 →L[ℝ] Euc 2 := euc4SndCLM.comp ((fderiv ℝ (H_loc 0) 0).comp ι₁)
  let eA : Euc 2 ≃L[ℝ] Euc 2 := ContinuousLinearEquiv.ofBijective A_mat
    (LinearMap.ker_eq_bot.mpr hTrans.1) (LinearMap.range_eq_top.mpr hTrans.2)
  have heA_app : ∀ y : Euc 2, A_mat (eA.symm y) = y := fun y => eA.apply_symm_apply y
  have heA_symm : ∀ x : Euc 2, eA.symm (A_mat x) = x := fun x => eA.symm_apply_apply x
  -- 1. Uniform injectivity & bijectivity of `H_loc α` on `ball 0 r_inj` for `α ∈ ball 0 α_inj`:
  let eL0 : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (H_loc 0) 0)
    (LinearMap.ker_eq_bot.mpr hH0_bij.1) (LinearMap.range_eq_top.mpr hH0_bij.2)
  let inr4 : Euc4 →L[ℝ] ℝ × Euc4 := ContinuousLinearMap.inr ℝ ℝ Euc4
  let D_H : ℝ × Euc4 → (Euc4 →L[ℝ] Euc4) := fun p => (fderiv ℝ (fun q : ℝ × Euc4 => H_loc q.1 q.2) p).comp inr4
  have hU_open : IsOpen (Metric.ball (0 : ℝ) α_H ×ˢ Metric.ball (0 : Euc4) r_H) :=
    isOpen_iff_mem_nhds.mpr fun p hp => swP1MidJ_02D2_ball_prod_mem_nhds hp.1 hp.2
  have hDH_cont : ContinuousOn D_H (Metric.ball (0 : ℝ) α_H ×ˢ Metric.ball (0 : Euc4) r_H) :=
    (hH_cd.continuousOn_fderiv_of_isOpen hU_open (by simp)).clm_comp continuousOn_const
  have hDH_eq : ∀ α ∈ Metric.ball (0 : ℝ) α_H, ∀ x ∈ Metric.ball (0 : Euc4) r_H, fderiv ℝ (H_loc α) x = D_H (α, x) :=
    fun α hα x hx => by
      have hd := (hH_cd.contDiffAt (swP1MidJ_02D2_ball_prod_mem_nhds hα hx)).differentiableAt (by simp)
      exact (hd.hasFDerivAt.comp x ((hasFDerivAt_const α x).prodMk (hasFDerivAt_id x))).fderiv
  let c₀ : ℝ := (2 * (‖(eL0.symm : Euc4 →L[ℝ] Euc4)‖ + 1))⁻¹
  have hc0 : 0 < c₀ := by dsimp only [c₀]; positivity
  obtain ⟨δ_inj, hδinj0, hδinj⟩ := Metric.continuousAt_iff.mp
    (hDH_cont.continuousAt (swP1MidJ_02D2_ball_prod_mem_nhds (mem_ball_self hαH) (mem_ball_self hrH))) c₀ hc0
  let α_inj : ℝ := min α_H δ_inj
  let r_inj : ℝ := min r_H δ_inj
  have hαinj0 : 0 < α_inj := lt_min hαH hδinj0
  have hrinj0 : 0 < r_inj := lt_min hrH hδinj0
  have hH_fd_close : ∀ α ∈ Metric.ball (0 : ℝ) α_inj, ∀ x ∈ Metric.ball (0 : Euc4) r_inj,
      ‖fderiv ℝ (H_loc α) x - (eL0 : Euc4 →L[ℝ] Euc4)‖ ≤ c₀ := fun α hα x hx => by
    have hα' : α ∈ Metric.ball (0 : ℝ) α_H := Metric.ball_subset_ball (min_le_left _ _) hα
    have hx' : x ∈ Metric.ball (0 : Euc4) r_H := Metric.ball_subset_ball (min_le_left _ _) hx
    rw [hDH_eq α hα' x hx', show (eL0 : Euc4 →L[ℝ] Euc4) = D_H (0, 0) from hDH_eq 0 (mem_ball_self hαH) 0 (mem_ball_self hrH)]
    have hd : dist (α, x) (0, 0) < δ_inj := by
      rw [Prod.dist_eq, dist_zero_right, dist_zero_right]
      exact max_lt ((mem_ball_zero_iff.mp hα).trans_le (min_le_right _ _))
        ((mem_ball_zero_iff.mp hx).trans_le (min_le_right _ _))
    have hlt := hδinj hd; rw [dist_eq_norm] at hlt; exact hlt.le
  have heL0_lb : ∀ v : Euc4, 2 * c₀ * ‖v‖ ≤ ‖eL0 v‖ := fun v => by
    have h1 : ‖v‖ = ‖eL0.symm (eL0 v)‖ := by simp
    have h2 : ‖eL0.symm (eL0 v)‖ ≤ (‖(eL0.symm : Euc4 →L[ℝ] Euc4)‖ + 1) * ‖eL0 v‖ :=
      ((eL0.symm : Euc4 →L[ℝ] Euc4).le_opNorm (eL0 v)).trans (by nlinarith [norm_nonneg (eL0 v)])
    have hpos : 0 < ‖(eL0.symm : Euc4 →L[ℝ] Euc4)‖ + 1 := by positivity
    rw [h1]; dsimp only [c₀]
    have h3 : 2 * (2 * (‖(eL0.symm : Euc4 →L[ℝ] Euc4)‖ + 1))⁻¹ * ((‖(eL0.symm : Euc4 →L[ℝ] Euc4)‖ + 1) * ‖eL0 v‖) = ‖eL0 v‖ := by
      field_simp [hpos.ne']
    nlinarith [h2, h3, inv_pos.mpr (by positivity : (0 : ℝ) < 2 * (‖(eL0.symm : Euc4 →L[ℝ] Euc4)‖ + 1))]
  have hH_inj : ∀ α ∈ Metric.ball (0 : ℝ) α_inj, Set.InjOn (H_loc α) (Metric.ball (0 : Euc4) r_inj) :=
    fun α hα x hx y hy hEq => by
      have hα' : α ∈ Metric.ball (0 : ℝ) α_H := Metric.ball_subset_ball (min_le_left _ _) hα
      have hmv := (convex_ball (0 : Euc4) r_inj).norm_image_sub_le_of_norm_fderiv_le
        (f := fun z => H_loc α z - eL0 z) (C := c₀)
        (fun z hz => (((hH_cd.contDiffAt (swP1MidJ_02D2_ball_prod_mem_nhds hα' (Metric.ball_subset_ball (min_le_left _ _) hz))).comp z
          ((contDiffAt_const (c := α)).prodMk contDiffAt_id)).differentiableAt (by simp)).sub eL0.differentiableAt)
        (fun z hz => by
          have hd : DifferentiableAt ℝ (H_loc α) z :=
            ((hH_cd.contDiffAt (swP1MidJ_02D2_ball_prod_mem_nhds hα' (Metric.ball_subset_ball (min_le_left _ _) hz))).comp z
              ((contDiffAt_const (c := α)).prodMk contDiffAt_id)).differentiableAt (by simp)
          have hfd : fderiv ℝ (fun w => H_loc α w - eL0 w) z = fderiv ℝ (H_loc α) z - (eL0 : Euc4 →L[ℝ] Euc4) :=
            (hd.hasFDerivAt.sub eL0.hasFDerivAt).fderiv
          rw [hfd]; exact hH_fd_close α hα z hz) hy hx
      have hsub : (H_loc α x - eL0 x) - (H_loc α y - eL0 y) = -eL0 (x - y) := by rw [hEq, map_sub]; abel
      rw [hsub, norm_neg] at hmv
      have hlb := heL0_lb (x - y)
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith only [hmv, hlb, hc0, norm_nonneg (x - y)]))
  have hH_bij : ∀ α ∈ Metric.ball (0 : ℝ) α_inj, ∀ x ∈ Metric.ball (0 : Euc4) r_inj,
      Function.Bijective (fderiv ℝ (H_loc α) x) := fun α hα x hx => by
    have hinj : Function.Injective (fderiv ℝ (H_loc α) x) := by
      rw [injective_iff_map_eq_zero]; intro v hv
      have hcl := hH_fd_close α hα x hx
      have h1 : ‖eL0 v‖ = ‖(fderiv ℝ (H_loc α) x - (eL0 : Euc4 →L[ℝ] Euc4)) v‖ := by
        simp [hv]
      have h2 := ((fderiv ℝ (H_loc α) x - (eL0 : Euc4 →L[ℝ] Euc4)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hcl (norm_nonneg v))
      have hlb := heL0_lb v
      exact norm_le_zero_iff.mp (by nlinarith only [h1, h2, hlb, hc0, norm_nonneg v])
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- 2. Parametric pure-shear straightening on `H_sw α z := tgSwap4D (H_loc α z)`:
  let H_sw : ℝ → Euc4 → Euc4 := fun α z => tgSwap4D.toEquiv (H_loc α z)
  have hHsw_cd : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => H_sw p.1 p.2)
      (Metric.ball (0 : ℝ) α_H ×ˢ Metric.ball (0 : Euc4) r_H) :=
    tgSwap4D.contDiff_toFun.comp_contDiffOn hH_cd
  have hHsw0 : ∀ α ∈ Metric.ball (0 : ℝ) α_H, H_sw α 0 = 0 := fun α hα => by
    dsimp only [H_sw]; rw [hH0 α hα]
    change euc2ProdToEuc4 ((euc4ToEuc2Prod (0 : Euc4)).2, (euc4ToEuc2Prod (0 : Euc4)).1) = 0
    ext i; fin_cases i <;> simp [euc2ProdToEuc4, euc4ToEuc2Prod]
  have hHsw_fd0 : fderiv ℝ (H_sw 0) 0 = (fderiv ℝ (tgSwap4D.toEquiv : Euc4 → Euc4) 0).comp (fderiv ℝ (H_loc 0) 0) := by
    have hd1 := ((hH_cd.contDiffAt (swP1MidJ_02D2_ball_prod_mem_nhds (mem_ball_self hαH) (mem_ball_self hrH))).comp (0 : Euc4)
      ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (tgSwap4D.toEquiv : Euc4 → Euc4) (H_loc 0 0) :=
      tgSwap4D.contDiff_toFun.differentiable (by simp) _
    change fderiv ℝ ((tgSwap4D.toEquiv : Euc4 → Euc4) ∘ H_loc 0) 0 = _
    rw [fderiv_comp (0 : Euc4) hd2 hd1, hH0 0 (mem_ball_self hαH)]
  have hSwap_clm : fderiv ℝ (tgSwap4D.toEquiv : Euc4 → Euc4) 0 =
      euc2ProdToEuc4CLM.comp (euc4SndCLM.prod euc4FstCLM) :=
    (euc2ProdToEuc4CLM.comp (euc4SndCLM.prod euc4FstCLM)).hasFDerivAt.fderiv
  have hHsw0_bij : Function.Bijective (fderiv ℝ (H_sw 0) 0) := by
    rw [hHsw_fd0]; exact (tgSwap4D.bijective_fderiv 0).comp hH0_bij
  have hHsw_A : euc4FstCLM.comp ((fderiv ℝ (H_sw 0) 0).comp ι₁) = A_mat := by
    apply ContinuousLinearMap.ext; intro v
    simp only [ContinuousLinearMap.comp_apply, hHsw_fd0, hSwap_clm]
    change euc4FstCLM (euc2ProdToEuc4 (euc4SndCLM _, euc4FstCLM _)) = _
    rw [swP1MidJ_02D2_fst_mk]; rfl
  obtain ⟨φ_cut, S_sw, α_1, r_1, hα1, hα1_le, hr1, hr1_le, hφ_cd, hφ0, hSsw_to, hSsw_inv,
    hSH_cd, hSH0, hSH_flat, hSH_A_bij, hSH_C_bij⟩ :=
    swP1MidJ_param_vertical_straighten_germ hαH hrH hHsw_cd hHsw0 hHsw0_bij (hHsw_A.symm ▸ hTrans)
  obtain ⟨L_φ, L_αv, hLφ0, hLαv0, hLφ_bd, hLαv_bd⟩ := swP1MidJ_02D2_shear_lip_and_alpha_lip hα1 hφ_cd hφ0
  -- 3. Un-ellipsing annulus for `A_mat` and normalized `H_norm` with `A = id`, `det2D C > 0`:
  obtain ⟨b_q, R_round, A_unell, hR1, hUn_in, hUn_out, hUn_bd⟩ :=
    swPosGenus04A1_gl2_unellipse_annulus_euc A_mat hTrans
  have hA_gt_of_ge : ∀ {r : ℝ}, 0 < r → ∀ q : Euc 2, r * R_round ≤ ‖q‖ → r < ‖A_mat q‖ := fun {r} hr0 q hq => by
    have hqn : 0 < ‖q‖ := lt_of_lt_of_le (mul_pos hr0 (by linarith)) hq
    let θ : Euc 2 := tgReflX2D b_q (‖q‖⁻¹ • q)
    have hθ1 : ‖θ‖ = 1 := by
      dsimp only [θ]; rw [tgReflX2D_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hqn.le), inv_mul_cancel₀ hqn.ne']
    let q_ar : attachingRegion :=
      ⟨(⟨θ, mem_closedBall_zero_iff.mpr hθ1.le⟩, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩),
        mem_sphere_zero_iff_norm.mpr hθ1⟩
    let z32 : Euc4 := euc2ProdToEuc4 ((3 / 2 : ℝ) • θ, 0)
    have hz32_ann : z32 ∈ cdx25B_annulus := by
      refine ⟨?_, ?_, ?_⟩ <;> simp [z32, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, hθ1]; norm_num
    have hgt1 : 1 < ‖A_mat (euc4FstCLM (A_unell.F z32))‖ :=
      (hUn_bd z32 hz32_ann).2.1 (by simp [z32, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, hθ1]; norm_num)
    have hout := hUn_out q_ar
    change A_unell.F z32 = euc2ProdToEuc4 (R_round • tgReflX2D b_q θ, 0) at hout
    have hfst : euc4FstCLM (A_unell.F z32) = (R_round * ‖q‖⁻¹) • q := by
      rw [hout, swP1MidJ_02D2_fst_mk]; dsimp only [θ]; rw [tgReflX2D_invol, smul_smul]
    rw [hfst, map_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith) (inv_nonneg.mpr hqn.le))] at hgt1
    have h1 : ‖q‖ < R_round * ‖A_mat q‖ := by
      have hmul := mul_lt_mul_of_pos_right hgt1 hqn
      have hrhs : R_round * ‖q‖⁻¹ * ‖A_mat q‖ * ‖q‖ = R_round * ‖A_mat q‖ := by field_simp [hqn.ne']
      linarith
    nlinarith
  obtain ⟨b_w_base, hC_det⟩ := swP1MidJ_02D2_exists_refl_det2D_pos hSH_C_bij
  let P_lin : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp (((eA.symm : Euc 2 →L[ℝ] Euc 2).comp euc4FstCLM).prod ((tgReflX2D b_w_base).comp euc4SndCLM))
  have hPlin_apply : ∀ z : Euc4, P_lin z = euc2ProdToEuc4 (eA.symm (euc4FstCLM z), tgReflX2D b_w_base (euc4SndCLM z)) :=
    fun _ => rfl
  let r_norm : ℝ := r_1 / (‖P_lin‖ + 1)
  have hrnorm0 : 0 < r_norm := by dsimp only [r_norm]; positivity
  let H_norm : ℝ → Euc4 → Euc4 := fun α z => (S_sw α).toEquiv (H_sw α (P_lin z))
  have hPlin_mem : ∀ z ∈ Metric.ball (0 : Euc4) r_norm, P_lin z ∈ Metric.ball (0 : Euc4) r_1 := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    have h1 := P_lin.le_opNorm z
    have h2 : r_norm * (‖P_lin‖ + 1) = r_1 := div_mul_cancel₀ r_1 (by positivity)
    nlinarith only [h1, h2, hz, norm_nonneg z, norm_nonneg P_lin]
  have hHnorm_cd : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => H_norm p.1 p.2)
      (Metric.ball (0 : ℝ) α_1 ×ˢ Metric.ball (0 : Euc4) r_norm) := fun p hp =>
    ((hSH_cd.contDiffAt (swP1MidJ_02D2_ball_prod_mem_nhds hp.1 (hPlin_mem p.2 hp.2))).comp p
      (contDiffAt_fst.prodMk (P_lin.contDiff.contDiffAt.comp p contDiffAt_snd))).contDiffWithinAt
  have hHnorm0 : ∀ α ∈ Metric.ball (0 : ℝ) α_1, H_norm α 0 = 0 := fun α hα => by
    dsimp only [H_norm]; rw [map_zero]; exact hSH0 α hα
  have hHnorm2_zero : ∀ α ∈ Metric.ball (0 : ℝ) α_1, ∀ u : Euc 2, ‖u‖ < r_norm →
      (euc4ToEuc2Prod (H_norm α (euc2ProdToEuc4 (u, 0)))).2 = 0 := fun α hα u hu => by
    dsimp only [H_norm]; rw [hPlin_apply, swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk, map_zero]
    apply hSH_flat α hα
    have h1 := hPlin_mem (euc2ProdToEuc4 (u, 0)) (by
      rw [mem_ball_zero_iff]; exact (swP1MidJ_02D2_norm_prod u 0).trans_lt (by simpa using hu))
    rw [mem_ball_zero_iff, hPlin_apply, swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk, map_zero] at h1
    have h2 := (swP1MidJ_02D2_norm_split (euc2ProdToEuc4 (eA.symm u, 0))).1
    rw [swP1MidJ_02D2_fst_mk] at h2; exact h2.trans_lt h1
  have hHnorm_fd0 : fderiv ℝ (H_norm 0) 0 = (fderiv ℝ ((S_sw 0).toEquiv ∘ H_sw 0) 0).comp P_lin := by
    have hd : DifferentiableAt ℝ ((S_sw 0).toEquiv ∘ H_sw 0) 0 :=
      ((hSH_cd.contDiffAt (swP1MidJ_02D2_ball_prod_mem_nhds (mem_ball_self hα1) (mem_ball_self hr1))).comp (0 : Euc4)
        ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id)).differentiableAt (by simp)
    have hd' : HasFDerivAt ((S_sw 0).toEquiv ∘ H_sw 0) (fderiv ℝ ((S_sw 0).toEquiv ∘ H_sw 0) 0) (P_lin 0) := by
      rw [map_zero]; exact hd.hasFDerivAt
    exact (hd'.comp (0 : Euc4) P_lin.hasFDerivAt).fderiv
  have hSH0_fst : euc4FstCLM.comp ((fderiv ℝ ((S_sw 0).toEquiv ∘ H_sw 0) 0).comp ι₁) = A_mat := by
    have hd1 : DifferentiableAt ℝ (H_sw 0) 0 :=
      ((hHsw_cd.contDiffAt (swP1MidJ_02D2_ball_prod_mem_nhds (mem_ball_self hαH) (mem_ball_self hrH))).comp (0 : Euc4)
        ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id)).differentiableAt (by simp)
    have hfun : euc4FstCLM ∘ ((S_sw 0).toEquiv ∘ H_sw 0) = euc4FstCLM ∘ H_sw 0 := funext fun z => by
      change euc4FstCLM ((S_sw 0).toEquiv (H_sw 0 z)) = _; rw [hSsw_to 0 (mem_ball_self hα1), swP1MidJ_02D2_fst_mk]; rfl
    have hfd_eq : euc4FstCLM.comp (fderiv ℝ ((S_sw 0).toEquiv ∘ H_sw 0) 0) = euc4FstCLM.comp (fderiv ℝ (H_sw 0) 0) := by
      have hd_s := ((S_sw 0).contDiff_toFun.differentiable (by simp) (H_sw 0 0)).hasFDerivAt.comp (0 : Euc4) hd1.hasFDerivAt
      have hL := euc4FstCLM.hasFDerivAt.comp (0 : Euc4) hd_s
      have hfd2 : HasFDerivAt (euc4FstCLM ∘ ((S_sw 0).toEquiv ∘ H_sw 0)) (euc4FstCLM.comp (fderiv ℝ (H_sw 0) 0)) 0 := by
        rw [hfun]; exact euc4FstCLM.hasFDerivAt.comp (0 : Euc4) hd1.hasFDerivAt
      have h1 := hL.unique hfd2
      rw [← hd_s.fderiv] at h1; exact h1
    rw [← ContinuousLinearMap.comp_assoc, hfd_eq, ContinuousLinearMap.comp_assoc, hHsw_A]
  have hHnorm_A_id : euc4FstCLM.comp ((fderiv ℝ (H_norm 0) 0).comp ι₁) = ContinuousLinearMap.id ℝ (Euc 2) := by
    apply ContinuousLinearMap.ext; intro u
    have hPι₁ : P_lin (ι₁ u) = ι₁ (eA.symm u) := by
      rw [hPlin_apply]; change euc2ProdToEuc4 (eA.symm (euc4FstCLM (euc2ProdToEuc4 (u, 0))),
        tgReflX2D b_w_base (euc4SndCLM (euc2ProdToEuc4 (u, 0)))) = euc2ProdToEuc4 (eA.symm u, 0)
      rw [swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk, map_zero]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hHnorm_fd0, hPι₁]
    have h1 := congrArg (fun T : Euc 2 →L[ℝ] Euc 2 => T (eA.symm u)) hSH0_fst
    exact h1.trans (eA.apply_symm_apply u)
  have hHnorm_C_det : 0 < det2D (euc4SndCLM.comp ((fderiv ℝ (H_norm 0) 0).comp ι₂)) := by
    have hCeq : euc4SndCLM.comp ((fderiv ℝ (H_norm 0) 0).comp ι₂) =
        (euc4SndCLM.comp ((fderiv ℝ ((S_sw 0).toEquiv ∘ H_sw 0) 0).comp ι₂)).comp (tgReflX2D b_w_base) := by
      apply ContinuousLinearMap.ext; intro w
      have hPι₂ : P_lin (ι₂ w) = ι₂ (tgReflX2D b_w_base w) := by
        rw [hPlin_apply]; change euc2ProdToEuc4 (eA.symm (euc4FstCLM (euc2ProdToEuc4 (0, w))),
          tgReflX2D b_w_base (euc4SndCLM (euc2ProdToEuc4 (0, w)))) = euc2ProdToEuc4 (0, tgReflX2D b_w_base w)
        rw [swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk, map_zero]
      simp only [ContinuousLinearMap.comp_apply, hHnorm_fd0, hPι₂]
    rwa [hCeq]
  let R_tail : ℝ := max 2 ((‖A_mat‖ + 1) * R_round + 2)
  obtain ⟨α_col, C_bd, r_colmax, hαcol0, hαcol_le, hCbd0, hrcolmax0, hIdCol⟩ :=
    swP1MidJ_02D1_param_idA_collar_euc hα1 hrnorm0 (le_max_left _ _) hHnorm_cd hHnorm0 hHnorm2_zero
      hHnorm_A_id hHnorm_C_det
  -- 4. Contraction threshold for surjectivity of `y ↦ (H_norm α (y, 0)).1` onto `closedBall 0 ((63.25/64) * r_pole)`:
  let D_Hn : ℝ × Euc4 → (Euc4 →L[ℝ] Euc4) := fun p => (fderiv ℝ (fun q : ℝ × Euc4 => H_norm q.1 q.2) p).comp inr4
  have hUnorm_open : IsOpen (Metric.ball (0 : ℝ) α_1 ×ˢ Metric.ball (0 : Euc4) r_norm) :=
    isOpen_iff_mem_nhds.mpr fun p hp => swP1MidJ_02D2_ball_prod_mem_nhds hp.1 hp.2
  have hDHn_cont : ContinuousOn D_Hn (Metric.ball (0 : ℝ) α_1 ×ˢ Metric.ball (0 : Euc4) r_norm) :=
    (hHnorm_cd.continuousOn_fderiv_of_isOpen hUnorm_open (by simp)).clm_comp continuousOn_const
  have hDHn_eq : ∀ α ∈ Metric.ball (0 : ℝ) α_1, ∀ z ∈ Metric.ball (0 : Euc4) r_norm,
      fderiv ℝ (H_norm α) z = D_Hn (α, z) := fun α hα z hz => by
    have hd := (hHnorm_cd.contDiffAt (swP1MidJ_02D2_ball_prod_mem_nhds hα hz)).differentiableAt (by simp)
    exact (hd.hasFDerivAt.comp z ((hasFDerivAt_const α z).prodMk (hasFDerivAt_id z))).fderiv
  obtain ⟨δ_surj, hδsurj0, hδsurj⟩ := Metric.continuousAt_iff.mp
    (hDHn_cont.continuousAt (swP1MidJ_02D2_ball_prod_mem_nhds (mem_ball_self hα1) (mem_ball_self hrnorm0)))
    (1 / 256 : ℝ) (by norm_num)
  -- 5. Fix uniform `α_cut, r_pole, R_col, r_unell` and unswapped shear diffeo `S_u`:
  let α_cut : ℝ := min (min α_col (α_1 / 2)) (min α_inj δ_surj)
  have hαcut0 : 0 < α_cut := lt_min (lt_min hαcol0 (half_pos hα1)) (lt_min hαinj0 hδsurj0)
  have hαcut_le_col : α_cut ≤ α_col := (min_le_left _ _).trans (min_le_left _ _)
  have hαcut_le_half1 : α_cut ≤ α_1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hαcut_le_inj : α_cut ≤ α_inj := (min_le_right _ _).trans (min_le_left _ _)
  have hαcut_le_surj : α_cut ≤ δ_surj := (min_le_right _ _).trans (min_le_right _ _)
  let r_pole : ℝ := min (min r_colmax (min (r_norm / 2) (δ_surj / 2)))
    (min (r_inj / (4 * R_round)) (1 / (16 * R_round)))
  have hrpole0 : 0 < r_pole := lt_min (lt_min hrcolmax0 (lt_min (half_pos hrnorm0) (half_pos hδsurj0)))
    (lt_min (by positivity) (by positivity))
  let R_col : ℝ := (59 / 64 : ℝ) * r_pole
  let r_unell : ℝ := R_round * r_pole
  have hrunell0 : 0 < r_unell := by dsimp only [r_unell]; positivity
  have hrunell_lt : r_unell < min (r_inj / 2) (1 / 8) := by
    refine lt_min ?_ ?_
    · have h1 : r_pole ≤ r_inj / (4 * R_round) := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : r_pole * (4 * R_round) ≤ r_inj := (le_div_iff₀ (by positivity)).mp h1
      dsimp only [r_unell]; linarith
    · have h1 : r_pole ≤ 1 / (16 * R_round) := (min_le_right _ _).trans (min_le_right _ _)
      have h2 : r_pole * (16 * R_round) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
      dsimp only [r_unell]; linarith
  have hφα_cd_all : ∀ α ∈ Metric.ball (0 : ℝ) α_1, ContDiff ℝ ∞ (φ_cut α) := fun α hα =>
    contDiff_iff_contDiffAt.mpr fun y =>
      (hφ_cd.contDiffAt (swP1MidJ_02D2_ball_univ_mem_nhds (z := y) hα)).comp y ((contDiffAt_const (c := α)).prodMk contDiffAt_id)
  let S_u : ℝ → SmoothEucDiffeo 4 := fun α =>
    if h : α ∈ Metric.ball (0 : ℝ) α_1 then swP1MidJ_02D2_mkUShear (φ_cut α) (hφα_cd_all α h) else tgSwap4D
  have hSu_to : ∀ α ∈ Metric.ball (0 : ℝ) α_1, ∀ z : Euc4, (S_u α).toEquiv z =
      euc2ProdToEuc4 (euc4FstCLM z - φ_cut α (euc4SndCLM z), euc4SndCLM z) := fun α hα z => by
    dsimp only [S_u]; rw [dite_eq_left hα]; rfl
  have hSu_inv : ∀ α ∈ Metric.ball (0 : ℝ) α_1, ∀ z : Euc4, (S_u α).toEquiv.symm z =
      euc2ProdToEuc4 (euc4FstCLM z + φ_cut α (euc4SndCLM z), euc4SndCLM z) := fun α hα z => by
    dsimp only [S_u]; rw [dite_eq_left hα]; rfl
  have hSu_eq_conj : ∀ α ∈ Metric.ball (0 : ℝ) α_1, ∀ z : Euc4,
      (S_u α).toEquiv z = tgSwap4D.toEquiv ((S_sw α).toEquiv (tgSwap4D.toEquiv z)) := fun α hα z => by
    rw [hSu_to α hα, hSsw_to α hα]
    have hf : euc4FstCLM (tgSwap4D.toEquiv z) = euc4SndCLM z := swP1MidJ_02D2_fst_mk _ _
    have hs : euc4SndCLM (tgSwap4D.toEquiv z) = euc4FstCLM z := swP1MidJ_02D2_snd_mk _ _
    rw [hf, hs]
    change _ = euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 _)).2, (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1)
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  refine ⟨α_cut, r_pole, R_col, r_unell, r_inj, L_φ, L_αv, b_q, b_w_base, φ_cut, S_u,
    hαcut0, hαcut_le_col.trans (hαcol_le.trans hα1_le), hrpole0, rfl, hrunell0, hrunell_lt, hrinj0, min_le_left _ _,
    hLφ0, hLαv0,
    fun α hα => hH_inj α (Metric.ball_subset_ball hαcut_le_inj hα),
    fun α hα v hv => hLφ_bd α (Metric.ball_subset_closedBall (Metric.ball_subset_ball hαcut_le_half1 hα)) v hv,
    fun α₁ hα₁ α₂ hα₂ v hv => hLαv_bd α₁ (Metric.ball_subset_closedBall (Metric.ball_subset_ball hαcut_le_half1 hα₁))
      α₂ (Metric.ball_subset_closedBall (Metric.ball_subset_ball hαcut_le_half1 hα₂)) v hv, ?_⟩
  -- 6. Per-`α` 5-segment Euclidean assembly:
  intro α hα flipW b_pole R_in R_sync R_mid d_ref hRin0 hR_is hR_sm hR_mc hdref0
  have hα_col : α ∈ Metric.ball (0 : ℝ) α_col := Metric.ball_subset_ball hαcut_le_col hα
  have hα_1 : α ∈ Metric.ball (0 : ℝ) α_1 := Metric.ball_subset_ball hαcol_le hα_col
  have hα_inj : α ∈ Metric.ball (0 : ℝ) α_inj := Metric.ball_subset_ball hαcut_le_inj hα
  have hα_H : α ∈ Metric.ball (0 : ℝ) α_H := Metric.ball_subset_ball hα1_le hα_1
  have hα_surj : α ∈ Metric.ball (0 : ℝ) δ_surj := Metric.ball_subset_ball hαcut_le_surj hα
  let d_eff : ℝ := min d_ref (r_inj / 4)
  have hdeff0 : 0 < d_eff := lt_min hdref0 (by positivity)
  let O_in : Set Euc4 := {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < r_unell ∧ ‖(euc4ToEuc2Prod w).2‖ < d_eff}
  have hOin_open : IsOpen O_in :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hOin_sub : O_in ⊆ Metric.ball (0 : Euc4) r_inj := fun w hw => by
    rw [mem_ball_zero_iff]
    have hpr := swP1MidJ_02D2_norm_prod (euc4ToEuc2Prod w).1 (euc4ToEuc2Prod w).2
    rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hpr
    have h1 : r_unell < r_inj / 2 := hrunell_lt.trans_le (min_le_left _ _)
    have h2 : d_eff ≤ r_inj / 4 := min_le_right _ _
    linarith [hw.1, hw.2]
  have hHα_cd : ContDiffOn ℝ ∞ (H_loc α) (Metric.ball (0 : Euc4) r_inj) := fun x hx =>
    ((hH_cd.contDiffAt (swP1MidJ_02D2_ball_prod_mem_nhds hα_H (Metric.ball_subset_ball (min_le_left _ _) hx))).comp x
      ((contDiffAt_const (c := α)).prodMk contDiffAt_id)).contDiffWithinAt
  let U_inner : Set Euc4 := H_loc α '' O_in
  have hUin_open : IsOpen U_inner :=
    swP1MidJ_02D2_isOpen_image_euc4 Metric.isOpen_ball hOin_open hOin_sub hHα_cd (hH_bij α hα_inj)
  -- 6a. Contraction mapping on `closedBall 0 ((63.5/64) * r_pole)` puts `K_core ⊆ U_inner`:
  have hKcore_sub : ∀ v : Euc 2, ‖v‖ ≤ (63.25 / 64 : ℝ) * r_pole →
      (S_u α).toEquiv.symm (euc2ProdToEuc4 (0, v)) ∈ U_inner := fun v hv => by
    let R_c : ℝ := (63.5 / 64 : ℝ) * r_pole
    have hRc0 : 0 ≤ R_c := by dsimp only [R_c]; positivity
    let f_α : Euc 2 → Euc 2 := fun y => euc4FstCLM (H_norm α (euc2ProdToEuc4 (y, 0)))
    have hf0 : f_α 0 = 0 := by
      dsimp only [f_α]; rw [show euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4], hHnorm0 α hα_1, map_zero]
    have hball_sub_rn : Metric.closedBall (0 : Euc 2) R_c ⊆ Metric.ball (0 : Euc 2) r_norm := fun y hy => by
      rw [mem_ball_zero_iff]; rw [mem_closedBall_zero_iff] at hy
      have h1 : r_pole ≤ r_norm / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      dsimp only [R_c] at hy; linarith
    have hball_sub_δ : Metric.closedBall (0 : Euc 2) R_c ⊆ Metric.ball (0 : Euc 2) δ_surj := fun y hy => by
      rw [mem_ball_zero_iff]; rw [mem_closedBall_zero_iff] at hy
      have h1 : r_pole ≤ δ_surj / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      dsimp only [R_c] at hy; linarith
    have hι1_norm : ∀ y : Euc 2, ‖euc2ProdToEuc4 (y, 0)‖ = ‖y‖ := fun y => by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two]; simp [euc2ProdToEuc4, Real.norm_eq_abs]
    have hdf_close : ∀ y ∈ Metric.closedBall (0 : Euc 2) R_c,
        DifferentiableAt ℝ f_α y ∧ ‖fderiv ℝ f_α y - ContinuousLinearMap.id ℝ (Euc 2)‖ ≤ 1 / 256 := fun y hy => by
      have hy_rn : euc2ProdToEuc4 (y, 0) ∈ Metric.ball (0 : Euc4) r_norm := by
        rw [mem_ball_zero_iff, hι1_norm]; exact mem_ball_zero_iff.mp (hball_sub_rn hy)
      have hdH : DifferentiableAt ℝ (H_norm α) (euc2ProdToEuc4 (y, 0)) :=
        ((hHnorm_cd.contDiffAt (swP1MidJ_02D2_ball_prod_mem_nhds hα_1 hy_rn)).comp _
          ((contDiffAt_const (c := α)).prodMk contDiffAt_id)).differentiableAt (by simp)
      have hmid : HasFDerivAt (H_norm α ∘ ι₁) ((fderiv ℝ (H_norm α) (euc2ProdToEuc4 (y, 0))).comp ι₁) y :=
        hdH.hasFDerivAt.comp y ι₁.hasFDerivAt
      have hfd : HasFDerivAt f_α (euc4FstCLM.comp ((fderiv ℝ (H_norm α) (euc2ProdToEuc4 (y, 0))).comp ι₁)) y :=
        euc4FstCLM.hasFDerivAt.comp y hmid
      refine ⟨hfd.differentiableAt, ?_⟩
      rw [hfd.fderiv, ← hHnorm_A_id]
      have hdiff_eq : euc4FstCLM.comp ((fderiv ℝ (H_norm α) (euc2ProdToEuc4 (y, 0))).comp ι₁) -
          euc4FstCLM.comp ((fderiv ℝ (H_norm 0) 0).comp ι₁) =
          euc4FstCLM.comp ((fderiv ℝ (H_norm α) (euc2ProdToEuc4 (y, 0)) - fderiv ℝ (H_norm 0) 0).comp ι₁) := by
        ext w; simp
      rw [hdiff_eq]
      have hD_cl : ‖fderiv ℝ (H_norm α) (euc2ProdToEuc4 (y, 0)) - fderiv ℝ (H_norm 0) 0‖ < 1 / 256 := by
        rw [hDHn_eq α hα_1 _ hy_rn, hDHn_eq 0 (mem_ball_self hα1) 0 (mem_ball_self hrnorm0)]
        have hd : dist (α, euc2ProdToEuc4 (y, 0)) (0, 0) < δ_surj := by
          rw [Prod.dist_eq, dist_zero_right, dist_zero_right, hι1_norm]
          exact max_lt (mem_ball_zero_iff.mp hα_surj) (mem_ball_zero_iff.mp (hball_sub_δ hy))
        have hlt := hδsurj hd; rwa [dist_eq_norm] at hlt
      apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
      have h1 := (swP1MidJ_02D2_norm_split ((fderiv ℝ (H_norm α) (euc2ProdToEuc4 (y, 0)) - fderiv ℝ (H_norm 0) 0) (ι₁ w))).1
      have h2 := ((fderiv ℝ (H_norm α) (euc2ProdToEuc4 (y, 0)) - fderiv ℝ (H_norm 0) 0).le_opNorm (ι₁ w))
      have h3 : ‖ι₁ w‖ = ‖w‖ := hι1_norm w
      rw [h3] at h2
      calc ‖euc4FstCLM ((fderiv ℝ (H_norm α) (euc2ProdToEuc4 (y, 0)) - fderiv ℝ (H_norm 0) 0) (ι₁ w))‖
          ≤ ‖(fderiv ℝ (H_norm α) (euc2ProdToEuc4 (y, 0)) - fderiv ℝ (H_norm 0) 0) (ι₁ w)‖ := h1
        _ ≤ ‖fderiv ℝ (H_norm α) (euc2ProdToEuc4 (y, 0)) - fderiv ℝ (H_norm 0) 0‖ * ‖w‖ := h2
        _ ≤ (1 / 256 : ℝ) * ‖w‖ := mul_le_mul_of_nonneg_right hD_cl.le (norm_nonneg w)
    let g_err : Euc 2 → Euc 2 := fun y => f_α y - y
    have hg_lip : ∀ y₁ ∈ Metric.closedBall (0 : Euc 2) R_c, ∀ y₂ ∈ Metric.closedBall (0 : Euc 2) R_c,
        ‖g_err y₁ - g_err y₂‖ ≤ (1 / 256 : ℝ) * ‖y₁ - y₂‖ := fun y₁ hy₁ y₂ hy₂ =>
      (convex_closedBall (0 : Euc 2) R_c).norm_image_sub_le_of_norm_fderiv_le (f := g_err) (C := 1 / 256)
        (fun y hy => (hdf_close y hy).1.sub differentiableAt_id)
        (fun y hy => by
          have hfd_g : fderiv ℝ g_err y = fderiv ℝ f_α y - ContinuousLinearMap.id ℝ (Euc 2) :=
            ((hdf_close y hy).1.hasFDerivAt.sub (hasFDerivAt_id y)).fderiv
          rw [hfd_g]; exact (hdf_close y hy).2) hy₂ hy₁
    let B_c := Metric.closedBall (0 : Euc 2) R_c
    have _ : CompleteSpace B_c := Metric.isClosed_closedBall.completeSpace_coe
    let T_fix : B_c → B_c := fun y =>
      ⟨v - g_err y.1, by
        rw [mem_closedBall_zero_iff]
        have h0 : g_err 0 = 0 := by simp [g_err, hf0]
        have h1 := hg_lip y.1 y.2 0 (mem_closedBall_self hRc0)
        rw [h0, sub_zero, sub_zero] at h1
        have hy_le : ‖y.1‖ ≤ R_c := mem_closedBall_zero_iff.mp y.2
        exact (norm_sub_le v (g_err y.1)).trans (by dsimp only [R_c] at hy_le ⊢; nlinarith only [hv, h1, hy_le, hrpole0])⟩
    have hContr : ContractingWith (⟨1 / 256, by norm_num⟩ : NNReal) T_fix := by
      refine ⟨show (1 / 256 : ℝ) < 1 by norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
      have hT : dist (T_fix a) (T_fix b) = ‖g_err a.1 - g_err b.1‖ := by
        change dist (v - g_err a.1) (v - g_err b.1) = _
        rw [dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
      rw [hT, Subtype.dist_eq, dist_eq_norm]
      exact hg_lip a.1 a.2 b.1 b.2
    have _ : Nonempty B_c := ⟨⟨0, mem_closedBall_self hRc0⟩⟩
    let y_fp := hContr.fixedPoint T_fix
    have hfy : f_α y_fp.1 = v := by
      have hEq : v - g_err y_fp.1 = y_fp.1 := congrArg Subtype.val hContr.fixedPoint_isFixedPt
      dsimp only [g_err] at hEq
      ext i; have hi := congrArg (fun w : Euc 2 => w i) hEq; simp at hi; linarith
    have hy_lt : ‖y_fp.1‖ < r_pole := (mem_closedBall_zero_iff.mp y_fp.2).trans_lt (by dsimp only [R_c]; linarith)
    have hy_rn : ‖y_fp.1‖ < r_norm := mem_ball_zero_iff.mp (hball_sub_rn y_fp.2)
    have hHn_eq : H_norm α (euc2ProdToEuc4 (y_fp.1, 0)) = euc2ProdToEuc4 (v, 0) := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod (H_norm α (euc2ProdToEuc4 (y_fp.1, 0)))]
      congr 1; exact Prod.ext hfy (hHnorm2_zero α hα_1 y_fp.1 hy_rn)
    have hSw_inv : (S_u α).toEquiv.symm (euc2ProdToEuc4 (0, v)) = H_loc α (euc2ProdToEuc4 (eA.symm y_fp.1, 0)) := by
      have h1 : (S_u α).toEquiv (H_loc α (euc2ProdToEuc4 (eA.symm y_fp.1, 0))) = euc2ProdToEuc4 (0, v) := by
        rw [hSu_eq_conj α hα_1]
        have hP : P_lin (euc2ProdToEuc4 (y_fp.1, 0)) = euc2ProdToEuc4 (eA.symm y_fp.1, 0) := by
          rw [hPlin_apply, swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk, map_zero]
        change tgSwap4D.toEquiv ((S_sw α).toEquiv (H_sw α (euc2ProdToEuc4 (eA.symm y_fp.1, 0)))) = _
        rw [← hP]; change tgSwap4D.toEquiv (H_norm α (euc2ProdToEuc4 (y_fp.1, 0))) = _
        rw [hHn_eq]; change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 (v, 0))).2, (euc4ToEuc2Prod (euc2ProdToEuc4 (v, 0))).1) = _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact (S_u α).toEquiv.symm_apply_eq.mpr h1.symm
    refine ⟨euc2ProdToEuc4 (eA.symm y_fp.1, 0), ⟨?_, ?_⟩, hSw_inv.symm⟩
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (eA.symm y_fp.1, 0))).1‖ < r_unell
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      by_contra hge; push Not at hge
      have hgt := hA_gt_of_ge hrpole0 (eA.symm y_fp.1) (by dsimp only [r_unell] at hge; linarith)
      have hAA : A_mat (eA.symm y_fp.1) = y_fp.1 := eA.apply_symm_apply y_fp.1
      rw [hAA] at hgt; linarith
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (eA.symm y_fp.1, 0))).2‖ < d_eff
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; exact hdeff0
  -- 6b. Tube lemma on compact `closedBall 0 ((63.25/64) * r_pole)`:
  have hSu_inv_cont : Continuous (fun p : Euc 2 × Euc 2 => (S_u α).toEquiv.symm (euc2ProdToEuc4 (p.1, p.2))) :=
    (S_u α).contDiff_invFun.continuous.comp euc2ProdToEuc4CLM.continuous
  have hOpen_pre : IsOpen ((fun p : Euc 2 × Euc 2 => (S_u α).toEquiv.symm (euc2ProdToEuc4 (p.1, p.2))) ⁻¹' U_inner) :=
    hUin_open.preimage hSu_inv_cont
  have hSub_pre : ({(0 : Euc 2)} : Set (Euc 2)) ×ˢ Metric.closedBall (0 : Euc 2) ((63.25 / 64 : ℝ) * r_pole) ⊆
      (fun p : Euc 2 × Euc 2 => (S_u α).toEquiv.symm (euc2ProdToEuc4 (p.1, p.2))) ⁻¹' U_inner := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    dsimp only at hu hv
    change (S_u α).toEquiv.symm (euc2ProdToEuc4 (u, v)) ∈ U_inner
    rw [mem_singleton_iff.mp hu]; exact hKcore_sub v (mem_closedBall_zero_iff.mp hv)
  obtain ⟨U_tube, V_tube, hUtube_open, _, h0_Utube, hK_Vtube, hUV_sub⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : Euc 2) ((63.25 / 64 : ℝ) * r_pole))
      hOpen_pre hSub_pre
  obtain ⟨ρ_tube, hρtube0, hball_Utube⟩ := Metric.isOpen_iff.mp hUtube_open 0 (h0_Utube rfl)
  have hTube_mem : ∀ u v : Euc 2, ‖u‖ < ρ_tube → ‖v‖ ≤ (63.25 / 64 : ℝ) * r_pole →
      (S_u α).toEquiv.symm (euc2ProdToEuc4 (u, v)) ∈ U_inner := fun u v hu hv =>
    hUV_sub (a := (u, v)) ⟨hball_Utube (mem_ball_zero_iff.mpr hu), hK_Vtube (mem_closedBall_zero_iff.mpr hv)⟩
  -- 6c. Collar from `02D1` + `ρ_max`:
  obtain ⟨ρ_colmax, hρcolmax0, hρcolmax_le, hColBuild⟩ :=
    hIdCol α hα_col r_pole hrpole0 ((min_le_left _ _).trans (min_le_left _ _))
  let ρ_max : ℝ := min (min ρ_colmax (d_eff / 2)) (ρ_tube / (2 * (C_bd + 1)))
  have hρmax0 : 0 < ρ_max := lt_min (lt_min hρcolmax0 (half_pos hdeff0)) (by positivity)
  refine ⟨ρ_max, hρmax0, ((min_le_left _ _).trans (min_le_right _ _)).trans ((half_le_self hdeff0.le).trans (min_le_left _ _)),
    fun {ρ_w} hρ0 hρle => ?_⟩
  have hρ_col : ρ_w ≤ ρ_colmax := hρle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρ_deff : ρ_w < d_eff := (hρle.trans ((min_le_left _ _).trans (min_le_right _ _))).trans_lt (half_lt_self hdeff0)
  have hρ_tube : max (C_bd * ρ_w) (2 * ρ_w) < ρ_tube := by
    have h1 : ρ_w * (2 * (C_bd + 1)) ≤ ρ_tube := (le_div_iff₀ (by positivity)).mp (hρle.trans (min_le_right _ _))
    exact max_lt (by nlinarith only [h1, hρ0, hCbd0]) (by nlinarith only [h1, hρ0, hCbd0])
  obtain ⟨hTail, A_col_raw, hAc_in, hAc_out, hAc_bd⟩ := hColBuild ρ_w hρ0 hρ_col
  -- Un-swap + invert `S_sw α` on `A_col_raw` → `A_col0` (in raw centered Whitney coords, `b_eff = true`):
  let ψ_sw : Euc4 → Euc4 := fun z => tgSwap4D.toEquiv ((S_sw α).toEquiv.symm z)
  have hψsw_eq : ∀ z : Euc4, ψ_sw z = (S_u α).toEquiv.symm (tgSwap4D.toEquiv z) := fun z => by
    have h1 : (S_u α).toEquiv (ψ_sw z) = tgSwap4D.toEquiv z := by
      rw [hSu_eq_conj α hα_1]
      change tgSwap4D.toEquiv ((S_sw α).toEquiv (tgSwap4D.toEquiv (tgSwap4D.toEquiv ((S_sw α).toEquiv.symm z)))) = _
      have hti : ∀ x : Euc4, tgSwap4D.toEquiv (tgSwap4D.toEquiv x) = x := fun x => by
        change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 _)).2, (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1) = x
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact euc2ProdToEuc4_euc4ToEuc2Prod x
      rw [hti, (S_sw α).toEquiv.apply_symm_apply]
    exact ((S_u α).toEquiv.symm_apply_eq.mpr h1.symm).symm
  have hψsw_cd : ContDiff ℝ ∞ ψ_sw := tgSwap4D.contDiff_toFun.comp (S_sw α).contDiff_invFun
  have hψsw_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ ψ_sw z) := fun z => by
    have hinv : ((S_sw α).toEquiv ∘ tgSwap4D.toEquiv) ∘ ψ_sw = id := funext fun x => by
      change (S_sw α).toEquiv (tgSwap4D.toEquiv (tgSwap4D.toEquiv ((S_sw α).toEquiv.symm x))) = x
      have hti : ∀ y : Euc4, tgSwap4D.toEquiv (tgSwap4D.toEquiv y) = y := fun y => by
        change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 _)).2, (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1) = y
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact euc2ProdToEuc4_euc4ToEuc2Prod y
      rw [hti, (S_sw α).toEquiv.apply_symm_apply]
    have hd1 := hψsw_cd.differentiable (by simp) z
    have hd2 := ((S_sw α).contDiff_toFun.comp tgSwap4D.contDiff_toFun).differentiable (by simp) (ψ_sw z)
    have hc := (hd2.hasFDerivAt.comp z hd1.hasFDerivAt).unique (by rw [hinv]; exact hasFDerivAt_id z)
    have hinj : Function.Injective (fderiv ℝ ψ_sw z) := fun a b hab => by
      have := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T (a - b)) hc
      simp [hab] at this; exact sub_eq_zero.mp this.symm
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hψsw_inj : Function.Injective ψ_sw := tgSwap4D.toEquiv.injective.comp (S_sw α).toEquiv.symm.injective
  let A_col0 : Cdx25B2RegularAnnulus Euc4 :=
    cdx25B2_postcomp_regular A_col_raw isOpen_univ hψsw_cd.contMDiff.contMDiffOn
      (fun z _ => by simpa [chartAt, Function.comp_def] using hψsw_bij z) hψsw_inj.injOn (subset_univ _)
  let b_eff : Bool := (flipW == b_pole)
  obtain ⟨A_col, hAcol_eq, hAcol_ann, hAcol_open⟩ := swP1MidJ_02D2_precomp_reflW A_col0 b_eff
  -- 6d. Build `A_unell_scaled`: `H_loc α (r_pole • fst (A_unell z), ρ_w • tgReflX2D (b_w_base == b_eff) (snd z))`:
  let D_un : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((r_pole • euc4FstCLM).prod ((ρ_w • tgReflX2D (b_w_base == b_eff)).comp euc4SndCLM))
  have hDun_apply : ∀ z : Euc4, D_un z =
      euc2ProdToEuc4 (r_pole • euc4FstCLM z, ρ_w • tgReflX2D (b_w_base == b_eff) (euc4SndCLM z)) := fun _ => rfl
  have hDun_bij : Function.Bijective D_un := by
    let D_inv : Euc4 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp ((r_pole⁻¹ • euc4FstCLM).prod ((ρ_w⁻¹ • tgReflX2D (b_w_base == b_eff)).comp euc4SndCLM))
    have hinj : Function.Injective D_un := Function.LeftInverse.injective (g := D_inv) fun x => by
      change euc2ProdToEuc4 (r_pole⁻¹ • euc4FstCLM (D_un x), ρ_w⁻¹ • tgReflX2D (b_w_base == b_eff) (euc4SndCLM (D_un x))) = x
      rw [hDun_apply, swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk, map_smul, tgReflX2D_invol,
        smul_smul, inv_mul_cancel₀ hrpole0.ne', one_smul, smul_smul, inv_mul_cancel₀ hρ0.ne', one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod x
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let A_un_dom : Cdx25B2RegularAnnulus Euc4 :=
    cdx25B2_postcomp_regular A_unell isOpen_univ D_un.contDiff.contMDiff.contMDiffOn
      (fun z _ => by simpa [chartAt, Function.comp_def, D_un.fderiv] using hDun_bij) hDun_bij.1.injOn (subset_univ _)
  have hAundom_sub : A_un_dom.F '' cdx25B_annulus ⊆ Metric.ball (0 : Euc4) r_inj := by
    rintro _ ⟨z, hz, rfl⟩; rw [mem_ball_zero_iff]
    change ‖D_un (A_unell.F z)‖ < r_inj; rw [hDun_apply]
    have h1 : ‖euc4FstCLM (A_unell.F z)‖ ≤ R_round := (hUn_bd z hz).2.2.1
    have h2 : ‖euc4SndCLM (A_unell.F z)‖ ≤ 1 := by
      change ‖(euc4ToEuc2Prod (A_unell.F z)).2‖ ≤ 1; rw [(hUn_bd z hz).2.2.2.2]; exact hz.2.2
    have hpr := swP1MidJ_02D2_norm_prod (r_pole • euc4FstCLM (A_unell.F z)) (ρ_w • tgReflX2D (b_w_base == b_eff) (euc4SndCLM (A_unell.F z)))
    rw [norm_smul, Real.norm_of_nonneg hrpole0.le, norm_smul, Real.norm_of_nonneg hρ0.le, tgReflX2D_norm] at hpr
    have h3 : r_unell < r_inj / 2 := hrunell_lt.trans_le (min_le_left _ _)
    have h4 : d_eff ≤ r_inj / 4 := min_le_right _ _
    dsimp only [r_unell] at h3; nlinarith only [hpr, h1, h2, h3, h4, hrpole0, hρ0, hρ_deff]
  let A_unell_sc : Cdx25B2RegularAnnulus Euc4 :=
    cdx25B2_postcomp_regular A_un_dom Metric.isOpen_ball (contMDiffOn_iff_contDiffOn.mpr hHα_cd)
      (fun z hz => by simpa [chartAt, Function.comp_def] using hH_bij α hα_inj z hz)
      (hH_inj α hα_inj) hAundom_sub
  -- 6e. Tail lower bound `(63.5/64) * r_pole < ‖v‖` on ALL of `A_unell_sc`:
  have hAunell_snd_gt : ∀ z ∈ cdx25B_annulus, (63.5 / 64 : ℝ) * r_pole < ‖(euc4ToEuc2Prod (A_unell_sc.F z)).2‖ :=
    fun z hz => by
      let y_u : Euc 2 := A_mat (euc4FstCLM (A_unell.F z))
      let w_u : Euc 2 := tgReflX2D b_eff (euc4SndCLM (A_unell.F z))
      have hy1 : 1 ≤ ‖y_u‖ := (hUn_bd z hz).1
      have hyR : ‖y_u‖ ≤ R_tail := by
        have h1 := (A_mat.le_opNorm (euc4FstCLM (A_unell.F z))).trans
          (mul_le_mul_of_nonneg_left (hUn_bd z hz).2.2.1 (norm_nonneg A_mat))
        exact h1.trans (by dsimp only [R_tail]; nlinarith [le_max_right (2 : ℝ) ((‖A_mat‖ + 1) * R_round + 2), hR1])
      have hw1 : ‖w_u‖ ≤ 1 := by
        dsimp only [w_u]; rw [tgReflX2D_norm]; change ‖(euc4ToEuc2Prod (A_unell.F z)).2‖ ≤ 1
        rw [(hUn_bd z hz).2.2.2.2]; exact hz.2.2
      have ht := (hTail y_u w_u hy1 hyR hw1).2
      have heq_snd : (euc4ToEuc2Prod (H_norm α (euc2ProdToEuc4 (r_pole • y_u, ρ_w • w_u)))).1 =
          (euc4ToEuc2Prod (A_unell_sc.F z)).2 := by
        dsimp only [H_norm]; rw [hSsw_to α hα_1, euc4ToEuc2Prod_euc2ProdToEuc4]
        change (euc4ToEuc2Prod (H_loc α (P_lin (euc2ProdToEuc4 (r_pole • y_u, ρ_w • w_u))))).2 = _
        have hPeq : P_lin (euc2ProdToEuc4 (r_pole • y_u, ρ_w • w_u)) = D_un (A_unell.F z) := by
          rw [hPlin_apply, hDun_apply, swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk, map_smul, map_smul]
          congr 1; ext1
          · exact congrArg (r_pole • ·) (eA.symm_apply_apply _)
          · dsimp only [w_u]; rw [swP1MidJ_02D2_refl_comp_eq]
        rw [hPeq]; rfl
      rwa [← heq_snd]
  -- 6f. Check `A_col '' cdx25B_annulus ⊆ U_inner` AND `Disjoint (A_col '' openAnnulus) (A_unell_sc '' annulus)`:
  have hAcol_props : ∀ z ∈ cdx25B_annulus,
      R_col ≤ ‖(euc4ToEuc2Prod (A_col.F z)).2‖ ∧ A_col.F z ∈ U_inner := fun z hz => by
    obtain ⟨z₀, hz₀, hEq⟩ := (hAcol_ann ▸ ⟨z, hz, rfl⟩ : A_col.F z ∈ A_col0.F '' cdx25B_annulus)
    rw [← hEq]
    obtain ⟨hlo, hhi, hbd2, _⟩ := hAc_bd z₀ hz₀
    have hfst_eq : (euc4ToEuc2Prod (A_col0.F z₀)).2 = (euc4ToEuc2Prod (A_col_raw.F z₀)).1 := by
      change (euc4ToEuc2Prod (ψ_sw (A_col_raw.F z₀))).2 = _
      rw [hψsw_eq, hSu_inv α hα_1, euc4ToEuc2Prod_euc2ProdToEuc4]
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    refine ⟨by rw [hfst_eq]; exact hlo, ?_⟩
    by_cases h6325 : ‖(euc4ToEuc2Prod (A_col_raw.F z₀)).1‖ ≤ (63.25 / 64 : ℝ) * r_pole
    · change ψ_sw (A_col_raw.F z₀) ∈ U_inner
      rw [hψsw_eq]
      have htg : tgSwap4D.toEquiv (A_col_raw.F z₀) =
          euc2ProdToEuc4 ((euc4ToEuc2Prod (A_col_raw.F z₀)).2, (euc4ToEuc2Prod (A_col_raw.F z₀)).1) := rfl
      rw [htg]
      exact hTube_mem _ _ (hbd2.trans_lt ((le_max_left _ _).trans_lt hρ_tube)) h6325
    · push Not at h6325
      -- If `‖(A_col_raw.F z₀).1‖ > (63.25/64)*r_pole`, then either `z₀ ∈ openAnnulus` (2nd branch) or `‖z₀.1‖ = 3/2` (`hAc_out`):
      by_cases h32 : ‖(euc4ToEuc2Prod z₀).1‖ < 3 / 2
      · rcases (hAc_bd z₀ hz₀).2.2.2 ⟨hz₀.1, h32, hz₀.2.2⟩ with hlt | ⟨y, w', hy, hw', hEqH⟩
        · linarith
        · have hψH : ψ_sw (A_col_raw.F z₀) = H_loc α (P_lin (euc2ProdToEuc4 (y, ρ_w • w'))) := by
            rw [hEqH]; dsimp only [ψ_sw, H_norm]; rw [(S_sw α).toEquiv.symm_apply_apply]
            change tgSwap4D.toEquiv (tgSwap4D.toEquiv _) = _
            change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 _)).2, (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1) = _
            rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact euc2ProdToEuc4_euc4ToEuc2Prod _
          change ψ_sw (A_col_raw.F z₀) ∈ U_inner; rw [hψH]
          refine ⟨P_lin (euc2ProdToEuc4 (y, ρ_w • w')), ⟨?_, ?_⟩, rfl⟩
          · rw [hPlin_apply, swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk]
            change ‖euc4FstCLM (euc2ProdToEuc4 _)‖ < r_unell; rw [swP1MidJ_02D2_fst_mk]
            by_contra hge; push Not at hge
            have hgt := hA_gt_of_ge hrpole0 (eA.symm y) (by dsimp only [r_unell] at hge; linarith)
            rw [heA_app] at hgt; linarith
          · rw [hPlin_apply, swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk]
            change ‖euc4SndCLM (euc2ProdToEuc4 _)‖ < d_eff
            rw [swP1MidJ_02D2_snd_mk, map_smul, norm_smul, Real.norm_of_nonneg hρ0.le, tgReflX2D_norm]
            nlinarith only [hw', hρ0, hρ_deff]
      · push Not at h32
        have hn32 : ‖(euc4ToEuc2Prod z₀).1‖ = 3 / 2 := le_antisymm hz₀.2.1 h32
        let θ₀ : Euc 2 := (2 / 3 : ℝ) • (euc4ToEuc2Prod z₀).1
        have hθ0 : ‖θ₀‖ = 1 := by
          dsimp only [θ₀]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), hn32]; norm_num
        let q₀ : attachingRegion :=
          ⟨(⟨θ₀, mem_closedBall_zero_iff.mpr hθ0.le⟩, ⟨(euc4ToEuc2Prod z₀).2, mem_closedBall_zero_iff.mpr hz₀.2.2⟩),
            mem_sphere_zero_iff_norm.mpr hθ0⟩
        have hz0_eq : z₀ = euc2ProdToEuc4 ((3 / 2 : ℝ) • q₀.1.1.1, q₀.1.2.1) := by
          change z₀ = euc2ProdToEuc4 ((3 / 2 : ℝ) • ((2 / 3 : ℝ) • (euc4ToEuc2Prod z₀).1), (euc4ToEuc2Prod z₀).2)
          rw [smul_smul, show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, one_smul]
          exact (euc2ProdToEuc4_euc4ToEuc2Prod z₀).symm
        have hEqH := hAc_out q₀; rw [← hz0_eq] at hEqH
        have hψH : ψ_sw (A_col_raw.F z₀) = H_loc α (P_lin (euc2ProdToEuc4 (r_pole • q₀.1.1.1, ρ_w • q₀.1.2.1))) := by
          rw [hEqH]; dsimp only [ψ_sw, H_norm]; rw [(S_sw α).toEquiv.symm_apply_apply]
          change tgSwap4D.toEquiv (tgSwap4D.toEquiv _) = _
          change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 _)).2, (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1) = _
          rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact euc2ProdToEuc4_euc4ToEuc2Prod _
        change ψ_sw (A_col_raw.F z₀) ∈ U_inner; rw [hψH]
        refine ⟨P_lin (euc2ProdToEuc4 (r_pole • q₀.1.1.1, ρ_w • q₀.1.2.1)), ⟨?_, ?_⟩, rfl⟩
        · rw [hPlin_apply, swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk]
          change ‖euc4FstCLM (euc2ProdToEuc4 _)‖ < r_unell; rw [swP1MidJ_02D2_fst_mk]
          by_contra hge; push Not at hge
          have hgt := hA_gt_of_ge hrpole0 (eA.symm (r_pole • q₀.1.1.1)) (by dsimp only [r_unell] at hge; linarith)
          rw [heA_app, norm_smul, Real.norm_of_nonneg hrpole0.le, mem_sphere_zero_iff_norm.mp q₀.2, mul_one] at hgt
          linarith
        · rw [hPlin_apply, swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk]
          change ‖euc4SndCLM (euc2ProdToEuc4 _)‖ < d_eff
          rw [swP1MidJ_02D2_snd_mk, map_smul, norm_smul, Real.norm_of_nonneg hρ0.le, tgReflX2D_norm]
          nlinarith only [mem_closedBall_zero_iff.mp q₀.1.2.2, hρ0, hρ_deff]
  have hCol_disj_Unell : Disjoint (A_col.F '' cdx25B_openAnnulus) (A_unell_sc.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro x hx_c ⟨z₂, hz₂, rfl⟩
    rw [hAcol_open] at hx_c; rcases hx_c with ⟨z₁, hz₁, hEq⟩
    have hz₁_a : z₁ ∈ cdx25B_annulus := ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩
    have hgt := hAunell_snd_gt z₂ hz₂
    have hfst_eq : (euc4ToEuc2Prod (A_col0.F z₁)).2 = (euc4ToEuc2Prod (A_col_raw.F z₁)).1 := by
      change (euc4ToEuc2Prod (ψ_sw (A_col_raw.F z₁))).2 = _
      rw [hψsw_eq, hSu_inv α hα_1, euc4ToEuc2Prod_euc2ProdToEuc4]
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rcases (hAc_bd z₁ hz₁_a).2.2.2 hz₁ with hlt | ⟨y, w', hy, hw', hEqH⟩
    · rw [← hEq, hfst_eq] at hgt; linarith
    · have hψH : A_col0.F z₁ = H_loc α (P_lin (euc2ProdToEuc4 (y, ρ_w • w'))) := by
        change ψ_sw (A_col_raw.F z₁) = _; rw [hEqH]; dsimp only [ψ_sw, H_norm]
        rw [(S_sw α).toEquiv.symm_apply_apply]
        change tgSwap4D.toEquiv (tgSwap4D.toEquiv _) = _
        change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 _)).2, (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1) = _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact euc2ProdToEuc4_euc4ToEuc2Prod _
      have hw1_mem : P_lin (euc2ProdToEuc4 (y, ρ_w • w')) ∈ Metric.ball (0 : Euc4) r_inj := by
        apply hOin_sub
        rw [hPlin_apply, swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk]
        refine ⟨?_, ?_⟩
        · change ‖euc4FstCLM (euc2ProdToEuc4 _)‖ < r_unell; rw [swP1MidJ_02D2_fst_mk]
          by_contra hge; push Not at hge
          have hgt' := hA_gt_of_ge hrpole0 (eA.symm y) (by dsimp only [r_unell] at hge; linarith)
          rw [heA_app] at hgt'; linarith
        · change ‖euc4SndCLM (euc2ProdToEuc4 _)‖ < d_eff
          rw [swP1MidJ_02D2_snd_mk, map_smul, norm_smul, Real.norm_of_nonneg hρ0.le, tgReflX2D_norm]
          nlinarith only [hw', hρ0, hρ_deff]
      have hw2_mem : D_un (A_unell.F z₂) ∈ Metric.ball (0 : Euc4) r_inj := hAundom_sub ⟨z₂, hz₂, rfl⟩
      have harg := hH_inj α hα_inj hw1_mem hw2_mem (hψH.symm.trans hEq)
      have hfst_arg := congrArg euc4FstCLM harg
      rw [hPlin_apply, hDun_apply, swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_fst_mk] at hfst_arg
      have hAeq := congrArg A_mat hfst_arg
      rw [heA_app, map_smul] at hAeq
      have h1 : r_pole ≤ ‖y‖ := by
        rw [hAeq, norm_smul, Real.norm_of_nonneg hrpole0.le]
        have := (hUn_bd z₂ hz₂).1; nlinarith only [this, hrpole0]
      linarith
  -- 6g. Build `A_vert`, `A_shear`, `A_climb` from `02D1` and join all 5 segments via `cdx25B2_join_annuli`:
  obtain ⟨A_vert, hAv_in, hAv_out, hAv_bd⟩ := swP1MidJ_02D1_vert_rot_annulus hRin0 hR_is hρ0 flipW b_pole
  have hφα_cd : ContDiff ℝ ∞ (φ_cut α) := hφα_cd_all α hα_1
  obtain ⟨A_shear, A_climb, hAs_in, hAs_out, hAs_bd, hAcl_in, hAcl_out, hAcl_bd⟩ :=
    swP1MidJ_02D1_shared_shear_and_climb_annuli hφα_cd (S_u α) (hSu_inv α hα_1)
      (hRin0.trans hR_is) hR_sm hR_mc hρ0 b_eff
  have hR0_lt : R_sync < R_sync + (R_mid - R_sync) / 4 := by linarith
  have hR0_mid : R_sync + (R_mid - R_sync) / 4 < R_mid := by linarith
  have hR1_mid : R_sync + 3 * (R_mid - R_sync) / 4 < R_mid := by linarith
  have hσ_eq0 : ∀ s : ℝ, 0 ≤ s → s ≤ R_sync + (R_mid - R_sync) / 4 →
      swP1MidJ_02D1_shearBump R_sync R_mid s = 0 := fun s hs0 hsle => by
    unfold swP1MidJ_02D1_shearBump
    have hR0p : 0 < R_sync + (R_mid - R_sync) / 4 := by linarith
    have hR01 : (R_sync + (R_mid - R_sync) / 4) ^ 2 < (R_sync + 3 * (R_mid - R_sync) / 4) ^ 2 := by
      nlinarith only [hRin0, hR_is, hR_sm]
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by nlinarith only [hs0, hsle, hR0p]) (by linarith))
  have hσ_eq1 : ∀ s : ℝ, R_sync + 3 * (R_mid - R_sync) / 4 ≤ s →
      swP1MidJ_02D1_shearBump R_sync R_mid s = 1 := fun s hsge => by
    unfold swP1MidJ_02D1_shearBump
    have hR1p : 0 < R_sync + 3 * (R_mid - R_sync) / 4 := by linarith
    have hR01 : (R_sync + (R_mid - R_sync) / 4) ^ 2 < (R_sync + 3 * (R_mid - R_sync) / 4) ^ 2 := by
      nlinarith only [hRin0, hR_is, hR_sm]
    exact Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr
      (by nlinarith only [hsge, hR1p]))
  -- Join 1: `A_12 := A_vert → A_shear` inside `V_vs`:
  let V_vs : Set Euc4 := {z : Euc4 | ‖euc4FstCLM z‖ < 2 * ρ_w ∧ R_in < ‖euc4SndCLM z‖ ∧
    ‖euc4SndCLM z‖ < R_sync + (R_mid - R_sync) / 4}
  have hVvs_open : IsOpen V_vs :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hSeam12 : ∀ q : attachingRegion,
      A_vert.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A_shear.F (handleToEuc4 q.1) := fun q => by
    rw [hAv_out q, hAs_in q]
  have hDisj12 : Disjoint (A_vert.F '' cdx25B_openAnnulus) (A_shear.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have h1 := (hAv_bd z₁ ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩).2.2.1 hz₁
    have h2 := (hAs_bd z₂ hz₂).1; rw [hEq] at h2; linarith
  have hRoom12 : ∀ q : attachingRegion, A_shear.F (handleToEuc4 q.1) ∈ V_vs := fun q => by
    rw [hAs_in q]; refine ⟨?_, ?_, ?_⟩
    · rw [swP1MidJ_02D2_fst_mk, norm_smul, Real.norm_of_nonneg hρ0.le, tgReflX2D_norm]
      nlinarith only [mem_closedBall_zero_iff.mp q.1.2.2, hρ0]
    · rw [swP1MidJ_02D2_snd_mk, norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp q.2, mul_one]
      exact hR_is
    · rw [swP1MidJ_02D2_snd_mk, norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp q.2, mul_one]
      exact hR0_lt
  obtain ⟨A_12, hA12_in, hA12_out, hA12_ann, hA12_open⟩ :=
    cdx25B2_join_annuli A_vert A_shear hVvs_open hSeam12 hDisj12 hRoom12
  have hA12_bd : ∀ z ∈ cdx25B_annulus,
      R_in ≤ ‖(euc4ToEuc2Prod (A_12.F z)).2‖ ∧ ‖(euc4ToEuc2Prod (A_12.F z)).2‖ ≤ R_mid ∧
      ‖(euc4ToEuc2Prod (A_12.F z)).1 -
        swP1MidJ_02D1_shearBump R_sync R_mid ‖(euc4ToEuc2Prod (A_12.F z)).2‖ •
          φ_cut α (euc4SndCLM (A_12.F z))‖ ≤ 2 * ρ_w := fun z hz => by
    rcases hA12_ann ⟨z, hz, rfl⟩ with (⟨w, hw, hEq⟩ | hV) | ⟨w, hw, hEq⟩
    · rw [← hEq]; obtain ⟨h1, h2, _, _, h3⟩ := hAv_bd w hw
      rw [hσ_eq0 _ (norm_nonneg _) (h2.trans hR0_lt.le), zero_smul, sub_zero]
      exact ⟨h1, h2.trans hR_sm.le, by linarith⟩
    · rw [hσ_eq0 ‖(euc4ToEuc2Prod (A_12.F z)).2‖ (norm_nonneg _) hV.2.2.le, zero_smul, sub_zero]
      exact ⟨hV.2.1.le, hV.2.2.le.trans hR0_mid.le, hV.1.le⟩
    · rw [← hEq]; obtain ⟨h1, h2, _, _, h3⟩ := hAs_bd w hw
      exact ⟨hR_is.le.trans h1, h2, by linarith⟩
  have hA12_open_lt : ∀ z ∈ cdx25B_openAnnulus, ‖(euc4ToEuc2Prod (A_12.F z)).2‖ < R_mid := fun z hz => by
    rcases hA12_open ⟨z, hz, rfl⟩ with (⟨w, hw, hEq⟩ | hV) | ⟨w, hw, hEq⟩
    · rw [← hEq]; exact (hAv_bd w hw).2.1.trans_lt hR_sm
    · exact hV.2.2.trans hR0_mid
    · rw [← hEq]; exact (hAs_bd w ⟨hw.1, hw.2.1.le, hw.2.2⟩).2.2.1 hw
  -- Join 2: `A_34 := A_climb → A_col` inside `V_cc`:
  let V_cc : Set Euc4 := U_inner ∩ {z : Euc4 | R_mid < ‖euc4SndCLM z‖ ∧ ‖euc4SndCLM z‖ < (63.5 / 64 : ℝ) * r_pole}
  have hVcc_open : IsOpen V_cc := hUin_open.inter
    ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hAcol_in_eq : ∀ q : attachingRegion,
      A_col.F (handleToEuc4 q.1) =
        (S_u α).toEquiv.symm (euc2ProdToEuc4 (ρ_w • tgReflX2D b_eff q.1.2.1, R_col • q.1.1.1)) := fun q => by
    rw [hAcol_eq]; change ψ_sw (A_col_raw.F (euc2ProdToEuc4 (euc4FstCLM (handleToEuc4 q.1), tgReflX2D b_eff (euc4SndCLM (handleToEuc4 q.1))))) = _
    let q' : attachingRegion :=
      ⟨(q.1.1, ⟨tgReflX2D b_eff q.1.2.1, mem_closedBall_zero_iff.mpr (by rw [tgReflX2D_norm]; exact mem_closedBall_zero_iff.mp q.1.2.2)⟩), q.2⟩
    have hq'_eq : euc2ProdToEuc4 (euc4FstCLM (handleToEuc4 q.1), tgReflX2D b_eff (euc4SndCLM (handleToEuc4 q.1))) = handleToEuc4 q'.1 := by
      unfold handleToEuc4; rw [swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk]
    rw [hq'_eq, hAc_in q', hψsw_eq]
    change (S_u α).toEquiv.symm (euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 _)).2, (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1)) = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hSeam34 : ∀ q : attachingRegion,
      A_climb.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A_col.F (handleToEuc4 q.1) := fun q => by
    rw [hAcl_out q, hAcol_in_eq q]
  have hDisj34 : Disjoint (A_climb.F '' cdx25B_openAnnulus) (A_col.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have h1 := (hAcl_bd z₁ ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩).2.2.1 hz₁
    have h2 := (hAcol_props z₂ hz₂).1; rw [hEq] at h2; linarith
  have hRoom34 : ∀ q : attachingRegion, A_col.F (handleToEuc4 q.1) ∈ V_cc := fun q => by
    have hq_ann : handleToEuc4 q.1 ∈ cdx25B_annulus := by
      simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q
    refine ⟨(hAcol_props _ hq_ann).2, ?_, ?_⟩
    · rw [hAcol_in_eq q, hSu_inv α hα_1, swP1MidJ_02D2_snd_mk, swP1MidJ_02D2_snd_mk,
        norm_smul, Real.norm_of_nonneg (by positivity), mem_sphere_zero_iff_norm.mp q.2, mul_one]; exact hR_mc
    · rw [hAcol_in_eq q, hSu_inv α hα_1, swP1MidJ_02D2_snd_mk, swP1MidJ_02D2_snd_mk,
        norm_smul, Real.norm_of_nonneg (by positivity), mem_sphere_zero_iff_norm.mp q.2, mul_one]
      dsimp only [R_col]; linarith
  obtain ⟨A_34, hA34_in, hA34_out, hA34_ann, hA34_open⟩ :=
    cdx25B2_join_annuli A_climb A_col hVcc_open hSeam34 hDisj34 hRoom34
  have hAcl_Uin : ∀ z ∈ cdx25B_annulus, A_climb.F z ∈ U_inner := fun z hz => by
    obtain ⟨_, h2, _, _, h3⟩ := hAcl_bd z hz
    have hEq : A_climb.F z = (S_u α).toEquiv.symm (euc2ProdToEuc4
        ((euc4ToEuc2Prod ((S_u α).toEquiv (A_climb.F z))).1, (euc4ToEuc2Prod (A_climb.F z)).2)) := by
      have h1 : (S_u α).toEquiv (A_climb.F z) = euc2ProdToEuc4
          ((euc4ToEuc2Prod ((S_u α).toEquiv (A_climb.F z))).1, (euc4ToEuc2Prod (A_climb.F z)).2) := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod ((S_u α).toEquiv (A_climb.F z))]
        congr 1; ext1; · rfl
        · change euc4SndCLM ((S_u α).toEquiv (A_climb.F z)) = _
          rw [hSu_to α hα_1, swP1MidJ_02D2_snd_mk]; rfl
      exact ((S_u α).toEquiv.symm_apply_eq.mpr h1.symm).symm
    rw [hEq]
    exact hTube_mem _ _ (by linarith [(le_max_right (C_bd * ρ_w) (2 * ρ_w)).trans_lt hρ_tube])
      (h2.trans (by dsimp only [R_col]; linarith))
  have hA34_props : ∀ z ∈ cdx25B_annulus, R_mid ≤ ‖(euc4ToEuc2Prod (A_34.F z)).2‖ ∧ A_34.F z ∈ U_inner := fun z hz => by
    rcases hA34_ann ⟨z, hz, rfl⟩ with (⟨w, hw, hEq⟩ | hV) | ⟨w, hw, hEq⟩
    · rw [← hEq]; exact ⟨(hAcl_bd w hw).1, hAcl_Uin w hw⟩
    · exact ⟨hV.2.1.le, hV.1⟩
    · rw [← hEq]; exact ⟨hR_mc.le.trans (hAcol_props w hw).1, (hAcol_props w hw).2⟩
  have hDisj34_5 : Disjoint (A_34.F '' cdx25B_openAnnulus) (A_unell_sc.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro x hx ⟨z₂, hz₂, rfl⟩
    have hgt := hAunell_snd_gt z₂ hz₂
    rcases hA34_open hx with (⟨w, hw, hEq⟩ | hV) | hx_col
    · have h2 := (hAcl_bd w hw).2.1; rw [hEq] at h2; dsimp only [R_col] at h2; linarith
    · exact absurd hV.2.2 (not_lt.mpr hgt.le)
    · exact Set.disjoint_left.mp hCol_disj_Unell hx_col ⟨z₂, hz₂, rfl⟩
  -- Join 3: `A_345 := A_34 → A_unell_sc` inside `V_cu := U_inner ∩ {R_mid < ‖v‖}`:
  let V_cu : Set Euc4 := U_inner ∩ {z : Euc4 | R_mid < ‖euc4SndCLM z‖}
  have hVcu_open : IsOpen V_cu := hUin_open.inter (isOpen_lt continuous_const euc4SndCLM.continuous.norm)
  have hSeam345 : ∀ q : attachingRegion,
      A_34.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A_unell_sc.F (handleToEuc4 q.1) := fun q => by
    rw [hA34_out q, hAcol_eq]
    change ψ_sw (A_col_raw.F (euc2ProdToEuc4 (euc4FstCLM _, tgReflX2D b_eff (euc4SndCLM _)))) = H_loc α (D_un (A_unell.F (handleToEuc4 q.1)))
    let q' : attachingRegion :=
      ⟨(q.1.1, ⟨tgReflX2D b_eff q.1.2.1, mem_closedBall_zero_iff.mpr (by rw [tgReflX2D_norm]; exact mem_closedBall_zero_iff.mp q.1.2.2)⟩), q.2⟩
    have hq'_eq : euc2ProdToEuc4 (euc4FstCLM (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)),
        tgReflX2D b_eff (euc4SndCLM (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)))) =
        euc2ProdToEuc4 ((3 / 2 : ℝ) • q'.1.1.1, q'.1.2.1) := by
      rw [swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk]
    rw [hq'_eq, hAc_out q']
    have hψH : ψ_sw (H_norm α (euc2ProdToEuc4 (r_pole • q'.1.1.1, ρ_w • q'.1.2.1))) =
        H_loc α (P_lin (euc2ProdToEuc4 (r_pole • q'.1.1.1, ρ_w • q'.1.2.1))) := by
      dsimp only [ψ_sw, H_norm]; rw [(S_sw α).toEquiv.symm_apply_apply]
      change tgSwap4D.toEquiv (tgSwap4D.toEquiv _) = _
      change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 _)).2, (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1) = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact euc2ProdToEuc4_euc4ToEuc2Prod _
    rw [hψH]; congr 1
    rw [hPlin_apply, hDun_apply, swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk, map_smul, map_smul]
    congr 1; ext1
    · have h1 := (hUn_in q).1
      have h2 := congrArg eA.symm h1; rw [heA_symm] at h2
      exact congrArg (r_pole • ·) h2.symm
    · rw [(hUn_in q).2]; exact congrArg (ρ_w • ·) (swP1MidJ_02D2_refl_comp_eq b_w_base b_eff q.1.2.1)
  have hRoom345 : ∀ q : attachingRegion, A_unell_sc.F (handleToEuc4 q.1) ∈ V_cu := fun q => by
    rw [← hSeam345 q]
    have h32 : euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1) ∈ cdx25B_annulus :=
      cdx25B2_param_mem (by norm_num) le_rfl q
    have h1 := (hA34_props _ h32).2
    have h2 : R_mid < ‖euc4SndCLM (A_unell_sc.F (handleToEuc4 q.1))‖ := by
      have hq1 : handleToEuc4 q.1 ∈ cdx25B_annulus := by
        simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q
      have hgt : (63.5 / 64 : ℝ) * r_pole < ‖euc4SndCLM (A_unell_sc.F (handleToEuc4 q.1))‖ := hAunell_snd_gt _ hq1
      dsimp only [R_col] at hR_mc; linarith
    exact ⟨h1, by rw [hSeam345 q]; exact h2⟩
  obtain ⟨A_345, hA345_in, hA345_out, hA345_ann, hA345_open⟩ :=
    cdx25B2_join_annuli A_34 A_unell_sc hVcu_open hSeam345 hDisj34_5 hRoom345
  have hA345_snd : ∀ z ∈ cdx25B_annulus, R_mid ≤ ‖(euc4ToEuc2Prod (A_345.F z)).2‖ := fun z hz => by
    rcases hA345_ann ⟨z, hz, rfl⟩ with (⟨w, hw, hEq⟩ | hV) | ⟨w, hw, hEq⟩
    · rw [← hEq]; exact (hA34_props w hw).1
    · exact hV.2.le
    · rw [← hEq]; have hgt := hAunell_snd_gt w hw; dsimp only [R_col] at hR_mc; linarith
  have hA345_closed_box : ∀ z ∈ cdx25B_annulus,
      ∃ w ∈ Metric.ball (0 : Euc4) r_inj, ‖(euc4ToEuc2Prod w).1‖ ≤ r_unell ∧
        ‖(euc4ToEuc2Prod w).2‖ ≤ d_ref ∧ A_345.F z = H_loc α w := fun z hz => by
    rcases hA345_ann ⟨z, hz, rfl⟩ with (⟨u, hu, hEq⟩ | hV) | ⟨u, hu, hEq⟩
    · rcases (hA34_props u hu).2 with ⟨w, hw, hEw⟩
      exact ⟨w, hOin_sub hw, hw.1.le, hw.2.le.trans (min_le_left _ _), hEq.symm.trans hEw.symm⟩
    · rcases hV.1 with ⟨w, hw, hEw⟩
      exact ⟨w, hOin_sub hw, hw.1.le, hw.2.le.trans (min_le_left _ _), hEw.symm⟩
    · refine ⟨D_un (A_unell.F u), hAundom_sub ⟨u, hu, rfl⟩, ?_, ?_, hEq.symm⟩
      · rw [hDun_apply, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hrpole0.le]
        have h1 : ‖euc4FstCLM (A_unell.F u)‖ ≤ R_round := (hUn_bd u hu).2.2.1
        dsimp only [r_unell]; nlinarith only [h1, hrpole0]
      · rw [hDun_apply, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hρ0.le, tgReflX2D_norm]
        have h2 : ‖euc4SndCLM (A_unell.F u)‖ ≤ 1 := by change ‖(euc4ToEuc2Prod (A_unell.F u)).2‖ ≤ 1; rw [(hUn_bd u hu).2.2.2.2]; exact hu.2.2
        have hde : d_eff ≤ d_ref := min_le_left _ _; nlinarith only [h2, hρ0, hρ_deff, hde]
  have hA345_open_Uin : ∀ z ∈ cdx25B_openAnnulus, A_345.F z ∈ U_inner := fun z hz => by
    rcases hA345_open ⟨z, hz, rfl⟩ with (⟨u, hu, hEq⟩ | hV) | ⟨u, hu, hEq⟩
    · rw [← hEq]; exact (hA34_props u hu).2
    · exact hV.1
    · rw [← hEq]; refine ⟨D_un (A_unell.F u), ⟨?_, ?_⟩, rfl⟩
      · rw [hDun_apply, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hrpole0.le]
        have h1 : ‖euc4FstCLM (A_unell.F u)‖ < R_round := (hUn_bd u ⟨hu.1, hu.2.1.le, hu.2.2⟩).2.2.2.1 hu
        dsimp only [r_unell]; nlinarith only [h1, hrpole0]
      · rw [hDun_apply, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hρ0.le, tgReflX2D_norm]
        have h2 : ‖euc4SndCLM (A_unell.F u)‖ ≤ 1 := by
          change ‖(euc4ToEuc2Prod (A_unell.F u)).2‖ ≤ 1; rw [(hUn_bd u ⟨hu.1, hu.2.1.le, hu.2.2⟩).2.2.2.2]; exact hu.2.2
        nlinarith only [h2, hρ0, hρ_deff]
  -- Join 4: `A_euc := A_12 → A_345` inside `V_sm`:
  let V_sm : Set Euc4 := {z : Euc4 | ‖euc4FstCLM z - φ_cut α (euc4SndCLM z)‖ < 2 * ρ_w ∧
    R_sync + 3 * (R_mid - R_sync) / 4 < ‖euc4SndCLM z‖ ∧ ‖euc4SndCLM z‖ < R_col}
  have hVsm_open : IsOpen V_sm :=
    (isOpen_lt (euc4FstCLM.continuous.sub (hφα_cd.continuous.comp euc4SndCLM.continuous)).norm continuous_const).inter
      ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hVsm_Uin : V_sm ⊆ U_inner := fun z hz => by
    have hEq : z = (S_u α).toEquiv.symm (euc2ProdToEuc4 (euc4FstCLM z - φ_cut α (euc4SndCLM z), euc4SndCLM z)) := by
      rw [hSu_inv α hα_1, swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk, sub_add_cancel]
      exact (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
    rw [hEq]
    exact hTube_mem _ _ (hz.1.trans ((le_max_right _ _).trans_lt hρ_tube))
      (hz.2.2.le.trans (by dsimp only [R_col]; linarith))
  have hSeam_all : ∀ q : attachingRegion,
      A_12.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A_345.F (handleToEuc4 q.1) := fun q => by
    rw [hA12_out q, hAs_out q, hA345_in q, hA34_in q, hAcl_in q]
  have hDisj_all : Disjoint (A_12.F '' cdx25B_openAnnulus) (A_345.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have h1 := hA12_open_lt z₁ hz₁; have h2 := hA345_snd z₂ hz₂; rw [hEq] at h2; linarith
  have hRoom_all : ∀ q : attachingRegion, A_345.F (handleToEuc4 q.1) ∈ V_sm := fun q => by
    rw [hA345_in q, hA34_in q, hAcl_in q, hSu_inv α hα_1]
    refine ⟨?_, ?_, ?_⟩
    · rw [swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk, swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk, add_sub_cancel_right,
        norm_smul, Real.norm_of_nonneg hρ0.le, tgReflX2D_norm]
      nlinarith only [mem_closedBall_zero_iff.mp q.1.2.2, hρ0]
    · rw [swP1MidJ_02D2_snd_mk, swP1MidJ_02D2_snd_mk, norm_smul, Real.norm_of_nonneg (by linarith),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]; exact hR1_mid
    · rw [swP1MidJ_02D2_snd_mk, swP1MidJ_02D2_snd_mk, norm_smul, Real.norm_of_nonneg (by linarith),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]; exact hR_mc
  obtain ⟨A_euc, hAeuc_in, hAeuc_out, hAeuc_ann, hAeuc_open⟩ :=
    cdx25B2_join_annuli A_12 A_345 hVsm_open hSeam_all hDisj_all hRoom_all
  refine ⟨A_euc, ?_, ?_, ?_, ?_⟩
  · intro q; rw [hAeuc_in q, hA12_in q, hAv_in q]
  · intro q; rw [hAeuc_out q, hA345_out q]
    change H_loc α (D_un (A_unell.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)))) = _
    rw [hUn_out q, hDun_apply, swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk, smul_smul, mul_comm]
  · intro z hz
    rcases hAeuc_ann ⟨z, hz, rfl⟩ with (⟨u, hu, hEq⟩ | hV) | ⟨u, hu, hEq⟩
    · rw [← hEq]; obtain ⟨h1, h2, h3⟩ := hA12_bd u hu; exact ⟨h1, Or.inl ⟨h2, h3⟩⟩
    · have hVsnd : R_sync + 3 * (R_mid - R_sync) / 4 < ‖(euc4ToEuc2Prod (A_euc.F z)).2‖ := hV.2.1
      refine ⟨by linarith, ?_⟩
      by_cases hle : ‖(euc4ToEuc2Prod (A_euc.F z)).2‖ ≤ R_mid
      · left; refine ⟨hle, ?_⟩
        rw [hσ_eq1 ‖(euc4ToEuc2Prod (A_euc.F z)).2‖ hVsnd.le, one_smul]; exact hV.1.le
      · right; push Not at hle
        rcases hVsm_Uin hV with ⟨w, hw, hEw⟩
        exact ⟨hle.le, w, hOin_sub hw, hw.1.le, hw.2.le.trans (min_le_left _ _), hEw.symm⟩
    · rw [← hEq]; exact ⟨by linarith [hA345_snd u hu], Or.inr ⟨hA345_snd u hu, hA345_closed_box u hu⟩⟩
  · intro z hz
    rcases hAeuc_open ⟨z, hz, rfl⟩ with (⟨u, hu, hEq⟩ | hV) | ⟨u, hu, hEq⟩
    · rw [← hEq]; obtain ⟨_, h2, h3⟩ := hA12_bd u hu; exact Or.inl ⟨h2, h3⟩
    · have hVsnd : R_sync + 3 * (R_mid - R_sync) / 4 < ‖(euc4ToEuc2Prod (A_euc.F z)).2‖ := hV.2.1
      by_cases hle : ‖(euc4ToEuc2Prod (A_euc.F z)).2‖ ≤ R_mid
      · left; refine ⟨hle, ?_⟩
        rw [hσ_eq1 ‖(euc4ToEuc2Prod (A_euc.F z)).2‖ hVsnd.le, one_smul]; exact hV.1.le
      · right; push Not at hle
        rcases hVsm_Uin hV with ⟨w, hw, hEw⟩
        exact ⟨hle.le, w, hOin_sub hw, hw.1, hw.2.trans_le (min_le_left _ _), hEw.symm⟩
    · rw [← hEq]; rcases hA345_open_Uin u hu with ⟨w, hw, hEw⟩
      exact Or.inr ⟨hA345_snd u ⟨hu.1, hu.2.1.le, hu.2.2⟩, w, hOin_sub hw, hw.1, hw.2.trans_le (min_le_left _ _), hEw.symm⟩

end SwP1MidJ02D2

#print axioms swP1MidJ_02D2_shear_lip_and_alpha_lip
#print axioms swP1MidJ_02D2_param_full_euc_poleToUnell

end Poincare4DModern.Core
