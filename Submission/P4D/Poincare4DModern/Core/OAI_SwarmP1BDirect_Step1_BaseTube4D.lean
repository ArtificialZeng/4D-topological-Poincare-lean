import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusNeckGlue4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusNeckDisj4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18PushDownAndTube4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_BaseTubePrep4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_SymPushOff_HitPrep4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (Part 4d): Unified Matched Base-Tubing Engine
(`OAI_SwarmP1BDirect_Step1_BaseTube4D`)

Provides the single unified multi-crossing matched base-tubing theorem
`step1_handle_build_matched_necks` on a surface stage `S_B`, connecting `m` transverse cap
crossings `(C_fam (own k), x_s k, u_s k)` to `m` pairwise-disjoint embedded meridian discs
`(D_e k, 0, u_e k)` inside `S_B.baseMap '' (strictRootPuncturedBase g × OpenD2)` via
`step1_exists_disjoint_2d_strips_puncturedBase`, `exists_local_pullback_germ_transverse`, and
`exists_matched_tubeNeck4D_disj`, with complete pairwise disjointness and start/end sheet clearance.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

section BaseTubeHelpers

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Compactness thinning helper: if a continuous map `F : StandardHandle → M` avoids a closed set `A`
on the `v = 0` slice of a compact set `P ⊆ StandardHandle`, then it avoids `A` on `P ∩ {‖v‖ ≤ ρ₀}`
for some `ρ₀ ∈ (0, 1]`. -/
lemma step1_exists_normal_thin_avoid_closed
    {P : Set StandardHandle} {F : StandardHandle → M} {A : Set M}
    (hP_cpt : IsCompact P) (hF_cont : Continuous F) (hA_cl : IsClosed A)
    (hCore : ∀ p ∈ P, (p.2 : Euc2) = 0 → F p ∉ A) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ ∀ p ∈ P, ‖(p.2 : Euc2)‖ ≤ ρ₀ → F p ∉ A := by
  let K₀ : Set StandardHandle := P ∩ F ⁻¹' A
  have hK₀_cpt : IsCompact K₀ := hP_cpt.inter_right (hA_cl.preimage hF_cont)
  by_cases hE : K₀ = ∅
  · refine ⟨1, zero_lt_one, le_rfl, fun p hp _ hA => ?_⟩
    exact (Set.ext_iff.mp hE p).mp ⟨hp, hA⟩
  · obtain ⟨p₀, hp₀, hmin⟩ := hK₀_cpt.exists_isMinOn (Set.nonempty_iff_ne_empty.mpr hE)
      (continuous_subtype_val.comp continuous_snd).norm.continuousOn
    have hp₀_pos : 0 < ‖(p₀.2 : Euc2)‖ := norm_pos_iff.mpr fun h0 => hCore p₀ hp₀.1 h0 hp₀.2
    refine ⟨min (‖(p₀.2 : Euc2)‖ / 2) 1, lt_min (half_pos hp₀_pos) zero_lt_one, min_le_right _ _,
      fun p hp hle hA => ?_⟩
    have hge : ‖(p₀.2 : Euc2)‖ ≤ ‖(p.2 : Euc2)‖ := hmin ⟨hp, hA⟩
    linarith [min_le_left (‖(p₀.2 : Euc2)‖ / 2) (1 : ℝ)]

/-- Compactness box-shrinking helper around the unit segment `{0} × [0, 1] × {0} ⊆ Euc4`:
if an open set `U ⊆ Euc4` contains `{euc2ProdToEuc4 (0, ![t, 0]) | t ∈ [0, 1]}`, then it contains
`{z | ‖y‖ ≤ δ ∧ s 0 ∈ [-δ, 1 + δ] ∧ |s 1| ≤ δ}` for some `δ > 0`. -/
lemma step1_exists_tubeBox_subset_open
    {U : Set Euc4} (hU_open : IsOpen U)
    (hSeg : ∀ t ∈ Set.Icc (0 : ℝ) 1, euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0]) ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ δ →
        (euc4ToEuc2Prod z).2 0 ∈ Set.Icc (-δ) (1 + δ) →
        |(euc4ToEuc2Prod z).2 1| ≤ δ → z ∈ U := by
  let Seg : Set Euc4 := (fun t : ℝ => euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])) '' Set.Icc (0 : ℝ) 1
  have hSeg_cont : Continuous (fun t : ℝ => euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])) := by
    refine euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk ?_)
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i => by fin_cases i; exact continuous_id; exact continuous_const)
  have hSeg_cpt : IsCompact Seg := isCompact_Icc.image hSeg_cont
  have hSeg_sub : Seg ⊆ U := by rintro _ ⟨t, ht, rfl⟩; exact hSeg t ht
  obtain ⟨η, hη_pos, hη_sub⟩ := hSeg_cpt.exists_thickening_subset_open hU_open hSeg_sub
  refine ⟨η / 4, by positivity, fun z hy hs0 hs1 => hη_sub (Metric.mem_thickening_iff.mpr ?_)⟩
  let t : ℝ := max 0 (min 1 ((euc4ToEuc2Prod z).2 0))
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  refine ⟨euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0]), ⟨t, ht, rfl⟩, ?_⟩
  have hts : |(euc4ToEuc2Prod z).2 0 - t| ≤ η / 4 := by
    have hlo : -(η / 4) ≤ (euc4ToEuc2Prod z).2 0 := hs0.1
    have hhi : (euc4ToEuc2Prod z).2 0 ≤ 1 + η / 4 := hs0.2
    dsimp only [t]
    rcases le_total ((euc4ToEuc2Prod z).2 0) 0 with h0 | h0
    · rw [min_eq_right (by linarith), max_eq_left h0, sub_zero, abs_of_nonpos h0]; linarith
    · rcases le_total ((euc4ToEuc2Prod z).2 0) 1 with h1 | h1
      · rw [min_eq_right h1, max_eq_right h0, sub_self, abs_zero]; positivity
      · rw [min_eq_left h1, max_eq_right zero_le_one, abs_of_nonneg (by linarith)]; linarith
  rw [dist_eq_norm]
  have hsq : ‖z - euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])‖ ^ 2 < η ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    have hy_sq : (z 0) ^ 2 + (z 1) ^ 2 ≤ (η / 4) ^ 2 := by
      have h1 : ‖(euc4ToEuc2Prod z).1‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
        rw [euc2_norm_sq_expand]; simp [euc4ToEuc2Prod, mkEuc2]
      nlinarith [norm_nonneg (euc4ToEuc2Prod z).1]
    simp only [PiLp.sub_apply, euc2ProdToEuc4, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3,
      PiLp.zero_apply, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    have h2 : (z 2 - t) ^ 2 ≤ (η / 4) ^ 2 := by
      have h2' : |z 2 - t| ≤ η / 4 := by simpa [euc4ToEuc2Prod, mkEuc2] using hts
      nlinarith [(abs_le.mp h2').1, (abs_le.mp h2').2]
    have h3 : (z 3) ^ 2 ≤ (η / 4) ^ 2 := by
      have h3' : |z 3| ≤ η / 4 := by simpa [euc4ToEuc2Prod, mkEuc2] using hs1
      nlinarith [(abs_le.mp h3').1, (abs_le.mp h3').2]
    nlinarith
  nlinarith [norm_nonneg (z - euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0]))]

/-- Rescaling the normal `v`-coordinate of a local pullback germ `H` by `ρ_th ∈ (0, 1]` preserves
ALL germ hypotheses of `exists_matched_tubeNeck4D_disj` on the EXACT same `ball 0 r_H`! -/
private lemma step1_germ_scaleV
    {H : Euc4 → Euc4} {r_H ρ_th : ℝ} (hrH : 0 < r_H) (hρ0 : 0 < ρ_th) (hρ1 : ρ_th ≤ 1)
    (hH_cd : ContDiffOn ℝ ∞ H (Metric.ball (0 : Euc4) r_H)) (hH0 : H 0 = 0)
    (hH_bij : Function.Bijective (fderiv ℝ H 0))
    (hA_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))))
    (hH_axis : ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H →
      (euc4ToEuc2Prod (H (euc2ProdToEuc4 (u, 0)))).1 ≠ 0) :
    let L_v : Euc4 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (ρ_th • euc4SndCLM))
    let H' : Euc4 → Euc4 := fun w => H (L_v w)
    (∀ w ∈ Metric.ball (0 : Euc4) r_H, L_v w ∈ Metric.ball (0 : Euc4) r_H) ∧
    ContDiffOn ℝ ∞ H' (Metric.ball (0 : Euc4) r_H) ∧
    H' 0 = 0 ∧
    Function.Bijective (fderiv ℝ H' 0) ∧
    Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H' 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))) ∧
    (∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H →
      (euc4ToEuc2Prod (H' (euc2ProdToEuc4 (u, 0)))).1 ≠ 0) := by
  intro L_v H'
  have hLv_apply : ∀ u v : Euc2, L_v (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, ρ_th • v) := fun u v => by
    change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).1,
      ρ_th • (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).2) = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hLv_norm : ∀ w : Euc4, ‖L_v w‖ ≤ ‖w‖ := fun w => by
    have hsq : ‖L_v w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      have hw := hLv_apply (euc4ToEuc2Prod w).1 (euc4ToEuc2Prod w).2
      rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hw
      rw [hw, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2,
        mkEuc4_apply_3, mkEuc2, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      have hρsq : ρ_th ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (w 2), sq_nonneg (w 3),
        mul_le_mul_of_nonneg_right hρsq (sq_nonneg (w 2)),
        mul_le_mul_of_nonneg_right hρsq (sq_nonneg (w 3))]
    nlinarith [norm_nonneg (L_v w), norm_nonneg w]
  have hLv_maps : ∀ w ∈ Metric.ball (0 : Euc4) r_H, L_v w ∈ Metric.ball (0 : Euc4) r_H := fun w hw => by
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢; exact (hLv_norm w).trans_lt hw
  have hLv_bij : Function.Bijective L_v := by
    let L_inv : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (ρ_th⁻¹ • euc4SndCLM))
    have hleft : ∀ w : Euc4, L_inv (L_v w) = w := fun w => by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod w, hLv_apply]
      change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, ρ_th • (euc4ToEuc2Prod w).2))).1,
        ρ_th⁻¹ • (euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, ρ_th • (euc4ToEuc2Prod w).2))).2) = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hρ0.ne', one_smul]
    have hinj : Function.Injective L_v := Function.LeftInverse.injective hleft
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hH_diff0 : DifferentiableAt ℝ H 0 :=
    (hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrH))).differentiableAt (by simp)
  have hfd : fderiv ℝ H' 0 = (fderiv ℝ H 0).comp L_v := by
    have h0 : L_v 0 = 0 := map_zero L_v
    change fderiv ℝ (H ∘ L_v) 0 = _
    rw [fderiv_comp 0 (h0.symm ▸ hH_diff0) L_v.differentiableAt, h0, L_v.fderiv]
  refine ⟨hLv_maps, hH_cd.comp L_v.contDiff.contDiffOn hLv_maps, by dsimp [H']; rw [map_zero, hH0],
    by rw [hfd]; exact hH_bij.comp hLv_bij, ?_, ?_⟩
  · rw [hfd]
    have hι : L_v.comp (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))) =
        euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)) := by
      ext u i
      change (L_v (euc2ProdToEuc4 (u, 0))) i = (euc2ProdToEuc4 (u, 0)) i
      rw [hLv_apply, smul_zero]
    rw [ContinuousLinearMap.comp_assoc (fderiv ℝ H 0) L_v, hι]
    exact hA_bij
  · intro u hu0 huH
    dsimp only [H']; rw [hLv_apply, smul_zero]; exact hH_axis u hu0 huH

end BaseTubeHelpers

section UnifiedBaseTubing

set_option maxHeartbeats 1200000 in
/-- **Unified Multi-Crossing Matched Base-Tubing Engine (`step1_handle_build_matched_necks`)**:
Given a surface stage `S_B`, a finite family of caps `C_fam : Fin N → SmoothCap4D`, `m` transverse
crossings `k : Fin m` of `C_fam (own k)` at `(x_s k, u_s k)` with `S_B.baseMap (·, 0)`, and `m`
pairwise-disjoint embedded meridian discs `D_e k` hitting `S_B.baseMap (·, 0)` uniquely and
transversely at `(0, u_e k)`, constructs `m` pairwise-disjoint matched 4D tube necks `φ_tube k`
inside `O_SB \ (S_B.coreSurface ∪ A_ext)` ready for `smooth_cap_tube_into_cap` (Lemma 17.4) and
`smooth_cap_tube_into_gropes` (Lemma 17.5)! -/
theorem step1_handle_build_matched_necks
    {K : Set M} {b_B : FramedDiskBoundary M K}
    (S_B : SmoothModelSurfaceStage4D b_B)
    {O_SB A_ext : Set M}
    (hO_open : IsOpen O_SB) (hCore_sub_O : S_B.toThickened.coreSurface ⊆ O_SB)
    (_hO_K : Disjoint O_SB K)
    (hAext_cl : IsClosed A_ext) (hAext_disj_core : Disjoint A_ext S_B.toThickened.coreSurface)
    {N m : ℕ} {b_C : Fin N → FramedDiskBoundary M K}
    (C_fam : ∀ i : Fin N, SmoothCap4D (b_C i))
    (own : Fin m → Fin N)
    (x_s : Fin m → ClosedD2) (u_s : Fin m → Euc2) (r_0 : Fin m → ℝ)
    (hr0_pos : ∀ k, 0 < r_0 k)
    (_hx_in : ∀ k, ‖(x_s k : Euc2)‖ + 6 * r_0 k < 1)
    (hx_disj : ∀ k₁ k₂, k₁ ≠ k₂ → own k₁ = own k₂ → 6 * r_0 k₁ + 6 * r_0 k₂ < ‖(x_s k₁ : Euc2) - (x_s k₂ : Euc2)‖)
    (hus_base : ∀ k, u_s k ∈ strictRootPuncturedBase S_B.toThickened.genus)
    (hus_inj : Function.Injective u_s)
    (hHit_s : ∀ k, (C_fam (own k)).disc.core (x_s k) = S_B.baseMap (euc2ProdToEuc4 (u_s k, 0)))
    (hTr_s : ∀ k, IsManifoldTransverseAt 4 (discCoreMap4D (C_fam (own k)).disc)
      (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) (x_s k).1 (u_s k))
    {Z_base : Set Euc2} (hZbase_fin : Z_base.Finite)
    (hZbase_sub : Z_base ⊆ strictRootPuncturedBase S_B.toThickened.genus)
    (hus_not_Z : ∀ k, u_s k ∉ Z_base)
    (hC_core_hits : ∀ (i : Fin N) (x : ClosedD2), (C_fam i).disc.core x ∈ S_B.toThickened.coreSurface →
      (∃ k : Fin m, own k = i ∧ x = x_s k) ∨
      (∃ u ∈ Z_base, (C_fam i).disc.core x = S_B.baseMap (euc2ProdToEuc4 (u, 0))))
    (hC_far_disj_SB : ∀ i : Fin N,
      Disjoint ((C_fam i).disc.framing '' {p : StandardHandle |
        ∀ k : Fin m, own k = i → r_0 k ≤ ‖(p.1 : Euc2) - (x_s k : Euc2)‖})
        S_B.toThickened.coreSurface)
    {b_e : Fin m → FramedDiskBoundary M K}
    (D_e : ∀ k : Fin m, SmoothCap4D (b_e k))
    (hDe_inj : ∀ k, Set.InjOn (D_e k).disc.framing Set.univ)
    (_hDe_pw : Pairwise fun k₁ k₂ => Disjoint (Set.range (D_e k₁).disc.framing) (Set.range (D_e k₂).disc.framing))
    (u_e : Fin m → Euc2)
    (hue_base : ∀ k, u_e k ∈ strictRootPuncturedBase S_B.toThickened.genus)
    (hue_inj : Function.Injective u_e)
    (hue_not_Z : ∀ k, u_e k ∉ Z_base)
    (huse_ne : ∀ k₁ k₂, u_s k₁ ≠ u_e k₂)
    (hHit_e : ∀ k, (D_e k).disc.core ⟨0, mem_closedBall_self zero_le_one⟩ = S_B.baseMap (euc2ProdToEuc4 (u_e k, 0)))
    (hUniq_e : ∀ k (x : ClosedD2), (D_e k).disc.core x ∈ S_B.toThickened.coreSurface →
      x = ⟨0, mem_closedBall_self zero_le_one⟩)
    (hTr_e : ∀ k, IsManifoldTransverseAt 4 (discCoreMap4D (D_e k).disc)
      (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) 0 (u_e k)) :
    ∃ (b_q sgnV1 : Fin m → Bool)
      (r_k r_mid_s r_mid_e ρ_k ρ_e_thin wScale : Fin m → ℝ)
      (hρe0 : ∀ k, 0 < ρ_e_thin k) (hρe32 : ∀ k, ρ_e_thin k ≤ 1 / 32)
      (U_tube : Fin m → Set Euc4) (φ_tube : Fin m → Euc4 → M),
      let K_ann : Set Euc4 := {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
      let K_ann_out : Set Euc4 := {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
      let K_ann_in : Set Euc4 := {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
      let tubeImg : Fin m → Set M := fun k => φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' K_ann)
      let D_e_th : ∀ k : Fin m, SmoothCap4D ((b_e k).subDisc (by norm_num : |(0 : ℝ)| ≤ 1 / 16) (hρe0 k) (hρe32 k)) :=
        fun k => (D_e k).subCap (by norm_num : |(0 : ℝ)| ≤ 1 / 16) (hρe0 k) (hρe32 k)
      (∀ k, 0 < r_k k ∧ r_k k < r_mid_s k / 2 ∧ r_mid_s k ≤ r_0 k / 2 ∧
        r_k k < r_mid_e k / 2 ∧ r_mid_e k < 1 ∧ 0 < ρ_k k ∧ ρ_k k ≤ 1 ∧
        0 < wScale k ∧ wScale k ≤ tubeMaxWidth) ∧
      (∀ k, IsOpen (U_tube k)) ∧
      (∀ k, tubeNeck4D 1 1 (wScale k) '' K_ann ⊆ U_tube k) ∧
      (∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (φ_tube k) (U_tube k)) ∧
      (∀ k, ∀ w ∈ U_tube k, Function.Bijective (fderiv ℝ (chartAt Euc4 (φ_tube k w) ∘ φ_tube k) w)) ∧
      (∀ k, Set.InjOn (φ_tube k) (tubeNeck4D 1 1 (wScale k) '' K_ann)) ∧
      (∀ k (z : Euc4), ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        φ_tube k (tubeNeck4D 1 1 (wScale k) z) =
          (C_fam (own k)).disc.extMap (euc2ProdToEuc4
            ((x_s k : Euc2) + r_k k • (euc4ToEuc2Prod z).1, ρ_k k • (euc4ToEuc2Prod z).2))) ∧
      (∀ k (z : Euc4), ‖(euc4ToEuc2Prod z).1‖ = 1 / 2 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        φ_tube k (tubeNeck4D 1 1 (wScale k) z) =
          (D_e_th k).disc.extMap (euc2ProdToEuc4
            (r_k k • tgReflX2D (b_q k) ((2 : ℝ) • (euc4ToEuc2Prod z).1),
             ρ_k k • tgReflY2D (sgnV1 k) (tgReflX2D false (euc4ToEuc2Prod z).2)))) ∧
      (∀ k, tubeImg k ⊆ (O_SB ∩ (S_B.baseMap '' (handleToEuc4 '' puncturedDiscBase S_B.toThickened.genus S_B.genus_pos))) \
        (S_B.toThickened.coreSurface ∪ A_ext ∪ Set.range b_B.map)) ∧
      (Pairwise fun k₁ k₂ => Disjoint (tubeImg k₁) (tubeImg k₂)) ∧
      -- Start-sheet disjointness against any cap point scaled to `≤ ρ_k j` on each `closedBall (x_s j) (r_0 j)`:
      (∀ (k : Fin m) (i : Fin N) (u v : Euc2), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        (∀ j : Fin m, own j = i → r_k j ≤ ‖u - (x_s j : Euc2)‖) →
        (∀ j : Fin m, own j = i → ‖u - (x_s j : Euc2)‖ ≤ r_0 j → ‖v‖ ≤ ρ_k j) →
        (own k ≠ i → (C_fam i).disc.extMap (euc2ProdToEuc4 (u, v)) ∉ tubeImg k) ∧
        (own k = i → (C_fam i).disc.extMap (euc2ProdToEuc4 (u, v)) ∉
          φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' K_ann_out))) ∧
      -- End-meridian disjointness:
      (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (tubeImg k₁) (Set.range (D_e_th k₂).disc.framing)) ∧
      (∀ k, Disjoint (φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' K_ann_in))
        ((D_e_th k).disc.framing '' {p : StandardHandle |
          (r_k k ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ ≤ r_mid_e k ∧ ‖(p.2 : Euc2)‖ ≤ ρ_k k) ∨
          r_mid_e k ≤ ‖(p.1 : Euc2)‖})) ∧
      (∀ k, Disjoint (tubeImg k)
        ((D_e_th k).disc.framing '' {p : StandardHandle |
          (r_k k < ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ ≤ r_mid_e k ∧ ‖(p.2 : Euc2)‖ ≤ ρ_k k) ∨
          r_mid_e k ≤ ‖(p.1 : Euc2)‖})) ∧
      -- Start-sheet & end-meridian coreSurface clearance near the seams + far end-meridian:
      (∀ k (u v : Euc2), r_k k ≤ ‖u - (x_s k : Euc2)‖ → ‖u - (x_s k : Euc2)‖ ≤ (129 / 128 : ℝ) * r_k k →
        ‖v‖ ≤ ρ_k k → (C_fam (own k)).disc.extMap (euc2ProdToEuc4 (u, v)) ∈
          O_SB \ (S_B.toThickened.coreSurface ∪ A_ext)) ∧
      (∀ k (u v : Euc2), r_k k ≤ ‖u‖ → ‖u‖ ≤ (129 / 128 : ℝ) * r_k k → ‖v‖ ≤ ρ_k k →
        (D_e_th k).disc.extMap (euc2ProdToEuc4 (u, v)) ∈
          O_SB \ (S_B.toThickened.coreSurface ∪ A_ext)) ∧
      (∀ k (p : StandardHandle), r_mid_e k ≤ ‖(p.1 : Euc2)‖ →
        (D_e_th k).disc.framing p ∉ S_B.toThickened.coreSurface) := by
  classical
  let g := S_B.toThickened.genus
  have hg : 1 ≤ g := S_B.genus_pos
  -- Step 1: Route `m` pairwise-disjoint smooth 2D strips inside `strictRootPuncturedBase g`!
  obtain ⟨Φ_st, ε_st, K_st, hεst0, hεst8, hΦst_cd, hΦst_inv, hΦst_a, hΦst_b,
      hKst_cpt, hKst_base, hKst_Z, hKst_pw, hStrip_mem⟩ :=
    step1_exists_disjoint_2d_strips_puncturedBase hg m u_s u_e hZbase_fin
      (fun k => ⟨hus_base k, hue_base k⟩) (fun k => ⟨hus_not_Z k, hue_not_Z k⟩)
      huse_ne (fun i j hij => ⟨fun h => hij (hus_inj h), fun h => hij (hue_inj h)⟩)
  -- Step 2: Define the `m` smooth 4D guide charts `Ψ k (y, s) := S_B.baseMap (Φ_st k s, y)`!
  have hStrict_open : IsOpen (strictRootPuncturedBase g) := by
    have h1 : IsOpen {u : Euc2 | ‖u‖ < 1} := isOpen_lt continuous_norm continuous_const
    have h2 : IsOpen {u : Euc2 | ∀ l : Fin g, punctureRadius g < ‖u - punctureCenter g l‖} := by
      rw [show {u : Euc2 | ∀ l : Fin g, punctureRadius g < ‖u - punctureCenter g l‖} =
          ⋂ l : Fin g, {u : Euc2 | punctureRadius g < ‖u - punctureCenter g l‖} by ext u; simp]
      exact isOpen_iInter_of_finite fun l => isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    exact h1.inter h2
  let L_st (k : Fin m) : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (Φ_st k (euc4ToEuc2Prod z).2, (euc4ToEuc2Prod z).1)
  let L_st_inv (k : Fin m) : Euc4 → Euc4 := fun w => euc2ProdToEuc4 ((euc4ToEuc2Prod w).2, (Φ_st k).symm (euc4ToEuc2Prod w).1)
  have hLst_cd (k : Fin m) : ContDiff ℝ ∞ (L_st k) :=
    euc2ProdToEuc4CLM.contDiff.comp (((hΦst_cd k).comp euc4SndCLM.contDiff).prodMk euc4FstCLM.contDiff)
  have hLst_inv_cd (k : Fin m) : ContDiff ℝ ∞ (L_st_inv k) :=
    euc2ProdToEuc4CLM.contDiff.comp (euc4SndCLM.contDiff.prodMk ((hΦst_inv k).comp euc4FstCLM.contDiff))
  have hLst_left (k : Fin m) (z : Euc4) : L_st_inv k (L_st k z) = z := by
    unfold L_st_inv L_st
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, Homeomorph.symm_apply_apply, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hLst_bij (k : Fin m) (z : Euc4) : Function.Bijective (fderiv ℝ (L_st k) z) := by
    have hcomp : L_st_inv k ∘ L_st k = id := funext (hLst_left k)
    have hfd : (fderiv ℝ (L_st_inv k) (L_st k z)).comp (fderiv ℝ (L_st k) z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z ((hLst_inv_cd k).differentiable (by simp) _) ((hLst_cd k).differentiable (by simp) _),
        hcomp, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ (L_st k) z) := fun x y h => by
      have hx := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T x) hfd
      have hy := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T y) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
      rw [← hx, h, hy]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let U_Ψ (k : Fin m) : Set Euc4 :=
    {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ Φ_st k (euc4ToEuc2Prod z).2 ∈ strictRootPuncturedBase g}
  have hUΨ_open (k : Fin m) : IsOpen (U_Ψ k) :=
    ((isOpen_lt continuous_norm continuous_const).preimage euc4FstCLM.continuous).inter
      (hStrict_open.preimage ((hΦst_cd k).continuous.comp euc4SndCLM.continuous))
  have hUΨ_sub_base (k : Fin m) : L_st k '' U_Ψ k ⊆ handleToEuc4 '' puncturedDiscBase g hg := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨(⟨Φ_st k (euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.1.le⟩,
      ⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.1.le⟩), fun l => (hz.2.2 l).le, rfl⟩
  let Ψ (k : Fin m) : Euc4 → M := S_B.baseMap ∘ L_st k
  have hΨ_cd (k : Fin m) : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Ψ k) (U_Ψ k) :=
    S_B.contMDiffOn_baseMap.comp (hLst_cd k).contMDiff.contMDiffOn fun z hz =>
      S_B.base_subset_dom (hUΨ_sub_base k ⟨z, hz, rfl⟩)
  have hΨ_bij (k : Fin m) (z : Euc4) (hz : z ∈ U_Ψ k) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ k z) ∘ Ψ k) z) := by
    let w := L_st k z
    have hw_dom : w ∈ S_B.baseOpenDom := S_B.base_subset_dom (hUΨ_sub_base k ⟨z, hz, rfl⟩)
    have h1 : DifferentiableAt ℝ (chartAt Euc4 (S_B.baseMap w) ∘ S_B.baseMap) w := by
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (S_B.baseMap w)) (S_B.baseMap w) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 (S_B.baseMap w)).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact ((hch.comp w (S_B.contMDiffOn_baseMap.contMDiffAt (S_B.isOpen_baseOpenDom.mem_nhds hw_dom))).contDiffAt).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (L_st k) z := (hLst_cd k).differentiable (by simp) z
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (S_B.baseMap w) ∘ S_B.baseMap) ∘ L_st k) z)
    rw [fderiv_comp z h1 h2]
    exact (S_B.bij_fderiv_baseMap w hw_dom).comp (hLst_bij k z)
  have hΨ_inj (k : Fin m) : Set.InjOn (Ψ k) (U_Ψ k) := fun z₁ hz₁ z₂ hz₂ hEq => by
    have hL := S_B.injOn_base (hUΨ_sub_base k ⟨z₁, hz₁, rfl⟩) (hUΨ_sub_base k ⟨z₂, hz₂, rfl⟩) hEq
    have := congrArg (L_st_inv k) hL
    rwa [hLst_left, hLst_left] at this
  have hΨ_not_core (k : Fin m) (z : Euc4) (hz : z ∈ U_Ψ k) (hy : 0 < ‖(euc4ToEuc2Prod z).1‖) :
      Ψ k z ∉ S_B.toThickened.coreSurface := by
    intro hC
    rw [S_B.coreSurface_eq] at hC
    rcases hC with ⟨_, ⟨q, ⟨hq_pb, hq0⟩, rfl⟩, hEq⟩ | hTor
    · have hL := S_B.injOn_base (hUΨ_sub_base k ⟨z, hz, rfl⟩) ⟨q, hq_pb, rfl⟩ hEq.symm
      have hv := congrArg (fun w : Euc4 => (euc4ToEuc2Prod w).2) hL
      simp only [L_st, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hv
      have hq0' : (q.2 : Euc2) = 0 := hq0
      rw [hv, hq0', norm_zero] at hy; exact lt_irrefl 0 hy
    · rcases mem_iUnion.mp hTor with ⟨l, _, ⟨p, hp, rfl⟩, hEq⟩
      have hmem : S_B.baseMap (L_st k z) ∈ (S_B.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)) ∩
          (S_B.torusMap l '' modelPuncturedTorus4D) :=
        ⟨⟨L_st k z, hUΨ_sub_base k ⟨z, hz, rfl⟩, rfl⟩,
          ⟨_, ⟨(p, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hp, trivial⟩, rfl⟩, hEq⟩⟩
      rw [S_B.base_inter_torus l] at hmem
      rcases hmem with ⟨_, ⟨q, hq_s, rfl⟩, hEq'⟩
      have hzq := S_B.injOn_base (hUΨ_sub_base k ⟨z, hz, rfl⟩)
        ⟨q, punctureSeam_subset_puncturedDiscBase hg l hq_s, rfl⟩ hEq'.symm
      have hu := congrArg (fun w : Euc4 => (euc4ToEuc2Prod w).1) hzq
      simp only [L_st, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hu
      have hlt := hz.2.2 l; rw [hu] at hlt
      exact absurd hq_s (ne_of_gt hlt)
  -- Step 3: Pull back start and end transverse germs at `(0, 0)` and `(0, ![1, 0])`!
  have hΦst_bij (k : Fin m) (s : Euc2) : Function.Bijective (fderiv ℝ (Φ_st k) s) := by
    have hcomp : (Φ_st k).symm ∘ Φ_st k = id := funext (Φ_st k).symm_apply_apply
    have hfd : (fderiv ℝ (Φ_st k).symm (Φ_st k s)).comp (fderiv ℝ (Φ_st k) s) = ContinuousLinearMap.id ℝ Euc2 := by
      rw [← fderiv_comp s ((hΦst_inv k).differentiable (by simp) _) ((hΦst_cd k).differentiable (by simp) _),
        hcomp, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ (Φ_st k) s) := fun x y h => by
      have hx := congrArg (fun T : Euc2 →L[ℝ] Euc2 => T x) hfd
      have hy := congrArg (fun T : Euc2 →L[ℝ] Euc2 => T y) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
      rw [← hx, h, hy]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hTr_comp (k : Fin m) {F_map : Euc2 → M} {x₀ s₀ : Euc2}
      (hu : Φ_st k s₀ ∈ strictRootPuncturedBase g)
      (hEq : F_map x₀ = S_B.baseMap (euc2ProdToEuc4 (Φ_st k s₀, 0)))
      (hTr : IsManifoldTransverseAt 4 F_map (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) x₀ (Φ_st k s₀)) :
      IsManifoldTransverseAt 4 F_map (fun s : Euc2 => Ψ k (euc2ProdToEuc4 (0, s))) x₀ s₀ := by
    intro hEq'
    have htop := hTr hEq
    have hdom : euc2ProdToEuc4 (Φ_st k s₀, 0) ∈ S_B.baseOpenDom :=
      S_B.base_subset_dom ⟨(⟨Φ_st k s₀, mem_closedBall_zero_iff.mpr hu.1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
        fun l => (hu.2 l).le, rfl⟩
    let p₀ : M := F_map x₀
    let ch := chartAt Euc4 p₀
    have hEq_s : Ψ k (euc2ProdToEuc4 (0, s₀)) = p₀ := hEq'.symm
    have hB_diff : DifferentiableAt ℝ (ch ∘ fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) (Φ_st k s₀) := by
      have hcd_b : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞
          (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) (Φ_st k s₀) :=
        (S_B.contMDiffOn_baseMap.contMDiffAt (S_B.isOpen_baseOpenDom.mem_nhds hdom)).comp (Φ_st k s₀)
          (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
      have hcd_ch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch (S_B.baseMap (euc2ProdToEuc4 (Φ_st k s₀, 0))) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (ch.open_source.mem_nhds (hEq.symm ▸ mem_chart_source Euc4 p₀))
      exact ((hcd_ch.comp (Φ_st k s₀) hcd_b).contDiffAt).differentiableAt (by simp)
    have hFun_eq : (ch ∘ fun s : Euc2 => Ψ k (euc2ProdToEuc4 (0, s))) =
        (ch ∘ fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) ∘ Φ_st k := by
      funext s; simp [Ψ, L_st, Function.comp_def]
    have hfd : fderiv ℝ (ch ∘ fun s : Euc2 => Ψ k (euc2ProdToEuc4 (0, s))) s₀ =
        (fderiv ℝ (ch ∘ fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) (Φ_st k s₀)).comp
          (fderiv ℝ (Φ_st k) s₀) := by
      rw [hFun_eq, fderiv_comp s₀ hB_diff ((hΦst_cd k).differentiable (by simp) s₀)]
    change LinearMap.range (fderiv ℝ (ch ∘ F_map) x₀).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (ch ∘ fun s : Euc2 => Ψ k (euc2ProdToEuc4 (0, s))) s₀).toLinearMap = ⊤
    rw [hfd]
    have hrng : LinearMap.range ((fderiv ℝ (ch ∘ fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) (Φ_st k s₀)).comp
        (fderiv ℝ (Φ_st k) s₀)).toLinearMap =
        LinearMap.range (fderiv ℝ (ch ∘ fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) (Φ_st k s₀)).toLinearMap := by
      change LinearMap.range ((fderiv ℝ _ (Φ_st k s₀)).toLinearMap.comp (fderiv ℝ (Φ_st k) s₀).toLinearMap) = _
      rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr (hΦst_bij k s₀).2, Submodule.map_top]
    rw [hrng]; exact htop
  -- Open bijective-fderiv neighborhoods for `C_fam i` and `D_e k`:
  choose U_bijC hUbijC_open hUbijC_sub hUbijC using fun i : Fin N => (C_fam i).exists_open_bij_nhds
  choose U_bijE hUbijE_open hUbijE_sub hUbijE using fun k : Fin m => (D_e k).exists_open_bij_nhds
  -- Pull back start germs `H_s k` and end germs `H_e k` via `exists_local_pullback_germ_transverse`:
  have hGerm_s : ∀ k : Fin m, ∃ (r_Hs : ℝ) (H_s : Euc4 → Euc4),
      0 < r_Hs ∧
      ContDiffOn ℝ ∞ H_s (Metric.ball (0 : Euc4) r_Hs) ∧
      H_s 0 = 0 ∧
      Function.Bijective (fderiv ℝ H_s 0) ∧
      Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H_s 0).comp (euc2ProdToEuc4CLM.comp
        ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))) ∧
      (∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_Hs →
        (euc4ToEuc2Prod (H_s (euc2ProdToEuc4 (u, 0)))).1 ≠ 0) ∧
      (∀ w ∈ Metric.ball (0 : Euc4) r_Hs,
        H_s w ∈ U_Ψ k ∧
        Ψ k (H_s w) = (C_fam (own k)).disc.extMap (w + euc2ProdToEuc4 ((x_s k).1, 0))) := fun k => by
    let sh : Euc4 → Euc4 := fun w => w + euc2ProdToEuc4 ((x_s k).1, 0)
    let F_s : Euc4 → M := (C_fam (own k)).disc.extMap ∘ sh
    have h0_mem : (0 : Euc4) ∈ sh ⁻¹' U_bijC (own k) := by
      change (0 : Euc4) + euc2ProdToEuc4 ((x_s k).1, 0) ∈ U_bijC (own k)
      rw [zero_add]
      exact hUbijC_sub (own k) ⟨(x_s k, ⟨0, mem_closedBall_self zero_le_one⟩), trivial, rfl⟩
    have hFs_bij0 : Function.Bijective (fderiv ℝ (chartAt Euc4 (F_s 0) ∘ F_s) 0) := by
      have hsh0 : sh 0 = handleToEuc4 (x_s k, ⟨0, mem_closedBall_self zero_le_one⟩) := by simp [sh, handleToEuc4]
      have h1 : DifferentiableAt ℝ (chartAt Euc4 ((C_fam (own k)).disc.extMap (sh 0)) ∘ (C_fam (own k)).disc.extMap) (sh 0) := by
        have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 ((C_fam (own k)).disc.extMap (sh 0))) _ :=
          (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
        exact ((hch.comp (sh 0) (C_fam (own k)).disc.contMDiff_extMap.contMDiffAt).contDiffAt).differentiableAt (by simp)
      have hsh_fd : HasFDerivAt sh (ContinuousLinearMap.id ℝ Euc4) 0 := by
        simpa [sh] using (hasFDerivAt_id (0 : Euc4)).add_const (euc2ProdToEuc4 ((x_s k).1, 0))
      change Function.Bijective (fderiv ℝ ((chartAt Euc4 ((C_fam (own k)).disc.extMap (sh 0)) ∘
        (C_fam (own k)).disc.extMap) ∘ sh) 0)
      rw [fderiv_comp 0 h1 hsh_fd.differentiableAt, hsh_fd.fderiv]
      have hb := hUbijC (own k) (sh 0) h0_mem
      simpa using hb
    have h0_eq : (WithLp.toLp 2 ![0, 0] : Euc2) = 0 := by ext i; fin_cases i <;> simp
    have h00_eq : euc2ProdToEuc4 (0, (0 : Euc2)) = 0 := by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    have hz0_UΨ : euc2ProdToEuc4 (0, (0 : Euc2)) ∈ U_Ψ k := by
      refine ⟨by simp, ?_⟩
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, ← h0_eq, hΦst_a k]; exact hus_base k
    have hEq0 : F_s 0 = Ψ k (euc2ProdToEuc4 (0, (0 : Euc2))) := by
      dsimp only [F_s, sh, Ψ, L_st, Function.comp_apply]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, zero_add, ← h0_eq, hΦst_a k]
      exact ((C_fam (own k)).disc.extMap_eq (x_s k, ⟨0, mem_closedBall_self zero_le_one⟩)).trans (hHit_s k)
    have hTr0 : IsManifoldTransverseAt 4 (fun u : Euc2 => F_s (euc2ProdToEuc4 (u, 0)))
        (fun s : Euc2 => Ψ k (euc2ProdToEuc4 (0, s))) 0 0 := by
      have hcore_sh : (fun u : Euc2 => F_s (euc2ProdToEuc4 (u, 0))) =
          (discCoreMap4D (C_fam (own k)).disc) ∘ (fun u : Euc2 => u + (x_s k).1) := by
        funext u; simp only [F_s, sh, Function.comp_apply, discCoreMap4D]
        congr 1; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      have hTr_base : IsManifoldTransverseAt 4 (fun u : Euc2 => F_s (euc2ProdToEuc4 (u, 0)))
          (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) 0 (Φ_st k 0) := by
        intro hEq'
        have hΦ0 : Φ_st k 0 = u_s k := by rw [← h0_eq, hΦst_a k]
        have hcore0 : F_s (euc2ProdToEuc4 (0, 0)) = discCoreMap4D (C_fam (own k)).disc (x_s k).1 := by
          have := congrFun hcore_sh 0; simpa using this
        have htr := hTr_s k (by rw [← hcore0, ← hΦ0]; exact hEq')
        let p₀ : M := F_s (euc2ProdToEuc4 (0, 0))
        have hp₀_eq : discCoreMap4D (C_fam (own k)).disc (x_s k).1 = p₀ := hcore0.symm
        have hdiff_c : DifferentiableAt ℝ (chartAt Euc4 p₀ ∘ discCoreMap4D (C_fam (own k)).disc) (x_s k).1 := by
          have hcd_c : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (C_fam (own k)).disc) (x_s k).1 :=
            (C_fam (own k)).disc.contMDiff_extMap.contMDiffAt.comp (x_s k).1
              (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
          have hcd_ch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 p₀) (discCoreMap4D (C_fam (own k)).disc (x_s k).1) :=
            (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              ((chartAt Euc4 p₀).open_source.mem_nhds (hp₀_eq.symm ▸ mem_chart_source Euc4 p₀))
          exact ((hcd_ch.comp (x_s k).1 hcd_c).contDiffAt).differentiableAt (by simp)
        have hsh2 : HasFDerivAt (fun u : Euc2 => u + (x_s k).1) (ContinuousLinearMap.id ℝ Euc2) 0 :=
          (hasFDerivAt_id (0 : Euc2)).add_const (x_s k).1
        have hfd : fderiv ℝ (chartAt Euc4 p₀ ∘ fun u : Euc2 => F_s (euc2ProdToEuc4 (u, 0))) 0 =
            fderiv ℝ (chartAt Euc4 p₀ ∘ discCoreMap4D (C_fam (own k)).disc) (x_s k).1 := by
          have hcomp_eq : (chartAt Euc4 p₀ ∘ fun u : Euc2 => F_s (euc2ProdToEuc4 (u, 0))) =
              (chartAt Euc4 p₀ ∘ discCoreMap4D (C_fam (own k)).disc) ∘ (fun u : Euc2 => u + (x_s k).1) := by
            rw [hcore_sh]; rfl
          rw [hcomp_eq, fderiv_comp 0 (by simpa using hdiff_c) hsh2.differentiableAt, zero_add, hsh2.fderiv]
          exact ContinuousLinearMap.comp_id _
        change LinearMap.range (fderiv ℝ (chartAt Euc4 p₀ ∘ fun u : Euc2 => F_s (euc2ProdToEuc4 (u, 0))) 0).toLinearMap ⊔
          LinearMap.range (fderiv ℝ (chartAt Euc4 p₀ ∘ fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) (Φ_st k 0)).toLinearMap = ⊤
        rw [hfd, hΦ0]; simpa [hp₀_eq] using htr
      exact hTr_comp k (by rw [← h0_eq, hΦst_a k]; exact hus_base k)
        (by rw [h00_eq]; simpa [Ψ, L_st] using hEq0) hTr_base
    obtain ⟨r_Hs, H_s, hrHs0, -, hHs_cd, hHs0, hHs_bij, hAs_bij, hHs_ax, hHs_eq⟩ :=
      exists_local_pullback_germ_transverse (hUΨ_open k) hz0_UΨ (hΨ_cd k) (hΨ_bij k _ hz0_UΨ)
        ((hUbijC_open (own k)).preimage (continuous_id.add continuous_const)) h0_mem
        ((C_fam (own k)).disc.contMDiff_extMap.comp (contDiff_id.add contDiff_const).contMDiff).contMDiffOn
        hFs_bij0 hEq0 hTr0
    exact ⟨r_Hs, H_s, hrHs0, hHs_cd, hHs0, hHs_bij, hAs_bij, hHs_ax, fun w hw => by
      have h := hHs_eq w hw
      have hz0 : euc2ProdToEuc4 (0, (0 : Euc2)) = 0 := by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rw [hz0, zero_add] at h; exact h⟩
  choose r_Hs H_s hrHs0 hHs_cd hHs0 hHs_bij hAs_bij hHs_ax hHs_eq using hGerm_s
  have hGerm_e : ∀ k : Fin m, ∃ (r_He : ℝ) (H_e : Euc4 → Euc4),
      0 < r_He ∧
      ContDiffOn ℝ ∞ H_e (Metric.ball (0 : Euc4) r_He) ∧
      H_e 0 = 0 ∧
      Function.Bijective (fderiv ℝ H_e 0) ∧
      Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H_e 0).comp (euc2ProdToEuc4CLM.comp
        ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))) ∧
      (∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_He →
        (euc4ToEuc2Prod (H_e (euc2ProdToEuc4 (u, 0)))).1 ≠ 0) ∧
      (∀ w ∈ Metric.ball (0 : Euc4) r_He,
        euc2ProdToEuc4 (0, WithLp.toLp 2 ![1, 0]) + H_e w ∈ U_Ψ k ∧
        Ψ k (euc2ProdToEuc4 (0, WithLp.toLp 2 ![1, 0]) + H_e w) = (D_e k).disc.extMap w) := fun k => by
    have h0_mem : (0 : Euc4) ∈ U_bijE k :=
      hUbijE_sub k ⟨(⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩), trivial, by
        ext i; fin_cases i <;> simp [handleToEuc4, euc2ProdToEuc4]⟩
    have hz1_UΨ : euc2ProdToEuc4 (0, WithLp.toLp 2 ![1, 0]) ∈ U_Ψ k := by
      refine ⟨by simp, ?_⟩
      change Φ_st k (WithLp.toLp 2 ![1, 0]) ∈ strictRootPuncturedBase g
      rw [hΦst_b k]; exact hue_base k
    have hEq0 : (D_e k).disc.extMap 0 = Ψ k (euc2ProdToEuc4 (0, WithLp.toLp 2 ![1, 0])) := by
      have hz : (0 : Euc4) = handleToEuc4 (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩) := by
        ext i; fin_cases i <;> simp [handleToEuc4, euc2ProdToEuc4]
      rw [hz, (D_e k).disc.extMap_eq]
      change (D_e k).disc.core ⟨0, mem_closedBall_self zero_le_one⟩ = S_B.baseMap (euc2ProdToEuc4 (Φ_st k (WithLp.toLp 2 ![1, 0]), 0))
      rw [hΦst_b k]; exact hHit_e k
    have h00_eq : euc2ProdToEuc4 (0, (0 : Euc2)) = 0 := by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    have hTr0 : IsManifoldTransverseAt 4 (fun u : Euc2 => (D_e k).disc.extMap (euc2ProdToEuc4 (u, 0)))
        (fun s : Euc2 => Ψ k (euc2ProdToEuc4 (0, s))) 0 (WithLp.toLp 2 ![1, 0]) :=
      hTr_comp k (by rw [hΦst_b k]; exact hue_base k) (by rw [h00_eq]; simpa [Ψ, L_st] using hEq0)
        (by rw [hΦst_b k]; exact hTr_e k)
    obtain ⟨r_He, H_e, hrHe0, -, hHe_cd, hHe0, hHe_bij, hAe_bij, hHe_ax, hHe_eq⟩ :=
      exists_local_pullback_germ_transverse (hUΨ_open k) hz1_UΨ (hΨ_cd k) (hΨ_bij k _ hz1_UΨ)
        (hUbijE_open k) h0_mem (D_e k).disc.contMDiff_extMap.contMDiffOn (hUbijE k 0 h0_mem) hEq0 hTr0
    exact ⟨r_He, H_e, hrHe0, hHe_cd, hHe0, hHe_bij, hAe_bij, hHe_ax, hHe_eq⟩
  choose r_He H_e hrHe0 hHe_cd hHe0 hHe_bij hAe_bij hHe_ax hHe_eq using hGerm_e
  let r_H : Fin m → ℝ := fun k => min (r_Hs k) (r_He k)
  have hrH0 (k : Fin m) : 0 < r_H k := lt_min (hrHs0 k) (hrHe0 k)
  let r_mid_s : Fin m → ℝ := fun k => min (r_0 k / 2) (r_H k / 2)
  let r_mid_e : Fin m → ℝ := fun k => min (1 / 2) (r_H k / 2)
  have hrms0 (k : Fin m) : 0 < r_mid_s k := lt_min (half_pos (hr0_pos k)) (half_pos (hrH0 k))
  have hrme0 (k : Fin m) : 0 < r_mid_e k := lt_min (by norm_num) (half_pos (hrH0 k))
  -- Step 4: Compact guide cores `K_seg k`, normal thinning `ρ_e_thin k`, and local thinning `ρ_loc k`!
  let K_seg (k : Fin m) : Set M := S_B.baseMap '' ((fun u : Euc2 => euc2ProdToEuc4 (u, 0)) '' K_st k)
  have hKseg_cpt (k : Fin m) : IsCompact (K_seg k) := by
    have h1 : IsCompact ((fun u : Euc2 => euc2ProdToEuc4 (u, 0)) '' K_st k) :=
      (hKst_cpt k).image (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
    exact h1.image_of_continuousOn (S_B.contMDiffOn_baseMap.continuousOn.mono (by
      rintro _ ⟨u, hu, rfl⟩
      have hub := hKst_base k hu
      exact S_B.base_subset_dom ⟨(⟨u, mem_closedBall_zero_iff.mpr hub.1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
        fun l => (hub.2 l).le, rfl⟩))
  have hKseg_sub_core (k : Fin m) : K_seg k ⊆ S_B.toThickened.coreSurface := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have hub := hKst_base k hu
    rw [S_B.coreSurface_eq]
    exact Or.inl ⟨_, ⟨(⟨u, mem_closedBall_zero_iff.mpr hub.1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
      ⟨fun l => (hub.2 l).le, rfl⟩, rfl⟩, rfl⟩
  have hKseg_pw : Pairwise fun k₁ k₂ => Disjoint (K_seg k₁) (K_seg k₂) := fun k₁ k₂ hne => by
    dsimp only; rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨u₁, hu₁, rfl⟩, rfl⟩ ⟨_, ⟨u₂, hu₂, rfl⟩, hEq⟩
    have hb₁ := hKst_base k₁ hu₁; have hb₂ := hKst_base k₂ hu₂
    have hEq4 := S_B.injOn_base
      ⟨(⟨u₁, mem_closedBall_zero_iff.mpr hb₁.1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩), fun l => (hb₁.2 l).le, rfl⟩
      ⟨(⟨u₂, mem_closedBall_zero_iff.mpr hb₂.1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩), fun l => (hb₂.2 l).le, rfl⟩
      hEq.symm
    have huEq : u₁ = u₂ := by
      have := congrArg (fun w : Euc4 => (euc4ToEuc2Prod w).1) hEq4
      simpa [handleToEuc4] using this
    exact Set.disjoint_left.mp (hKst_pw hne) hu₁ (huEq ▸ hu₂)
  have hKseg_u_mem : ∀ {k : Fin m} {u : Euc2}, u ∈ strictRootPuncturedBase g →
      S_B.baseMap (euc2ProdToEuc4 (u, 0)) ∈ K_seg k → u ∈ K_st k := fun {k u} hub hmem => by
    rcases hmem with ⟨_, ⟨v, hv, rfl⟩, hEq⟩
    have hvb := hKst_base k hv
    have hEq4 := S_B.injOn_base
      ⟨(⟨v, mem_closedBall_zero_iff.mpr hvb.1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩), fun l => (hvb.2 l).le, rfl⟩
      ⟨(⟨u, mem_closedBall_zero_iff.mpr hub.1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩), fun l => (hub.2 l).le, rfl⟩
      hEq
    have hvu : v = u := by
      have := congrArg (fun w : Euc4 => (euc4ToEuc2Prod w).1) hEq4
      simpa [handleToEuc4] using this
    exact hvu ▸ hv
  have hu_s_in_Kst (k : Fin m) : u_s k ∈ K_st k := by
    rw [← hΦst_a k]; exact hStrip_mem k (WithLp.toLp 2 ![0, 0])
      ⟨by simp; linarith [hεst0], by simp; linarith [hεst0]⟩ (by simp; linarith [hεst0])
  have hu_e_in_Kst (k : Fin m) : u_e k ∈ K_st k := by
    rw [← hΦst_b k]; exact hStrip_mem k (WithLp.toLp 2 ![1, 0])
      ⟨by simp; linarith [hεst0], by simp; linarith [hεst0]⟩ (by simp; linarith [hεst0])
  -- End meridian thinning `ρ_e_thin j ∈ (0, 1 / 32]`:
  have hCore_cl : IsClosed S_B.toThickened.coreSurface := S_B.toThickened.isCompact_coreSurface.isClosed
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let P_e_far (j : Fin m) : Set StandardHandle := {p : StandardHandle | r_mid_e j ≤ ‖(p.1 : Euc2)‖}
  have hPefar_cpt (j : Fin m) : IsCompact (P_e_far j) :=
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have hρe_ex : ∀ j : Fin m, ∃ ρ_e : ℝ, 0 < ρ_e ∧ ρ_e ≤ 1 / 32 ∧
      (∀ p ∈ P_e_far j, ‖(p.2 : Euc2)‖ ≤ ρ_e → (D_e j).disc.framing p ∉ S_B.toThickened.coreSurface) ∧
      (∀ (k : Fin m), k ≠ j → ∀ p : StandardHandle, ‖(p.2 : Euc2)‖ ≤ ρ_e → (D_e j).disc.framing p ∉ K_seg k) := fun j => by
    obtain ⟨ρ₁, hρ₁0, hρ₁1, hρ₁⟩ := step1_exists_normal_thin_avoid_closed (hPefar_cpt j)
      (D_e j).disc.framing.continuous hCore_cl fun p hp hp0 hC => by
        have hcore : (D_e j).disc.framing p = (D_e j).disc.core p.1 := by
          change (D_e j).disc.framing p = (D_e j).disc.framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
          congr 1; exact Prod.ext rfl (Subtype.ext hp0)
        rw [hcore] at hC
        have hx0 := hUniq_e j p.1 hC
        have hge : r_mid_e j ≤ ‖(p.1 : Euc2)‖ := hp
        rw [hx0] at hge; simp at hge; linarith [hrme0 j]
    let A_oth : Set M := ⋃ (k : Fin m) (_ : k ≠ j), K_seg k
    have hAoth_cl : IsClosed A_oth :=
      isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ => (hKseg_cpt k).isClosed
    obtain ⟨ρ₂, hρ₂0, hρ₂1, hρ₂⟩ := step1_exists_normal_thin_avoid_closed isCompact_univ
      (D_e j).disc.framing.continuous hAoth_cl fun p _ hp0 hA => by
        have hcore : (D_e j).disc.framing p = (D_e j).disc.core p.1 := by
          change (D_e j).disc.framing p = (D_e j).disc.framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
          congr 1; exact Prod.ext rfl (Subtype.ext hp0)
        rw [hcore] at hA
        rcases mem_iUnion₂.mp hA with ⟨k, hkj, hkmem⟩
        have hx0 := hUniq_e j p.1 (hKseg_sub_core k hkmem)
        rw [hx0, hHit_e j] at hkmem
        exact Set.disjoint_left.mp (hKst_pw hkj) (hKseg_u_mem (hue_base j) hkmem) (hu_e_in_Kst j)
    refine ⟨min (1 / 32) (min ρ₁ ρ₂), lt_min (by norm_num) (lt_min hρ₁0 hρ₂0), min_le_left _ _,
      fun p hp hle => hρ₁ p hp (hle.trans ((min_le_right _ _).trans (min_le_left _ _))),
      fun k hkj p hle hmem => hρ₂ p trivial (hle.trans ((min_le_right _ _).trans (min_le_right _ _)))
        (mem_iUnion₂.mpr ⟨k, hkj, hmem⟩)⟩
  choose ρ_e_thin hρe0 hρe32 hρe_far hρe_oth using hρe_ex
  let D_e_th : ∀ k : Fin m, SmoothCap4D ((b_e k).subDisc (by norm_num : |(0 : ℝ)| ≤ 1 / 16) (hρe0 k) (hρe32 k)) :=
    fun k => (D_e k).subCap (by norm_num : |(0 : ℝ)| ≤ 1 / 16) (hρe0 k) (hρe32 k)
  -- Start cap local thinning `ρ_loc j ∈ (0, 1]`:
  let P_s_ann (j : Fin m) : Set StandardHandle :=
    {p : StandardHandle | r_mid_s j ≤ ‖(p.1 : Euc2) - (x_s j : Euc2)‖ ∧ ‖(p.1 : Euc2) - (x_s j : Euc2)‖ ≤ r_0 j}
  let P_s_ball (j : Fin m) : Set StandardHandle :=
    {p : StandardHandle | ‖(p.1 : Euc2) - (x_s j : Euc2)‖ ≤ r_0 j}
  have hPsann_cpt (j : Fin m) : IsCompact (P_s_ann j) :=
    ((isClosed_le continuous_const ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm).inter
      (isClosed_le ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm continuous_const)).isCompact
  have hPsball_cpt (j : Fin m) : IsCompact (P_s_ball j) :=
    (isClosed_le ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm continuous_const).isCompact
  have hρloc_ex : ∀ j : Fin m, ∃ ρ_l : ℝ, 0 < ρ_l ∧ ρ_l ≤ 1 ∧
      (∀ p ∈ P_s_ann j, ‖(p.2 : Euc2)‖ ≤ ρ_l → (C_fam (own j)).disc.framing p ∉ K_seg j) ∧
      (∀ k : Fin m, k ≠ j → ∀ p ∈ P_s_ball j, ‖(p.2 : Euc2)‖ ≤ ρ_l → (C_fam (own j)).disc.framing p ∉ K_seg k) := fun j => by
    obtain ⟨ρ₁, hρ₁0, hρ₁1, hρ₁⟩ := step1_exists_normal_thin_avoid_closed (hPsann_cpt j)
      (C_fam (own j)).disc.framing.continuous (hKseg_cpt j).isClosed fun p hp hp0 hK => by
        have hcore : (C_fam (own j)).disc.framing p = (C_fam (own j)).disc.core p.1 := by
          change (C_fam (own j)).disc.framing p = (C_fam (own j)).disc.framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
          congr 1; exact Prod.ext rfl (Subtype.ext hp0)
        rw [hcore] at hK
        rcases hC_core_hits (own j) p.1 (hKseg_sub_core j hK) with ⟨k', hk'_own, hp1⟩ | ⟨u, huZ, hEq⟩
        · by_cases hk' : k' = j
          · subst hk'; have hge : r_mid_s k' ≤ ‖(p.1 : Euc2) - (x_s k' : Euc2)‖ := hp.1
            rw [hp1, sub_self, norm_zero] at hge; linarith [hrms0 k']
          · have hsep := hx_disj k' j hk' hk'_own
            have hle : ‖(p.1 : Euc2) - (x_s j : Euc2)‖ ≤ r_0 j := hp.2
            rw [hp1] at hle; linarith [hr0_pos k', hr0_pos j]
        · rw [hEq] at hK
          exact Set.disjoint_left.mp (hKst_Z j) (hKseg_u_mem (hZbase_sub huZ) hK) huZ
    let A_oth : Set M := ⋃ (k : Fin m) (_ : k ≠ j), K_seg k
    have hAoth_cl : IsClosed A_oth :=
      isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ => (hKseg_cpt k).isClosed
    obtain ⟨ρ₂, hρ₂0, hρ₂1, hρ₂⟩ := step1_exists_normal_thin_avoid_closed (hPsball_cpt j)
      (C_fam (own j)).disc.framing.continuous hAoth_cl fun p hp hp0 hA => by
        have hcore : (C_fam (own j)).disc.framing p = (C_fam (own j)).disc.core p.1 := by
          change (C_fam (own j)).disc.framing p = (C_fam (own j)).disc.framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
          congr 1; exact Prod.ext rfl (Subtype.ext hp0)
        rw [hcore] at hA
        rcases mem_iUnion₂.mp hA with ⟨k, hkj, hkmem⟩
        rcases hC_core_hits (own j) p.1 (hKseg_sub_core k hkmem) with ⟨k', hk'_own, hp1⟩ | ⟨u, huZ, hEq⟩
        · have hk'j : k' = j := by
            by_contra hne
            have hsep := hx_disj k' j hne hk'_own
            have hle : ‖(p.1 : Euc2) - (x_s j : Euc2)‖ ≤ r_0 j := hp
            rw [hp1] at hle; linarith [hr0_pos k', hr0_pos j]
          subst hk'j
          rw [hp1, hHit_s k'] at hkmem
          exact Set.disjoint_left.mp (hKst_pw hkj) (hKseg_u_mem (hus_base k') hkmem) (hu_s_in_Kst k')
        · rw [hEq] at hkmem
          exact Set.disjoint_left.mp (hKst_Z k) (hKseg_u_mem (hZbase_sub huZ) hkmem) huZ
    refine ⟨min ρ₁ ρ₂, lt_min hρ₁0 hρ₂0, (min_le_left _ _).trans hρ₁1,
      fun p hp hle => hρ₁ p hp (hle.trans (min_le_left _ _)),
      fun k hkj p hp hle hmem => hρ₂ p hp (hle.trans (min_le_right _ _)) (mem_iUnion₂.mpr ⟨k, hkj, hmem⟩)⟩
  choose ρ_loc hρloc0 hρloc1 hρloc_ann hρloc_oth using hρloc_ex
  -- Step 5: Pairwise-disjoint open rooms `W_box k ⊇ K_seg k` avoiding all 5 closed obstacles, and tight box sizes!
  obtain ⟨V_sep, hVsep_open, hKseg_Vsep, -, hVsep_pw⟩ :=
    step1_disjoint_open_nhds_fintype (fun k : Fin m => K_seg k) Set.univ isOpen_univ hKseg_cpt
      (fun _ => subset_univ _) hKseg_pw
  have hDe_th_eq : ∀ (j : Fin m) (p : StandardHandle), ∃ q : StandardHandle,
      q.1 = p.1 ∧ ‖(q.2 : Euc2)‖ ≤ ρ_e_thin j ∧ (D_e_th j).disc.framing p = (D_e j).disc.framing q := fun j p => by
    have hq_norm : ‖ρ_e_thin j • p.2.1‖ ≤ ρ_e_thin j := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρe0 j)]
      nlinarith [hρe0 j, mem_closedBall_zero_iff.mp p.2.2]
    let q : StandardHandle := (p.1, ⟨ρ_e_thin j • p.2.1, mem_closedBall_zero_iff.mpr (by linarith [hρe32 j])⟩)
    refine ⟨q, rfl, hq_norm, ?_⟩
    rw [← (D_e_th j).disc.extMap_eq, ← (D_e j).disc.extMap_eq]
    change (D_e j).disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod (handleToEuc4 p)).1,
      WithLp.toLp 2 ![ρ_e_thin j * (euc4ToEuc2Prod (handleToEuc4 p)).2 0,
        Real.sin 0 + ρ_e_thin j * (euc4ToEuc2Prod (handleToEuc4 p)).2 1])) = _
    congr 1; rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, Real.sin_zero, zero_add]
    apply congrArg euc2ProdToEuc4; refine Prod.ext rfl ?_
    ext i; fin_cases i <;> simp [q]
  have hDe_th_far_disj : ∀ k : Fin m, Disjoint ((D_e_th k).disc.framing '' P_e_far k) (K_seg k) := fun k => by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hK
    obtain ⟨q, hq1, hq_norm, hEqD⟩ := hDe_th_eq k p
    rw [hEqD] at hK
    exact hρe_far k q (show r_mid_e k ≤ ‖(q.1 : Euc2)‖ by rw [hq1]; exact hp) hq_norm (hKseg_sub_core k hK)
  have hDe_th_oth_disj : ∀ k j : Fin m, j ≠ k → Disjoint (Set.range (D_e_th j).disc.framing) (K_seg k) := fun k j hjk => by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
    obtain ⟨q, -, hq_norm, hEqD⟩ := hDe_th_eq j p
    rw [hEqD] at hK
    exact hρe_oth j k hjk.symm q hq_norm hK
  let B_bad (k : Fin m) : Set M :=
    (⋃ (j : Fin m) (_ : j ≠ k), Set.range (D_e_th j).disc.framing) ∪
    ((D_e_th k).disc.framing '' P_e_far k) ∪
    (⋃ (i : Fin N), (C_fam i).disc.framing '' {p : StandardHandle |
      ∀ j : Fin m, own j = i → r_0 j ≤ ‖(p.1 : Euc2) - (x_s j : Euc2)‖}) ∪
    ((C_fam (own k)).disc.framing '' {p : StandardHandle | p ∈ P_s_ann k ∧ ‖(p.2 : Euc2)‖ ≤ ρ_loc k}) ∪
    (⋃ (j : Fin m) (_ : j ≠ k), (C_fam (own j)).disc.framing '' {p : StandardHandle |
      p ∈ P_s_ball j ∧ ‖(p.2 : Euc2)‖ ≤ ρ_loc j})
  have hBbad_cl (k : Fin m) : IsClosed (B_bad k) := by
    have h1 : IsClosed (⋃ (j : Fin m) (_ : j ≠ k), Set.range (D_e_th j).disc.framing) :=
      isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => (isCompact_range (D_e_th j).disc.framing.continuous).isClosed
    have h2 : IsClosed ((D_e_th k).disc.framing '' P_e_far k) :=
      ((hPefar_cpt k).image (D_e_th k).disc.framing.continuous).isClosed
    have h3 : IsClosed (⋃ (i : Fin N), (C_fam i).disc.framing '' {p : StandardHandle |
        ∀ j : Fin m, own j = i → r_0 j ≤ ‖(p.1 : Euc2) - (x_s j : Euc2)‖}) :=
      isClosed_iUnion_of_finite fun i => by
        have hc : IsClosed {p : StandardHandle | ∀ j : Fin m, own j = i → r_0 j ≤ ‖(p.1 : Euc2) - (x_s j : Euc2)‖} := by
          rw [show {p : StandardHandle | ∀ j : Fin m, own j = i → r_0 j ≤ ‖(p.1 : Euc2) - (x_s j : Euc2)‖} =
              ⋂ (j : Fin m) (_ : own j = i), {p : StandardHandle | r_0 j ≤ ‖(p.1 : Euc2) - (x_s j : Euc2)‖} by ext p; simp]
          exact isClosed_iInter fun j => isClosed_iInter fun _ =>
            isClosed_le continuous_const ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
        exact (hc.isCompact.image (C_fam i).disc.framing.continuous).isClosed
    have h4 : IsClosed ((C_fam (own k)).disc.framing '' {p : StandardHandle | p ∈ P_s_ann k ∧ ‖(p.2 : Euc2)‖ ≤ ρ_loc k}) :=
      (((hPsann_cpt k).inter_right (isClosed_le (continuous_subtype_val.comp continuous_snd).norm continuous_const)).image
        (C_fam (own k)).disc.framing.continuous).isClosed
    have h5 : IsClosed (⋃ (j : Fin m) (_ : j ≠ k), (C_fam (own j)).disc.framing '' {p : StandardHandle |
        p ∈ P_s_ball j ∧ ‖(p.2 : Euc2)‖ ≤ ρ_loc j}) :=
      isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ =>
        (((hPsball_cpt j).inter_right (isClosed_le (continuous_subtype_val.comp continuous_snd).norm continuous_const)).image
          (C_fam (own j)).disc.framing.continuous).isClosed
    exact (((h1.union h2).union h3).union h4).union h5
  have hBbad_disj (k : Fin m) : Disjoint (B_bad k) (K_seg k) := by
    refine Disjoint.union_left (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_) ?_) ?_
    · exact disjoint_iUnion_left.mpr fun j => disjoint_iUnion_left.mpr fun hjk => hDe_th_oth_disj k j hjk
    · exact hDe_th_far_disj k
    · exact disjoint_iUnion_left.mpr fun i => (hC_far_disj_SB i).mono_right (hKseg_sub_core k)
    · rw [Set.disjoint_left]; rintro _ ⟨p, ⟨hp, hle⟩, rfl⟩ hK; exact hρloc_ann k p hp hle hK
    · refine disjoint_iUnion_left.mpr fun j => disjoint_iUnion_left.mpr fun hjk => ?_
      rw [Set.disjoint_left]; rintro _ ⟨p, ⟨hp, hle⟩, rfl⟩ hK; exact hρloc_oth j k hjk.symm p hp hle hK
  let W_box (k : Fin m) : Set M := ((V_sep k ∩ O_SB) \ A_ext) \ B_bad k
  have hWbox_open (k : Fin m) : IsOpen (W_box k) :=
    (((hVsep_open k).inter hO_open).sdiff hAext_cl).sdiff (hBbad_cl k)
  have hKseg_Wbox (k : Fin m) : K_seg k ⊆ W_box k := fun y hy =>
    ⟨⟨⟨hKseg_Vsep k hy, hCore_sub_O (hKseg_sub_core k hy)⟩,
      Set.disjoint_left.mp hAext_disj_core.symm (hKseg_sub_core k hy)⟩,
      Set.disjoint_left.mp (hBbad_disj k).symm hy⟩
  have hBox_ex : ∀ k : Fin m, ∃ δ : ℝ, 0 < δ ∧ δ ≤ min (1 / 2) ε_st ∧
      ∀ p : Euc4, ‖(euc4ToEuc2Prod p).1‖ ≤ δ →
        (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-δ) (1 + δ) →
        |(euc4ToEuc2Prod p).2 1| ≤ δ →
        p ∈ U_Ψ k ∧ Ψ k p ∈ W_box k := fun k => by
    have hOpen : IsOpen (U_Ψ k ∩ Ψ k ⁻¹' W_box k) :=
      (hΨ_cd k).continuousOn.isOpen_inter_preimage (hUΨ_open k) (hWbox_open k)
    have hSeg : ∀ t ∈ Set.Icc (0 : ℝ) 1, euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0]) ∈ U_Ψ k ∩ Ψ k ⁻¹' W_box k := fun t ht => by
      have hst : Φ_st k (WithLp.toLp 2 ![t, 0]) ∈ K_st k :=
        hStrip_mem k (WithLp.toLp 2 ![t, 0]) ⟨by simp; linarith [ht.1], by simp; linarith [ht.2]⟩ (by simp; linarith)
      refine ⟨⟨by simp, by simpa using hKst_base k hst⟩, hKseg_Wbox k ?_⟩
      change S_B.baseMap (euc2ProdToEuc4 (Φ_st k (WithLp.toLp 2 ![t, 0]), 0)) ∈ K_seg k
      exact ⟨_, ⟨_, hst, rfl⟩, rfl⟩
    obtain ⟨δ₀, hδ₀, hδ₀_sub⟩ := step1_exists_tubeBox_subset_open hOpen hSeg
    let δ : ℝ := min δ₀ (min (1 / 2) ε_st)
    exact ⟨δ, lt_min hδ₀ (lt_min (by norm_num) hεst0), min_le_right _ _, fun p hy hs0 hs1 =>
      hδ₀_sub p (hy.trans (min_le_left _ _))
        ⟨(by linarith [min_le_left δ₀ (min (1 / 2) ε_st), hs0.1]),
         (by linarith [min_le_left δ₀ (min (1 / 2) ε_st), hs0.2])⟩
        (hs1.trans (min_le_left _ _))⟩
  choose δ_box hδbox0 hδbox_le hδbox_sub using hBox_ex
  -- Step 6: Build thinned end germs `H_e_th k` via `step1_germ_scaleV` and invoke `exists_matched_tubeNeck4D_disj`!
  let L_ve (k : Fin m) : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (ρ_e_thin k • euc4SndCLM))
  let H_e_th (k : Fin m) : Euc4 → Euc4 := fun w => H_e k (L_ve k w)
  have hTube_ex : ∀ k : Fin m, ∃ (b_q sgnV1 : Bool) (r ρ wScale : ℝ) (U_euc : Set Euc4) (φ_euc : Euc4 → Euc4),
      0 < r ∧ r ≤ r_mid_s k / 3 ∧ r ≤ r_mid_e k / 3 ∧ r < r_H k / 4 ∧
      0 < ρ ∧ ρ ≤ ρ_loc k ∧ ρ < r_H k / 4 ∧
      0 < wScale ∧ wScale ≤ tubeMaxWidth ∧
      IsOpen U_euc ∧ ContDiffOn ℝ ∞ φ_euc U_euc ∧
      (∀ w ∈ U_euc, Function.Bijective (fderiv ℝ φ_euc w)) ∧ Set.InjOn φ_euc U_euc ∧
      (∀ z : Euc4, 63 / 128 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 129 / 128 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 9 / 8 → tubeNeck4D 1 1 wScale z ∈ U_euc) ∧
      (∀ u v : Euc 2, 63 / 64 ≤ ‖u‖ → ‖u‖ ≤ 129 / 128 → ‖v‖ ≤ 9 / 8 →
        φ_euc (tubeNeck4D 1 1 wScale (euc2ProdToEuc4 (u, v))) = H_s k (euc2ProdToEuc4 (r • u, ρ • v))) ∧
      (∀ u v : Euc 2, 63 / 128 ≤ ‖u‖ → ‖u‖ ≤ 65 / 128 → ‖v‖ ≤ 9 / 8 →
        φ_euc (tubeNeck4D 1 1 wScale (euc2ProdToEuc4 (u, v))) =
          euc2ProdToEuc4 (0, WithLp.toLp 2 ![1, 0]) +
            H_e_th k (euc2ProdToEuc4 (r • tgReflX2D b_q (((3 / 2 - ‖u‖) * ‖u‖⁻¹) • u),
              ρ • tgReflY2D sgnV1 (tgReflX2D false v)))) ∧
      (∀ z : Euc4, 63 / 128 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 129 / 128 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 9 / 8 →
        let p := φ_euc (tubeNeck4D 1 1 wScale z)
        0 < ‖(euc4ToEuc2Prod p).1‖ ∧ ‖(euc4ToEuc2Prod p).1‖ ≤ δ_box k ∧
        (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-(δ_box k)) (1 + δ_box k) ∧ |(euc4ToEuc2Prod p).2 1| ≤ δ_box k) ∧
      (∀ u v u_s w_s : Euc 2, 1 / 2 ≤ ‖u‖ → ‖u‖ < 1 → ‖v‖ ≤ 1 →
        r ≤ ‖u_s‖ → ‖u_s‖ ≤ r_H k / 2 → ‖w_s‖ ≤ ρ →
        φ_euc (tubeNeck4D 1 1 wScale (euc2ProdToEuc4 (u, v))) ≠ H_s k (euc2ProdToEuc4 (u_s, w_s))) ∧
      (∀ u v u_e w_e : Euc 2, 1 / 2 < ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        r ≤ ‖u_e‖ → ‖u_e‖ ≤ r_H k / 2 → ‖w_e‖ ≤ ρ →
        φ_euc (tubeNeck4D 1 1 wScale (euc2ProdToEuc4 (u, v))) ≠
          euc2ProdToEuc4 (0, WithLp.toLp 2 ![1, 0]) + H_e_th k (euc2ProdToEuc4 (u_e, w_e))) := fun k => by
    have hHs_cd' : ContDiffOn ℝ ∞ (H_s k) (Metric.ball (0 : Euc4) (r_H k)) :=
      (hHs_cd k).mono (Metric.ball_subset_ball (min_le_left _ _))
    have hHe_cd' : ContDiffOn ℝ ∞ (H_e k) (Metric.ball (0 : Euc4) (r_H k)) :=
      (hHe_cd k).mono (Metric.ball_subset_ball (min_le_right _ _))
    obtain ⟨-, hHeth_cd, hHeth0, hHeth_bij, hAeth_bij, hHeth_ax⟩ :=
      step1_germ_scaleV (hrH0 k) (hρe0 k) ((hρe32 k).trans (by norm_num)) hHe_cd' (hHe0 k) (hHe_bij k) (hAe_bij k)
        (fun u hu0 huH => hHe_ax k u hu0 (huH.trans_le (min_le_right _ _)))
    obtain ⟨b_q, sgnV1, r, ρ, wScale, U_euc, φ_euc,
      hr0, hrs, hre, hrH4, hρ0, hρl, hρH4, hw0, hwM, -, hUe_open, hφ_cd, hφ_bij, hφ_inj,
      hdom, hout, hin, hbox, hdisj_s, hdisj_e⟩ :=
      exists_matched_tubeNeck4D_disj zero_lt_one (hδbox0 k) (hδbox0 k) (hrH0 k)
        (div_pos (hrms0 k) (by norm_num : (0 : ℝ) < 3)) (div_pos (hrme0 k) (by norm_num : (0 : ℝ) < 3)) (hρloc0 k)
        hHs_cd' (hHs0 k) (hHs_bij k) (hAs_bij k)
        (fun u hu0 huH => hHs_ax k u hu0 (huH.trans_le (min_le_left _ _)))
        hHeth_cd hHeth0 hHeth_bij hAeth_bij hHeth_ax
    exact ⟨b_q, sgnV1, r, ρ, wScale, U_euc, φ_euc,
      hr0, hrs, hre, hrH4, hρ0, hρl, hρH4, hw0, hwM, hUe_open, hφ_cd, hφ_bij, hφ_inj,
      hdom, hout, hin, hbox, hdisj_s, hdisj_e⟩
  choose b_q sgnV1 r_k ρ_k wScale U_euc φ_euc
    hrk0 hrk_s hrk_e hrk_H hρk0 hρk_loc hρk_H hwk0 hwk_max
    hUe_open hφe_cd hφe_bij hφe_inj hφe_dom hφe_out hφe_in hφe_box hφe_disj_s hφe_disj_e using hTube_ex
  let U_tube (k : Fin m) : Set Euc4 := U_euc k ∩ φ_euc k ⁻¹' U_Ψ k
  let φ_tube (k : Fin m) : Euc4 → M := Ψ k ∘ φ_euc k
  have hLve_apply (k : Fin m) (w : Euc4) :
      L_ve k w = euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, ρ_e_thin k • (euc4ToEuc2Prod w).2) := rfl
  have hDe_th_ext (k : Fin m) (w : Euc4) : (D_e_th k).disc.extMap w = (D_e k).disc.extMap (L_ve k w) := by
    rw [hLve_apply]
    change (D_e k).disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1,
      WithLp.toLp 2 ![ρ_e_thin k * (euc4ToEuc2Prod w).2 0, Real.sin 0 + ρ_e_thin k * (euc4ToEuc2Prod w).2 1])) = _
    congr 1; rw [Real.sin_zero, zero_add]
    apply congrArg euc2ProdToEuc4; refine Prod.ext rfl ?_
    ext i; fin_cases i <;> simp
  have hNorm_ball (k : Fin m) {u v : Euc2} (hu : ‖u‖ ≤ r_H k / 2) (hv : ‖v‖ ≤ ρ_k k) :
      euc2ProdToEuc4 (u, v) ∈ Metric.ball (0 : Euc4) (r_H k) := by
    rw [Metric.mem_ball, dist_zero_right]
    have hle : ‖euc2ProdToEuc4 (u, v)‖ ≤ ‖u‖ + ‖v‖ := by
      have hsq : ‖euc2ProdToEuc4 (u, v)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, euc2_norm_sq_expand, euc2_norm_sq_expand, Fin.sum_univ_four]
        simp only [euc2ProdToEuc4, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3,
          Real.norm_eq_abs, sq_abs]
        ring
      nlinarith [norm_nonneg (euc2ProdToEuc4 (u, v)), norm_nonneg u, norm_nonneg v]
    linarith [hρk_H k, hrH0 k]
  -- Assemble all conclusions cleanly!
  refine ⟨b_q, sgnV1, r_k, r_mid_s, r_mid_e, ρ_k, ρ_e_thin, wScale, hρe0, hρe32, U_tube, φ_tube,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact ⟨hrk0 k, by linarith [hrk_s k, hrms0 k], min_le_left _ _,
      by linarith [hrk_e k, hrme0 k], (min_le_left _ _).trans_lt (by norm_num),
      hρk0 k, (hρk_loc k).trans (hρloc1 k), hwk0 k, hwk_max k⟩
  · intro k; exact (hφe_cd k).continuousOn.isOpen_inter_preimage (hUe_open k) (hUΨ_open k)
  · intro k; rintro _ ⟨z, ⟨hz1, hz2, hz3⟩, rfl⟩
    have hbd := hφe_box k z (by linarith) (by linarith) (by linarith)
    exact ⟨hφe_dom k z (by linarith) (by linarith) (by linarith), (hδbox_sub k _ hbd.2.1 hbd.2.2.1 hbd.2.2.2).1⟩
  · intro k; exact (hΨ_cd k).comp ((hφe_cd k).mono inter_subset_left).contMDiffOn fun _ hw => hw.2
  · intro k w hw
    have h1 : DifferentiableAt ℝ (chartAt Euc4 (Ψ k (φ_euc k w)) ∘ Ψ k) (φ_euc k w) := by
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (Ψ k (φ_euc k w))) (Ψ k (φ_euc k w)) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact ((hch.comp _ ((hΨ_cd k).contMDiffAt ((hUΨ_open k).mem_nhds hw.2))).contDiffAt).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (φ_euc k) w := ((hφe_cd k).contDiffAt ((hUe_open k).mem_nhds hw.1)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (Ψ k (φ_euc k w)) ∘ Ψ k) ∘ φ_euc k) w)
    rw [fderiv_comp w h1 h2]
    exact (hΨ_bij k (φ_euc k w) hw.2).comp (hφe_bij k w hw.1)
  · intro k; rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ hEq
    have hb₁ := hφe_box k z₁ (by linarith [hz₁.1]) (by linarith [hz₁.2.1]) (by linarith [hz₁.2.2])
    have hb₂ := hφe_box k z₂ (by linarith [hz₂.1]) (by linarith [hz₂.2.1]) (by linarith [hz₂.2.2])
    exact hφe_inj k (hφe_dom k z₁ (by linarith [hz₁.1]) (by linarith [hz₁.2.1]) (by linarith [hz₁.2.2]))
      (hφe_dom k z₂ (by linarith [hz₂.1]) (by linarith [hz₂.2.1]) (by linarith [hz₂.2.2]))
      (hΨ_inj k (hδbox_sub k _ hb₁.2.1 hb₁.2.2.1 hb₁.2.2.2).1 (hδbox_sub k _ hb₂.2.1 hb₂.2.2.1 hb₂.2.2.2).1 hEq)
  · intro k z hz1 hz2
    have hEq := hφe_out k (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2 (by linarith) (by linarith) (by linarith)
    rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hEq
    change Ψ k (φ_euc k (tubeNeck4D 1 1 (wScale k) z)) = _
    rw [hEq]
    have hball : euc2ProdToEuc4 (r_k k • (euc4ToEuc2Prod z).1, ρ_k k • (euc4ToEuc2Prod z).2) ∈
        Metric.ball (0 : Euc4) (r_Hs k) :=
      Metric.ball_subset_ball (min_le_left _ _) (hNorm_ball k
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hrk0 k), hz1, mul_one]; linarith [hrk_H k, hrH0 k])
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρk0 k)]; nlinarith [hρk0 k]))
    rw [(hHs_eq k _ hball).2]
    congr 1; ext i; fin_cases i <;> simp [euc2ProdToEuc4, add_comm]
  · intro k z hz1 hz2
    have hEq := hφe_in k (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2 (by linarith) (by linarith) (by linarith)
    rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hEq
    have h2eq : ((3 / 2 - ‖(euc4ToEuc2Prod z).1‖) * ‖(euc4ToEuc2Prod z).1‖⁻¹) = (2 : ℝ) := by rw [hz1]; norm_num
    rw [h2eq] at hEq
    change Ψ k (φ_euc k (tubeNeck4D 1 1 (wScale k) z)) = _
    rw [hEq, hDe_th_ext k]
    have hball : euc2ProdToEuc4 (r_k k • tgReflX2D (b_q k) ((2 : ℝ) • (euc4ToEuc2Prod z).1),
        ρ_k k • tgReflY2D (sgnV1 k) (tgReflX2D false (euc4ToEuc2Prod z).2)) ∈ Metric.ball (0 : Euc4) (r_H k) :=
      hNorm_ball k
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hrk0 k), tgReflX2D_norm, norm_smul, Real.norm_eq_abs,
              abs_of_pos (by norm_num : (0 : ℝ) < 2), hz1]; linarith [hrk_H k, hrH0 k])
        (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρk0 k), tgReflY2D_norm, tgReflX2D_norm]; nlinarith [hρk0 k])
    have hLv_ball : L_ve k _ ∈ Metric.ball (0 : Euc4) (r_He k) :=
      Metric.ball_subset_ball (min_le_right _ _) ((step1_germ_scaleV (hrH0 k) (hρe0 k) ((hρe32 k).trans (by norm_num))
        ((hHe_cd k).mono (Metric.ball_subset_ball (min_le_right _ _))) (hHe0 k) (hHe_bij k) (hAe_bij k)
        (fun u hu0 huH => hHe_ax k u hu0 (huH.trans_le (min_le_right _ _)))).1 _ hball)
    exact (hHe_eq k _ hLv_ball).2
  · intro k; rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hbd := hφe_box k z (by linarith [hz.1]) (by linarith [hz.2.1]) (by linarith [hz.2.2])
    obtain ⟨hU, hW⟩ := hδbox_sub k _ hbd.2.1 hbd.2.2.1 hbd.2.2.2
    have hTh : Ψ k (φ_euc k (tubeNeck4D 1 1 (wScale k) z)) ∈
        S_B.baseMap '' (handleToEuc4 '' puncturedDiscBase S_B.toThickened.genus S_B.genus_pos) :=
      ⟨_, hUΨ_sub_base k ⟨_, hU, rfl⟩, rfl⟩
    have hNotB : Ψ k (φ_euc k (tubeNeck4D 1 1 (wScale k) z)) ∉ Set.range b_B.map := by
      rintro ⟨pa, hpa⟩
      have hpa_pb : pa.1 ∈ puncturedDiscBase g hg := fun l => by
        by_contra hlt; push Not at hlt
        have := punctureBall_norm_lt_quarter hg l hlt.le
        have h1 : ‖(pa.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp pa.2
        linarith
      have hEq_base : S_B.baseMap (L_st k (φ_euc k (tubeNeck4D 1 1 (wScale k) z))) =
          S_B.baseMap (handleToEuc4 pa.1) := hpa.symm.trans (S_B.agrees_b pa).symm
      have hEq4 := S_B.injOn_base (hUΨ_sub_base k ⟨_, hU, rfl⟩) ⟨pa.1, hpa_pb, rfl⟩ hEq_base
      have hfst : Φ_st k (euc4ToEuc2Prod (φ_euc k (tubeNeck4D 1 1 (wScale k) z))).2 = (pa.1.1 : Euc2) := by
        simpa [L_st, handleToEuc4] using congrArg (fun w : Euc4 => (euc4ToEuc2Prod w).1) hEq4
      have hlt1 : ‖Φ_st k (euc4ToEuc2Prod (φ_euc k (tubeNeck4D 1 1 (wScale k) z))).2‖ < 1 := hU.2.1
      rw [hfst, mem_sphere_zero_iff_norm.mp pa.2] at hlt1
      exact lt_irrefl 1 hlt1
    exact ⟨⟨hW.1.1.2, hTh⟩, fun h => h.elim (fun h1 => h1.elim (hΨ_not_core k _ hU hbd.1) hW.1.2) hNotB⟩
  · intro k₁ k₂ hne; rw [Set.disjoint_left]
    rintro y ⟨_, ⟨z₁, hz₁, rfl⟩, rfl⟩ ⟨_, ⟨z₂, hz₂, rfl⟩, hEq⟩
    have hb₁ := hφe_box k₁ z₁ (by linarith [hz₁.1]) (by linarith [hz₁.2.1]) (by linarith [hz₁.2.2])
    have hb₂ := hφe_box k₂ z₂ (by linarith [hz₂.1]) (by linarith [hz₂.2.1]) (by linarith [hz₂.2.2])
    have hW₁ := (hδbox_sub k₁ _ hb₁.2.1 hb₁.2.2.1 hb₁.2.2.2).2.1.1.1
    have hW₂ := (hδbox_sub k₂ _ hb₂.2.1 hb₂.2.2.1 hb₂.2.2.2).2.1.1.1
    change Ψ k₂ (φ_euc k₂ (tubeNeck4D 1 1 (wScale k₂) z₂)) = Ψ k₁ (φ_euc k₁ (tubeNeck4D 1 1 (wScale k₁) z₁)) at hEq
    rw [hEq] at hW₂
    exact Set.disjoint_left.mp (hVsep_pw hne) hW₁ hW₂
  · intro k i u v hu hv hrk_ge hρ_le
    let pH : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu⟩, ⟨v, mem_closedBall_zero_iff.mpr hv⟩)
    have hEq_fr : (C_fam i).disc.extMap (euc2ProdToEuc4 (u, v)) = (C_fam i).disc.framing pH :=
      (C_fam i).disc.extMap_eq pH
    have hnot_W_if : ∀ (y : M), y ∈ B_bad k → ∀ z : Euc4, 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ →
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → φ_tube k (tubeNeck4D 1 1 (wScale k) z) ≠ y :=
      fun y hy z hz1 hz2 hz3 hEq => by
        have hbd := hφe_box k z (by linarith) (by linarith) (by linarith)
        have hnot := (hδbox_sub k _ hbd.2.1 hbd.2.2.1 hbd.2.2.2).2.2
        change Ψ k (φ_euc k (tubeNeck4D 1 1 (wScale k) z)) = y at hEq
        exact hnot (hEq.symm ▸ hy)
    by_cases hFar : ∀ j : Fin m, own j = i → r_0 j ≤ ‖u - (x_s j : Euc2)‖
    · have hInB : (C_fam i).disc.extMap (euc2ProdToEuc4 (u, v)) ∈ B_bad k := by
        rw [hEq_fr]; exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i, ⟨pH, hFar, rfl⟩⟩)))
      exact ⟨fun _ hmem => by rcases hmem with ⟨_, ⟨z, hz, rfl⟩, hEq⟩; exact hnot_W_if _ hInB z hz.1 hz.2.1 hz.2.2 hEq,
        fun _ hmem => by rcases hmem with ⟨_, ⟨z, hz, rfl⟩, hEq⟩; exact hnot_W_if _ hInB z hz.1 hz.2.1.le hz.2.2 hEq⟩
    · push Not at hFar; obtain ⟨j, hj_own, hj_lt⟩ := hFar
      have hj_v : ‖v‖ ≤ ρ_loc j := (hρ_le j hj_own hj_lt.le).trans (hρk_loc j)
      by_cases hjk : j = k
      · subst hjk
        refine ⟨fun hne => absurd hj_own hne, fun _ hmem => ?_⟩
        rcases hmem with ⟨_, ⟨z, hz, rfl⟩, hEq⟩
        by_cases hmid : r_mid_s j ≤ ‖u - (x_s j : Euc2)‖
        · have hInB : (C_fam i).disc.extMap (euc2ProdToEuc4 (u, v)) ∈ B_bad j := by
            rw [hEq_fr, ← hj_own]; exact Or.inl (Or.inr ⟨pH, ⟨⟨hmid, hj_lt.le⟩, hj_v⟩, rfl⟩)
          exact hnot_W_if _ hInB z hz.1 hz.2.1.le hz.2.2 hEq
        · push Not at hmid
          have hball : euc2ProdToEuc4 (u - (x_s j : Euc2), v) ∈ Metric.ball (0 : Euc4) (r_Hs j) :=
            Metric.ball_subset_ball (min_le_left _ _) (hNorm_ball j (hmid.le.trans (min_le_right _ _)) (hρ_le j hj_own hj_lt.le))
          have hHs_pt := hHs_eq j _ hball
          have hsh : euc2ProdToEuc4 (u - (x_s j : Euc2), v) + euc2ProdToEuc4 ((x_s j).1, 0) = euc2ProdToEuc4 (u, v) := by
            ext l; fin_cases l <;> simp [euc2ProdToEuc4]
          rw [hsh, hj_own] at hHs_pt
          have hbd := hφe_box j z (by linarith [hz.1]) (by linarith [hz.2.1]) (by linarith [hz.2.2])
          have hEqΨ : Ψ j (φ_euc j (tubeNeck4D 1 1 (wScale j) z)) = Ψ j (H_s j (euc2ProdToEuc4 (u - (x_s j : Euc2), v))) :=
            hEq.trans hHs_pt.2.symm
          have hEqEuc := hΨ_inj j (hδbox_sub j _ hbd.2.1 hbd.2.2.1 hbd.2.2.2).1 hHs_pt.1 hEqΨ
          rw [← euc2ProdToEuc4_euc4ToEuc2Prod z] at hEqEuc
          exact hφe_disj_s j (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2 (u - (x_s j : Euc2)) v
            hz.1 hz.2.1 hz.2.2 (hrk_ge j hj_own) (hmid.le.trans (min_le_right _ _)) (hρ_le j hj_own hj_lt.le) hEqEuc
      · have hInB : (C_fam i).disc.extMap (euc2ProdToEuc4 (u, v)) ∈ B_bad k := by
          rw [hEq_fr, ← hj_own]; exact Or.inr (mem_iUnion₂.mpr ⟨j, hjk, ⟨pH, ⟨hj_lt.le, hj_v⟩, rfl⟩⟩)
        exact ⟨fun _ hmem => by rcases hmem with ⟨_, ⟨z, hz, rfl⟩, hEq⟩; exact hnot_W_if _ hInB z hz.1 hz.2.1 hz.2.2 hEq,
          fun _ hmem => by rcases hmem with ⟨_, ⟨z, hz, rfl⟩, hEq⟩; exact hnot_W_if _ hInB z hz.1 hz.2.1.le hz.2.2 hEq⟩
  · intro k₁ k₂ hne; rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ hD
    have hbd := hφe_box k₁ z (by linarith [hz.1]) (by linarith [hz.2.1]) (by linarith [hz.2.2])
    exact (hδbox_sub k₁ _ hbd.2.1 hbd.2.2.1 hbd.2.2.2).2.2
      (Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion₂.mpr ⟨k₂, hne.symm, hD⟩)))))
  · intro k; rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨p, hp, hEq⟩
    have hbd := hφe_box k z (by linarith [hz.1]) (by linarith [hz.2.1]) (by linarith [hz.2.2])
    rcases hp with ⟨hp_lo, hp_hi, hp_v⟩ | hp_far
    · have hball : handleToEuc4 p ∈ Metric.ball (0 : Euc4) (r_H k) :=
        hNorm_ball k (hp_hi.trans (min_le_right _ _)) hp_v
      have hLv_ball : L_ve k (handleToEuc4 p) ∈ Metric.ball (0 : Euc4) (r_He k) :=
        Metric.ball_subset_ball (min_le_right _ _) ((step1_germ_scaleV (hrH0 k) (hρe0 k) ((hρe32 k).trans (by norm_num))
          ((hHe_cd k).mono (Metric.ball_subset_ball (min_le_right _ _))) (hHe0 k) (hHe_bij k) (hAe_bij k)
          (fun u hu0 huH => hHe_ax k u hu0 (huH.trans_le (min_le_right _ _)))).1 _ hball)
      have hHe_pt := hHe_eq k _ hLv_ball
      have hEqΨ : Ψ k (φ_euc k (tubeNeck4D 1 1 (wScale k) z)) =
          Ψ k (euc2ProdToEuc4 (0, WithLp.toLp 2 ![1, 0]) + H_e_th k (handleToEuc4 p)) := by
        rw [hHe_pt.2, ← hDe_th_ext k, (D_e_th k).disc.extMap_eq]; exact hEq.symm
      have hEqEuc := hΨ_inj k (hδbox_sub k _ hbd.2.1 hbd.2.2.1 hbd.2.2.2).1 hHe_pt.1 hEqΨ
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z] at hEqEuc
      exact hφe_disj_e k (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2 p.1.1 p.2.1
        hz.1 hz.2.1 hz.2.2 hp_lo (hp_hi.trans (min_le_right _ _)) hp_v hEqEuc
    · exact (hδbox_sub k _ hbd.2.1 hbd.2.2.1 hbd.2.2.2).2.2
        (Or.inl (Or.inl (Or.inl (Or.inr ⟨p, hp_far, hEq⟩))))
  · intro k; rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨p, hp, hEq⟩
    have hbd := hφe_box k z (by linarith [hz.1]) (by linarith [hz.2.1]) (by linarith [hz.2.2])
    rcases hp with ⟨hp_lo, hp_hi, hp_v⟩ | hp_far
    · rcases lt_or_eq_of_le hz.1 with hgt | heq
      · have hball : handleToEuc4 p ∈ Metric.ball (0 : Euc4) (r_H k) :=
          hNorm_ball k (hp_hi.trans (min_le_right _ _)) hp_v
        have hLv_ball : L_ve k (handleToEuc4 p) ∈ Metric.ball (0 : Euc4) (r_He k) :=
          Metric.ball_subset_ball (min_le_right _ _) ((step1_germ_scaleV (hrH0 k) (hρe0 k) ((hρe32 k).trans (by norm_num))
            ((hHe_cd k).mono (Metric.ball_subset_ball (min_le_right _ _))) (hHe0 k) (hHe_bij k) (hAe_bij k)
            (fun u hu0 huH => hHe_ax k u hu0 (huH.trans_le (min_le_right _ _)))).1 _ hball)
        have hHe_pt := hHe_eq k _ hLv_ball
        have hEqΨ : Ψ k (φ_euc k (tubeNeck4D 1 1 (wScale k) z)) =
            Ψ k (euc2ProdToEuc4 (0, WithLp.toLp 2 ![1, 0]) + H_e_th k (handleToEuc4 p)) := by
          rw [hHe_pt.2, ← hDe_th_ext k, (D_e_th k).disc.extMap_eq]; exact hEq.symm
        have hEqEuc := hΨ_inj k (hδbox_sub k _ hbd.2.1 hbd.2.2.1 hbd.2.2.2).1 hHe_pt.1 hEqΨ
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod z] at hEqEuc
        exact hφe_disj_e k (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2 p.1.1 p.2.1
          hgt hz.2.1 hz.2.2 hp_lo.le (hp_hi.trans (min_le_right _ _)) hp_v hEqEuc
      · -- At `‖z.1‖ = 1 / 2`: `φ_tube k (tubeNeck4D ... z)` lies on `‖u_D‖ = r_k k`, whereas `r_k k < ‖p.1‖`!
        have hEq_in := hφe_in k (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2 (by linarith [heq]) (by linarith [heq]) (by linarith [hz.2.2])
        rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hEq_in
        have h2eq : ((3 / 2 - ‖(euc4ToEuc2Prod z).1‖) * ‖(euc4ToEuc2Prod z).1‖⁻¹) = (2 : ℝ) := by rw [← heq]; norm_num
        rw [h2eq] at hEq_in
        let u_in : Euc2 := r_k k • tgReflX2D (b_q k) ((2 : ℝ) • (euc4ToEuc2Prod z).1)
        let v_in : Euc2 := ρ_k k • tgReflY2D (sgnV1 k) (tgReflX2D false (euc4ToEuc2Prod z).2)
        have hu_in_norm : ‖u_in‖ = r_k k := by
          dsimp [u_in]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hrk0 k), tgReflX2D_norm, norm_smul,
            Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← heq]; ring
        have hv_in_norm : ‖v_in‖ ≤ ρ_k k := by
          dsimp [v_in]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρk0 k), tgReflY2D_norm, tgReflX2D_norm]
          nlinarith [hρk0 k, hz.2.2]
        have hball : euc2ProdToEuc4 (u_in, v_in) ∈ Metric.ball (0 : Euc4) (r_H k) :=
          hNorm_ball k (by rw [hu_in_norm]; linarith [hrk_H k, hrH0 k]) hv_in_norm
        have hLv_ball : L_ve k (euc2ProdToEuc4 (u_in, v_in)) ∈ Metric.ball (0 : Euc4) (r_He k) :=
          Metric.ball_subset_ball (min_le_right _ _) ((step1_germ_scaleV (hrH0 k) (hρe0 k) ((hρe32 k).trans (by norm_num))
            ((hHe_cd k).mono (Metric.ball_subset_ball (min_le_right _ _))) (hHe0 k) (hHe_bij k) (hAe_bij k)
            (fun u hu0 huH => hHe_ax k u hu0 (huH.trans_le (min_le_right _ _)))).1 _ hball)
        have hD_eq : (D_e_th k).disc.framing p = (D_e_th k).disc.extMap (euc2ProdToEuc4 (u_in, v_in)) := by
          rw [hEq, hDe_th_ext k]; change Ψ k (φ_euc k (tubeNeck4D 1 1 (wScale k) z)) = _
          rw [hEq_in]; exact (hHe_eq k _ hLv_ball).2
        let q_in : StandardHandle :=
          (⟨u_in, mem_closedBall_zero_iff.mpr (by rw [hu_in_norm]; linarith [hrk_e k, hrme0 k, min_le_left (1 / 2 : ℝ) (r_H k / 2)])⟩,
           ⟨v_in, mem_closedBall_zero_iff.mpr (hv_in_norm.trans ((hρk_loc k).trans (hρloc1 k)))⟩)
        have hDe_th_inj : Set.InjOn (D_e_th k).disc.framing Set.univ := fun a _ b _ hab => by
          rw [← (D_e_th k).disc.extMap_eq a, ← (D_e_th k).disc.extMap_eq b, hDe_th_ext k, hDe_th_ext k] at hab
          let mkQ : StandardHandle → StandardHandle := fun s =>
            (s.1, ⟨ρ_e_thin k • s.2.1, mem_closedBall_zero_iff.mpr (by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρe0 k)]; nlinarith [hρe0 k, hρe32 k, mem_closedBall_zero_iff.mp s.2.2])⟩)
          have hm (s : StandardHandle) : L_ve k (handleToEuc4 s) = handleToEuc4 (mkQ s) := by
            rw [hLve_apply, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
          rw [hm a, hm b, (D_e k).disc.extMap_eq, (D_e k).disc.extMap_eq] at hab
          have heqQ := hDe_inj k (mem_univ _) (mem_univ _) hab
          have h1 : a.1 = b.1 := by simpa [mkQ] using congrArg Prod.fst heqQ
          have h2 : ρ_e_thin k • a.2.1 = ρ_e_thin k • b.2.1 := by
            simpa [mkQ] using congrArg (fun x : StandardHandle => (x.2 : Euc2)) heqQ
          exact Prod.ext h1 (Subtype.ext (smul_right_injective Euc2 (hρe0 k).ne' h2))
        change (D_e_th k).disc.framing p = (D_e_th k).disc.extMap (handleToEuc4 q_in) at hD_eq
        rw [(D_e_th k).disc.extMap_eq q_in] at hD_eq
        have hpq := hDe_th_inj (mem_univ _) (mem_univ _) hD_eq
        have hn : ‖(p.1 : Euc2)‖ = r_k k := by
          rw [show (p.1 : Euc2) = u_in from congrArg (fun x : StandardHandle => (x.1 : Euc2)) hpq, hu_in_norm]
        linarith
    · exact (hδbox_sub k _ hbd.2.1 hbd.2.2.1 hbd.2.2.2).2.2
        (Or.inl (Or.inl (Or.inl (Or.inr ⟨p, hp_far, hEq⟩))))
  · intro k u v hlo hhi hv
    let u' : Euc2 := (r_k k)⁻¹ • (u - (x_s k : Euc2))
    let v' : Euc2 := (ρ_k k)⁻¹ • v
    have hu'_norm : ‖u'‖ = (r_k k)⁻¹ * ‖u - (x_s k : Euc2)‖ := by
      dsimp [u']; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hrk0 k)]
    have hu'_lo : 1 ≤ ‖u'‖ := by rw [hu'_norm, inv_mul_eq_div, one_le_div (hrk0 k)]; exact hlo
    have hu'_hi : ‖u'‖ ≤ 129 / 128 := by rw [hu'_norm, inv_mul_eq_div, div_le_iff₀ (hrk0 k)]; exact hhi
    have hv'_le : ‖v'‖ ≤ 1 := by
      dsimp [v']; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hρk0 k), inv_mul_eq_div, div_le_one (hρk0 k)]; exact hv
    have hEq := hφe_out k u' v' (by linarith) hu'_hi (by linarith)
    have hbd := hφe_box k (euc2ProdToEuc4 (u', v'))
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
    have hru : r_k k • u' = u - (x_s k : Euc2) := by
      dsimp [u']; rw [smul_smul, mul_inv_cancel₀ (hrk0 k).ne', one_smul]
    have hrv : ρ_k k • v' = v := by
      dsimp [v']; rw [smul_smul, mul_inv_cancel₀ (hρk0 k).ne', one_smul]
    have hball : euc2ProdToEuc4 (r_k k • u', ρ_k k • v') ∈ Metric.ball (0 : Euc4) (r_Hs k) :=
      Metric.ball_subset_ball (min_le_left _ _) (hNorm_ball k
        (by rw [hru]; linarith [hrk_H k, hrH0 k]) (by rw [hrv]; exact hv))
    obtain ⟨hU, hW⟩ := hδbox_sub k _ hbd.2.1 hbd.2.2.1 hbd.2.2.2
    have hpt : (C_fam (own k)).disc.extMap (euc2ProdToEuc4 (u, v)) =
        Ψ k (φ_euc k (tubeNeck4D 1 1 (wScale k) (euc2ProdToEuc4 (u', v')))) := by
      rw [hEq, (hHs_eq k _ hball).2, hru, hrv]
      congr 1; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    rw [hpt]; exact ⟨hW.1.1.2, fun h => h.elim (hΨ_not_core k _ hU hbd.1) hW.1.2⟩
  · intro k u v hlo hhi hv
    have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le (hrk0 k) hlo
    let t : ℝ := ‖u‖ / r_k k
    have ht_lo : 1 ≤ t := (one_le_div (hrk0 k)).mpr hlo
    have ht_hi : t ≤ 129 / 128 := (div_le_iff₀ (hrk0 k)).mpr hhi
    let u' : Euc2 := ((3 / 2 - t) / ‖u‖) • tgReflX2D (b_q k) u
    let v' : Euc2 := (ρ_k k)⁻¹ • tgReflX2D false (tgReflY2D (sgnV1 k) v)
    have hu'_norm : ‖u'‖ = 3 / 2 - t := by
      dsimp [u']; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hu_pos),
        tgReflX2D_norm, div_mul_cancel₀ _ hu_pos.ne']
    have hv'_le : ‖v'‖ ≤ 1 := by
      dsimp [v']; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hρk0 k),
        tgReflX2D_norm, tgReflY2D_norm, inv_mul_eq_div, div_le_one (hρk0 k)]; exact hv
    have hEq := hφe_in k u' v' (by rw [hu'_norm]; linarith) (by rw [hu'_norm]; linarith) (by linarith)
    have hbd := hφe_box k (euc2ProdToEuc4 (u', v'))
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hu'_norm]; linarith)
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hu'_norm]; linarith)
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
    have hru : r_k k • tgReflX2D (b_q k) (((3 / 2 - ‖u'‖) * ‖u'‖⁻¹) • u') = u := by
      have hsc : (3 / 2 - ‖u'‖) * ‖u'‖⁻¹ * ((3 / 2 - t) / ‖u‖) = (r_k k)⁻¹ := by
        have hne : 3 / 2 - t ≠ 0 := by linarith [ht_hi]
        rw [hu'_norm, show 3 / 2 - (3 / 2 - t) = t by ring, mul_assoc,
          inv_mul_eq_div, div_mul_div_comm, mul_div_cancel₀ _ hu_pos.ne',
          mul_comm (r_k k), ← div_div, div_self hne, one_div]
      dsimp only [u']; rw [smul_smul, hsc, map_smul, tgReflX2D_invol, smul_smul, mul_inv_cancel₀ (hrk0 k).ne', one_smul]
    have hrv : ρ_k k • tgReflY2D (sgnV1 k) (tgReflX2D false v') = v := by
      dsimp only [v']; rw [map_smul, map_smul, tgReflX2D_invol, tgReflY2D_invol, smul_smul,
        mul_inv_cancel₀ (hρk0 k).ne', one_smul]
    rw [hru, hrv] at hEq
    have hball : euc2ProdToEuc4 (u, v) ∈ Metric.ball (0 : Euc4) (r_H k) :=
      hNorm_ball k (by linarith [hrk_H k, hrH0 k]) hv
    have hLv_ball : L_ve k (euc2ProdToEuc4 (u, v)) ∈ Metric.ball (0 : Euc4) (r_He k) :=
      Metric.ball_subset_ball (min_le_right _ _) ((step1_germ_scaleV (hrH0 k) (hρe0 k) ((hρe32 k).trans (by norm_num))
        ((hHe_cd k).mono (Metric.ball_subset_ball (min_le_right _ _))) (hHe0 k) (hHe_bij k) (hAe_bij k)
        (fun u hu0 huH => hHe_ax k u hu0 (huH.trans_le (min_le_right _ _)))).1 _ hball)
    obtain ⟨hU, hW⟩ := hδbox_sub k _ hbd.2.1 hbd.2.2.1 hbd.2.2.2
    have hpt : (D_e_th k).disc.extMap (euc2ProdToEuc4 (u, v)) =
        Ψ k (φ_euc k (tubeNeck4D 1 1 (wScale k) (euc2ProdToEuc4 (u', v')))) := by
      rw [hEq, hDe_th_ext k]; exact ((hHe_eq k _ hLv_ball).2).symm
    rw [hpt]; exact ⟨hW.1.1.2, fun h => h.elim (hΨ_not_core k _ hU hbd.1) hW.1.2⟩
  · intro k p hp
    rw [← (D_e_th k).disc.extMap_eq, hDe_th_ext k, hLve_apply, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    let q : StandardHandle :=
      (p.1, ⟨ρ_e_thin k • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρe0 k)]
        nlinarith [hρe0 k, hρe32 k, mem_closedBall_zero_iff.mp p.2.2])⟩)
    change (D_e k).disc.extMap (handleToEuc4 q) ∉ S_B.toThickened.coreSurface
    rw [(D_e k).disc.extMap_eq q]
    exact hρe_far k q hp (by
      change ‖ρ_e_thin k • p.2.1‖ ≤ ρ_e_thin k
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρe0 k)]
      nlinarith [hρe0 k, mem_closedBall_zero_iff.mp p.2.2])

end UnifiedBaseTubing

end Poincare4DModern.Core
