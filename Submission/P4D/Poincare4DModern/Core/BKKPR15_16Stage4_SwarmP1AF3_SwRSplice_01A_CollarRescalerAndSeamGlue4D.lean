/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02_TwoHitFingerPushAndExteriorDonor_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Final-Mile Upstream Splice Part A (`SwRSplice_01A`): Collar Rescaler & Chord-Seam Gluing
(`BKKPR15_16Stage4_SwarmP1AF3_SwRSplice_01A_CollarRescalerAndSeamGlue4D`)
Strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

/-! ## Section 1: Monotone Smooth Collar Rescaler `swRSpliceCollarMap` -/

section CollarRescaler

def swRSpliceScale (r : ℝ) : ℝ :=
  2 + 2 * Real.smoothTransition ((r - 17 / 64) / (5 / 64))

def swRSpliceCollarMap (w : Euc4) : Euc4 :=
  euc2ProdToEuc4 (swRSpliceScale ‖euc4FstCLM w‖ • euc4FstCLM w, euc4SndCLM w)

def swRSpliceRefl4D (b_q : Bool) : Euc4 →L[ℝ] Euc4 :=
  euc2ProdToEuc4CLM.comp (((tgReflX2D b_q).comp euc4FstCLM).prod euc4SndCLM)

lemma swRSpliceRefl4D_apply (b_q : Bool) (z : Euc4) :
    swRSpliceRefl4D b_q z = euc2ProdToEuc4 (tgReflX2D b_q (euc4FstCLM z), euc4SndCLM z) := rfl

lemma swRSpliceRefl4D_invol (b_q : Bool) (z : Euc4) :
    swRSpliceRefl4D b_q (swRSpliceRefl4D b_q z) = z := by
  rw [swRSpliceRefl4D_apply, swRSpliceRefl4D_apply]
  have h1 : euc4FstCLM (euc2ProdToEuc4 (tgReflX2D b_q (euc4FstCLM z), euc4SndCLM z)) =
      tgReflX2D b_q (euc4FstCLM z) := by ext i; fin_cases i <;> rfl
  have h2 : euc4SndCLM (euc2ProdToEuc4 (tgReflX2D b_q (euc4FstCLM z), euc4SndCLM z)) =
      euc4SndCLM z := by ext i; fin_cases i <;> rfl
  rw [h1, h2, tgReflX2D_invol]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

lemma swRSpliceRefl4D_bijective (b_q : Bool) : Function.Bijective (swRSpliceRefl4D b_q) :=
  ⟨Function.LeftInverse.injective (swRSpliceRefl4D_invol b_q),
   Function.RightInverse.surjective (swRSpliceRefl4D_invol b_q)⟩

lemma swRSpliceRefl4D_fst_norm (b_q : Bool) (z : Euc4) :
    ‖(euc4ToEuc2Prod (swRSpliceRefl4D b_q z)).1‖ = ‖(euc4ToEuc2Prod z).1‖ := by
  rw [swRSpliceRefl4D_apply, euc4ToEuc2Prod_euc2ProdToEuc4, tgReflX2D_norm]; rfl

lemma swRSpliceRefl4D_snd (b_q : Bool) (z : Euc4) :
    (euc4ToEuc2Prod (swRSpliceRefl4D b_q z)).2 = (euc4ToEuc2Prod z).2 := by
  rw [swRSpliceRefl4D_apply, euc4ToEuc2Prod_euc2ProdToEuc4]; rfl

lemma swRSpliceRefl4D_mem_annulus (b_q : Bool) {z : Euc4} (hz : z ∈ cdx25B_annulus) :
    swRSpliceRefl4D b_q z ∈ cdx25B_annulus :=
  ⟨by rw [swRSpliceRefl4D_fst_norm]; exact hz.1,
   by rw [swRSpliceRefl4D_fst_norm]; exact hz.2.1,
   by rw [swRSpliceRefl4D_snd]; exact hz.2.2⟩

lemma swRSpliceRefl4D_mem_openAnnulus (b_q : Bool) {z : Euc4} (hz : z ∈ cdx25B_openAnnulus) :
    swRSpliceRefl4D b_q z ∈ cdx25B_openAnnulus :=
  ⟨by rw [swRSpliceRefl4D_fst_norm]; exact hz.1,
   by rw [swRSpliceRefl4D_fst_norm]; exact hz.2.1,
   by rw [swRSpliceRefl4D_snd]; exact hz.2.2⟩

private lemma swRSplice_hasFDerivAt_norm_euc2 {u : Euc 2} (hu : u ≠ 0) :
    HasFDerivAt (fun x : Euc 2 => ‖x‖) (‖u‖⁻¹ • innerSL ℝ u) u := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hsq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hu_pos
  have hnsq_fd : HasFDerivAt (fun x : Euc 2 => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u := by
    have hEq : (fun x : Euc 2 => ‖x‖ ^ 2) = fun x => @inner ℝ (Euc 2) _ x x := funext fun x =>
      (real_inner_self_eq_norm_sq x).symm
    rw [hEq]
    refine ((hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)
    simp [real_inner_comm u v]; ring
  have hcomp := (Real.hasDerivAt_sqrt hsq_pos.ne').comp_hasFDerivAt u hnsq_fd
  have hEq_n : ((fun x : ℝ => Real.sqrt x) ∘ fun x : Euc 2 => ‖x‖ ^ 2) = fun x => ‖x‖ :=
    funext fun x => Real.sqrt_sq (norm_nonneg x)
  rw [hEq_n] at hcomp
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
    Real.sqrt_sq hu_pos.le]
  field_simp [hu_pos.ne']

lemma swRSpliceScale_contDiff : ContDiff ℝ ∞ swRSpliceScale :=
  contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))

lemma swRSpliceScale_eq_two {r : ℝ} (hr : r ≤ 17 / 64) : swRSpliceScale r = 2 := by
  unfold swRSpliceScale
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
  ring

lemma swRSpliceScale_eq_four {r : ℝ} (hr : 11 / 32 ≤ r) : swRSpliceScale r = 4 := by
  unfold swRSpliceScale
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).mpr (by linarith))]
  ring

lemma swRSpliceScale_bounds (r : ℝ) : 2 ≤ swRSpliceScale r ∧ swRSpliceScale r ≤ 4 := by
  have h0 := Real.smoothTransition.nonneg ((r - 17 / 64) / (5 / 64))
  have h1 := Real.smoothTransition.le_one ((r - 17 / 64) / (5 / 64))
  unfold swRSpliceScale; constructor <;> linarith

lemma swRSpliceScale_deriv_nonneg (r : ℝ) : 0 ≤ deriv swRSpliceScale r := by
  have hτ_diff : DifferentiableAt ℝ Real.smoothTransition ((r - 17 / 64) / (5 / 64)) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _
  have hlin : HasDerivAt (fun x : ℝ => (x - 17 / 64) / (5 / 64)) (1 / (5 / 64)) r :=
    ((hasDerivAt_id r).sub_const (17 / 64 : ℝ)).div_const (5 / 64 : ℝ)
  have hcomp : HasDerivAt (Real.smoothTransition ∘ fun x : ℝ => (x - 17 / 64) / (5 / 64))
      (deriv Real.smoothTransition ((r - 17 / 64) / (5 / 64)) * (1 / (5 / 64))) r :=
    hτ_diff.hasDerivAt.comp r hlin
  have hhd : HasDerivAt swRSpliceScale
      (2 * (deriv Real.smoothTransition ((r - 17 / 64) / (5 / 64)) * (1 / (5 / 64)))) r :=
    (hcomp.const_mul (2 : ℝ)).const_add (2 : ℝ)
  rw [hhd.deriv]
  have hnn := deriv_smoothTransition_nonneg ((r - 17 / 64) / (5 / 64))
  positivity

lemma swRSpliceScale_mul_strictMono : StrictMonoOn (fun r : ℝ => swRSpliceScale r * r) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
    (swRSpliceScale_contDiff.continuous.mul continuous_id).continuousOn ?_
  intro r hr
  rw [interior_Ioi] at hr
  have hrpos : 0 < r := hr
  have hd_sc : HasDerivAt swRSpliceScale (deriv swRSpliceScale r) r :=
    (swRSpliceScale_contDiff.differentiable (by simp) r).hasDerivAt
  have hd_mul : HasDerivAt (fun x : ℝ => swRSpliceScale x * x)
      (deriv swRSpliceScale r * r + swRSpliceScale r * 1) r := hd_sc.mul (hasDerivAt_id r)
  rw [hd_mul.deriv]
  have h1 := (swRSpliceScale_bounds r).1
  have h2 := swRSpliceScale_deriv_nonneg r
  nlinarith

lemma swRSpliceCollarMap_fst_norm (w : Euc4) :
    ‖(euc4ToEuc2Prod (swRSpliceCollarMap w)).1‖ =
      swRSpliceScale ‖(euc4ToEuc2Prod w).1‖ * ‖(euc4ToEuc2Prod w).1‖ := by
  unfold swRSpliceCollarMap
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
    Real.norm_of_nonneg (by linarith [(swRSpliceScale_bounds ‖euc4FstCLM w‖).1])]
  rfl

lemma swRSpliceCollarMap_snd (w : Euc4) :
    (euc4ToEuc2Prod (swRSpliceCollarMap w)).2 = (euc4ToEuc2Prod w).2 := by
  simp [swRSpliceCollarMap, euc4ToEuc2Prod_euc2ProdToEuc4]; rfl

lemma swRSpliceCollarMap_contDiffOn :
    ContDiffOn ℝ ∞ swRSpliceCollarMap {w : Euc4 | euc4FstCLM w ≠ 0} := fun w hw => by
  have hnorm : ContDiffAt ℝ ∞ (fun x : Euc4 => ‖euc4FstCLM x‖) w :=
    (contDiffAt_norm ℝ hw).comp w euc4FstCLM.contDiff.contDiffAt
  exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp w
    (((swRSpliceScale_contDiff.contDiffAt.comp w hnorm).smul
      euc4FstCLM.contDiff.contDiffAt).prodMk euc4SndCLM.contDiff.contDiffAt)).contDiffWithinAt

lemma swRSpliceCollarMap_injOn :
    Set.InjOn swRSpliceCollarMap {w : Euc4 | euc4FstCLM w ≠ 0} := by
  intro w₁ hw₁ w₂ hw₂ hEq
  have h1 : ‖(euc4ToEuc2Prod w₁).1‖ = ‖(euc4ToEuc2Prod w₂).1‖ := by
    have hn := congrArg (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) hEq
    rw [swRSpliceCollarMap_fst_norm, swRSpliceCollarMap_fst_norm] at hn
    exact swRSpliceScale_mul_strictMono.injOn (norm_pos_iff.mpr hw₁) (norm_pos_iff.mpr hw₂) hn
  have hfst := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) hEq
  have hsnd := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).2) hEq
  rw [swRSpliceCollarMap_snd, swRSpliceCollarMap_snd] at hsnd
  simp only [swRSpliceCollarMap, euc4ToEuc2Prod_euc2ProdToEuc4] at hfst
  have hsc_eq : swRSpliceScale ‖euc4FstCLM w₁‖ = swRSpliceScale ‖euc4FstCLM w₂‖ :=
    congrArg swRSpliceScale h1
  rw [hsc_eq] at hfst
  have hsc_ne : swRSpliceScale ‖euc4FstCLM w₂‖ ≠ 0 := by
    linarith [(swRSpliceScale_bounds ‖euc4FstCLM w₂‖).1]
  have hq : euc4FstCLM w₁ = euc4FstCLM w₂ := smul_right_injective (Euc 2) hsc_ne hfst
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod w₁, ← euc2ProdToEuc4_euc4ToEuc2Prod w₂]
  exact congrArg euc2ProdToEuc4 (Prod.ext hq hsnd)

lemma swRSpliceCollarMap_bijective_fderiv {w : Euc4} (hw : euc4FstCLM w ≠ 0) :
    Function.Bijective (fderiv ℝ swRSpliceCollarMap w) := by
  set q := euc4FstCLM w
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hw
  let g : Euc 2 → Euc 2 := fun x => swRSpliceScale ‖x‖ • x
  have hfn : HasFDerivAt (fun x : Euc 2 => ‖x‖) (‖q‖⁻¹ • innerSL ℝ q) q :=
    swRSplice_hasFDerivAt_norm_euc2 hw
  have hsc : HasDerivAt swRSpliceScale (deriv swRSpliceScale ‖q‖) ‖q‖ :=
    (swRSpliceScale_contDiff.differentiable (by simp) ‖q‖).hasDerivAt
  have hsc_fd : HasFDerivAt (fun x : Euc 2 => swRSpliceScale ‖x‖)
      (deriv swRSpliceScale ‖q‖ • (‖q‖⁻¹ • innerSL ℝ q)) q :=
    hsc.comp_hasFDerivAt q hfn
  have hg_fd : HasFDerivAt g
      (swRSpliceScale ‖q‖ • ContinuousLinearMap.id ℝ (Euc 2) +
        (deriv swRSpliceScale ‖q‖ • (‖q‖⁻¹ • innerSL ℝ q)).smulRight q) q :=
    hsc_fd.smul (hasFDerivAt_id q)
  set Dg : Euc 2 →L[ℝ] Euc 2 :=
    swRSpliceScale ‖q‖ • ContinuousLinearMap.id ℝ (Euc 2) +
      (deriv swRSpliceScale ‖q‖ • (‖q‖⁻¹ • innerSL ℝ q)).smulRight q
  have hmap_fd : HasFDerivAt swRSpliceCollarMap
      (euc2ProdToEuc4CLM.comp ((Dg.comp euc4FstCLM).prod euc4SndCLM)) w := by
    change HasFDerivAt (euc2ProdToEuc4CLM ∘ fun x => ((g ∘ euc4FstCLM) x, euc4SndCLM x)) _ w
    exact euc2ProdToEuc4CLM.hasFDerivAt.comp w
      ((hg_fd.comp w euc4FstCLM.hasFDerivAt).prodMk euc4SndCLM.hasFDerivAt)
  rw [hmap_fd.fderiv]
  have hinj : Function.Injective (euc2ProdToEuc4CLM.comp ((Dg.comp euc4FstCLM).prod euc4SndCLM)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 := congrArg euc4FstCLM hv
    have h2 := congrArg euc4SndCLM hv
    rw [map_zero] at h1 h2
    have hsnd0 : euc4SndCLM v = 0 := by
      have : (euc4ToEuc2Prod (euc2ProdToEuc4 (Dg (euc4FstCLM v), euc4SndCLM v))).2 = 0 := h2
      rwa [euc4ToEuc2Prod_euc2ProdToEuc4] at this
    have hvec0 : swRSpliceScale ‖q‖ • euc4FstCLM v +
        (deriv swRSpliceScale ‖q‖ * (‖q‖⁻¹ * ⟪q, euc4FstCLM v⟫)) • q = 0 := by
      have h0 : (euc4ToEuc2Prod (euc2ProdToEuc4 (Dg (euc4FstCLM v), euc4SndCLM v))).1 = 0 := h1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4] at h0
      simpa [Dg, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply] using h0
    have hdot := congrArg (fun x : Euc 2 => ⟪q, x⟫) hvec0
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, inner_zero_right] at hdot
    have hfac : (deriv swRSpliceScale ‖q‖ * ‖q‖ + swRSpliceScale ‖q‖) * ⟪q, euc4FstCLM v⟫ = 0 := by
      have hqne : ‖q‖ ≠ 0 := hq_pos.ne'
      have hEq : swRSpliceScale ‖q‖ * ⟪q, euc4FstCLM v⟫ +
          deriv swRSpliceScale ‖q‖ * (‖q‖⁻¹ * ⟪q, euc4FstCLM v⟫) * ‖q‖ ^ 2 =
          (deriv swRSpliceScale ‖q‖ * ‖q‖ + swRSpliceScale ‖q‖) * ⟪q, euc4FstCLM v⟫ := by
        field_simp [hqne]; ring
      linarith
    have hpos : 0 < deriv swRSpliceScale ‖q‖ * ‖q‖ + swRSpliceScale ‖q‖ := by
      have := (swRSpliceScale_bounds ‖q‖).1; have := swRSpliceScale_deriv_nonneg ‖q‖; nlinarith
    have hinner0 : ⟪q, euc4FstCLM v⟫ = 0 := (mul_eq_zero.mp hfac).resolve_left hpos.ne'
    rw [hinner0, mul_zero, mul_zero, zero_smul, add_zero] at hvec0
    have hfst_eq0 : euc4FstCLM v = 0 :=
      (smul_eq_zero.mp hvec0).resolve_left (by linarith [(swRSpliceScale_bounds ‖q‖).1])
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod v]
    change euc2ProdToEuc4 (euc4FstCLM v, euc4SndCLM v) = 0
    rw [hfst_eq0, hsnd0]; ext i; fin_cases i <;> rfl
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma swRSplice_chord_mem_model {w : Euc4}
    (h1 : (1 / 4 : ℝ) ≤ ‖(euc4ToEuc2Prod w).1‖) (h2 : ‖(euc4ToEuc2Prod w).1‖ < 2)
    (hv : ‖(euc4ToEuc2Prod w).2‖ ≤ 1) :
    torusChordMap w ∈ modelPuncturedTorus4D := by
  set q := (euc4ToEuc2Prod w).1
  set v := (euc4ToEuc2Prod w).2
  have hq0 : |q 0| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans_lt h2).le
  have hq1 : |q 1| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans_lt h2).le
  refine ⟨((⟨chordS1 (q 0), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hq0)⟩,
      ⟨chordS1 (q 1), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hq1)⟩),
      ⟨v, mem_closedBall_zero_iff.mpr hv⟩), ⟨?_, trivial⟩, rfl⟩
  change (1 / 16 : ℝ) ≤ ‖chordS1 (q 0) - torusBaseE0‖ ^ 2 + ‖chordS1 (q 1) - torusBaseE0‖ ^ 2
  rw [norm_sq_chordS1_sub_e0 hq0, norm_sq_chordS1_sub_e0 hq1]
  have hsq : q 0 ^ 2 + q 1 ^ 2 = ‖q‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  rw [hsq]; nlinarith

end CollarRescaler

/-! ## Section 2: Chord-Seam Gluing of an Incoming Regular Annulus onto a Thinned Donor -/

section ChordSeamGlue

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Glues `A.F ∘ cdx25B2_radAffine (3/2) (2/3) ∘ swRSpliceRefl4D b_q` onto
`(T.torusMap ∘ torusNormalScale d ∘ torusChordMap) ∘ cdx25B2_radScale (1/4)` inside `V_seam ∩ (F_donor '' S_out)ᶜ`. -/
theorem swRSplice_glue_annulus_to_chordSeam
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ32 : ρ ≤ 1 / 32}
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α ρ hα hρ0 hρ32)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1)
    (b_q : Bool)
    (A : Cdx25B2RegularAnnulus M)
    (hOut : ∀ q : attachingRegion,
      A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        ((T.torusMap ∘ torusNormalScale d) ∘ torusChordMap)
          (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D b_q q.1.1.1, q.1.2.1)))
    (hDisj_donor : Disjoint (A.F '' cdx25B_openAnnulus)
      ((T.torusMap ∘ torusNormalScale d) '' modelPuncturedTorus4D))
    {V_seam : Set M} (hV_open : IsOpen V_seam)
    (hV_rim : ∀ q : attachingRegion,
      ((T.torusMap ∘ torusNormalScale d) ∘ torusChordMap)
        (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1)) ∈ V_seam) :
    let F_donor := T.torusMap ∘ torusNormalScale d
    let H := F_donor ∘ torusChordMap
    let J_in := cdx25B2_radAffine (3 / 2) (2 / 3) ∘ swRSpliceRefl4D b_q
    let J_out := (cdx25B2_radScale (1 / 4) : Euc4 → Euc4)
    let U_in := swRSpliceRefl4D b_q ⁻¹' cdx25B2_radAffineDom (2 / 3) ∩ J_in ⁻¹' A.U
    let S_out := modelPuncturedTorus4D ∩
      {z | (3 / 8 : ℝ) ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}
    let K_in := cdx25B2_annBand (1 / 2) 1
    let K_out := {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
    ∃ (δ : ℝ) (W_glue : Set Euc4) (F_glue : Euc4 → M),
      0 < δ ∧ δ ≤ 1 / 8 ∧ IsOpen W_glue ∧
      (∀ w ∈ U_in, ‖(euc4ToEuc2Prod w).1‖ ≤ 1 - δ → w ∈ W_glue) ∧
      (K_in ∪ K_out ⊆ W_glue) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_glue W_glue ∧
      (∀ w ∈ W_glue, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_glue w) ∘ F_glue) w)) ∧
      (∀ w ∈ W_glue, ‖(euc4ToEuc2Prod w).1‖ ≤ 1 - δ → F_glue w = A.F (J_in w)) ∧
      (∀ w ∈ W_glue, 5 / 4 ≤ ‖(euc4ToEuc2Prod w).1‖ → F_glue w = H (J_out w)) ∧
      (∀ w : Euc4, 1 - δ ≤ ‖(euc4ToEuc2Prod w).1‖ → ‖(euc4ToEuc2Prod w).1‖ ≤ 1 →
        ‖(euc4ToEuc2Prod w).2‖ ≤ 1 → F_glue w ∈ V_seam ∩ (F_donor '' S_out)ᶜ) ∧
      (∀ w : Euc4, 1 ≤ ‖(euc4ToEuc2Prod w).1‖ → ‖(euc4ToEuc2Prod w).1‖ ≤ 3 / 2 →
        ‖(euc4ToEuc2Prod w).2‖ ≤ 1 → ∃ w' ∈ K_out, F_glue w = H (J_out w')) ∧
      Set.InjOn F_glue (K_in ∪ K_out) := by
  classical
  intro F_donor H J_in J_out U_in S_out K_in K_out
  let U_donor : Set Euc4 := torusThickOpenDom ∩ torusNormalScale d ⁻¹' T.torusOpenDom
  obtain ⟨hUdon_open, hFdon_cd, hFdon_bij⟩ := cdx25B2_precomp_regular
    isOpen_torusThickOpenDom T.htor_open T.htor_cd T.htor_bij
    (contDiffOn_torusNormalScale d) (fun _ hz => torusNormalScale_bijective_fderiv hd0 hd1 hz)
  have hMod_sub_Udon : modelPuncturedTorus4D ⊆ U_donor := fun z hz =>
    ⟨modelPuncturedTorus4D_subset_openDom hz,
     T.htor_dom_full (modelPuncturedTorus4D_subset_swarmFullThickTorus4D (torusNormalScale_mem_torus hd0 hd1 hz))⟩
  have hFdon_inj : Set.InjOn F_donor modelPuncturedTorus4D := fun x hx y hy hEq =>
    torusNormalScale_injOn hd0 hd1 (modelPuncturedTorus4D_subset_openDom hx)
      (modelPuncturedTorus4D_subset_openDom hy)
      (T.htor_inj_full
        (modelPuncturedTorus4D_subset_swarmFullThickTorus4D (torusNormalScale_mem_torus hd0 hd1 hx))
        (modelPuncturedTorus4D_subset_swarmFullThickTorus4D (torusNormalScale_mem_torus hd0 hd1 hy)) hEq)
  have hSout_cpt : IsCompact S_out := by
    have hθ : ContinuousOn torusThickInvTheta modelPuncturedTorus4D :=
      (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn.mono
        modelPuncturedTorus4D_subset_openDom
    have hφ : ContinuousOn torusThickInvPhi modelPuncturedTorus4D :=
      ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn.mono
        modelPuncturedTorus4D_subset_openDom
    have hsc : ContinuousOn (fun z => ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z - torusBaseE0‖ ^ 2) modelPuncturedTorus4D :=
      ((hθ.sub continuousOn_const).norm.pow 2).add ((hφ.sub continuousOn_const).norm.pow 2)
    exact s2b_isCompact_modelPuncturedTorus4D.of_isClosed_subset
      (hsc.preimage_isClosed_of_isClosed s2b_isCompact_modelPuncturedTorus4D.isClosed isClosed_Ici)
      inter_subset_left
  have hSout_img_cl : IsClosed (F_donor '' S_out) :=
    (hSout_cpt.image_of_continuousOn (hFdon_cd.continuousOn.mono (inter_subset_left.trans hMod_sub_Udon))).isClosed
  let V_seam' : Set M := V_seam ∩ (F_donor '' S_out)ᶜ
  have hV'_open : IsOpen V_seam' := hV_open.inter hSout_img_cl.isOpen_compl
  let R_bq := swRSpliceRefl4D b_q
  let J_aff : Euc4 → Euc4 := cdx25B2_radAffine (3 / 2) (2 / 3)
  let D_aff : Set Euc4 := cdx25B2_radAffineDom (2 / 3)
  let D_in : Set Euc4 := R_bq ⁻¹' D_aff
  have hDin_open : IsOpen D_in := (cdx25B2_radAffineDom_open (2 / 3)).preimage R_bq.continuous
  obtain ⟨hJaff_cd, hJaff_bij, hJaff_inj⟩ :=
    cdx25B2_radAffine_regular (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (0 : ℝ) < 2 / 3)
  have hJin_cd : ContDiffOn ℝ ∞ J_in D_in :=
    hJaff_cd.comp R_bq.contDiff.contDiffOn (fun _ hz => hz)
  have hJin_bij : ∀ z ∈ D_in, Function.Bijective (fderiv ℝ J_in z) := fun z hz => by
    change Function.Bijective (fderiv ℝ (J_aff ∘ R_bq) z)
    rw [fderiv_comp z ((hJaff_cd.contDiffAt ((cdx25B2_radAffineDom_open _).mem_nhds hz)).differentiableAt (by simp))
      R_bq.differentiableAt, ContinuousLinearMap.fderiv]
    exact (hJaff_bij _ hz).comp (swRSpliceRefl4D_bijective b_q)
  have hJin_inj : Set.InjOn J_in D_in := fun z₁ hz₁ z₂ hz₂ hEq =>
    (swRSpliceRefl4D_bijective b_q).1 (hJaff_inj hz₁ hz₂ hEq)
  obtain ⟨hUin_open, hFin_cd, hFin_bij⟩ :=
    cdx25B2_precomp_regular hDin_open A.hU A.hcd A.hbij hJin_cd hJin_bij
  let F_in : Euc4 → M := A.F ∘ J_in
  have hJin_data (z : Euc4) (hz : z ∈ K_in) :
      z ∈ D_in ∧ J_in z ∈ cdx25B_annulus ∧
      ‖(euc4ToEuc2Prod (J_in z)).1‖ = ‖(euc4ToEuc2Prod z).1‖ + 1 / 2 := by
    have hDz : R_bq z ∈ D_aff := by
      refine ⟨by rw [swRSpliceRefl4D_fst_norm]; linarith [hz.1], ?_⟩
      rw [swRSpliceRefl4D_fst_norm]; linarith [hz.1]
    have hn := cdx25B2_radAffine_norm (c := 3 / 2) (L := 2 / 3) (by norm_num) hDz
    rw [swRSpliceRefl4D_fst_norm] at hn
    have hne : ‖(euc4ToEuc2Prod (J_in z)).1‖ = ‖(euc4ToEuc2Prod z).1‖ + 1 / 2 := by
      change ‖(euc4ToEuc2Prod (cdx25B2_radAffine (3 / 2) (2 / 3) (R_bq z))).1‖ = _
      linarith
    have hs : (euc4ToEuc2Prod (J_in z)).2 = (euc4ToEuc2Prod z).2 := by
      change (euc4ToEuc2Prod (cdx25B2_radAffine (3 / 2) (2 / 3) (R_bq z))).2 = _
      rw [cdx25B2_radAffine_snd, swRSpliceRefl4D_snd]
    exact ⟨hDz, ⟨by linarith [hz.1], by linarith [hz.2.1], by rw [hs]; exact hz.2.2⟩, hne⟩
  have hKin_sub : K_in ⊆ U_in := fun z hz => ⟨(hJin_data z hz).1, A.hSub (hJin_data z hz).2.1⟩
  have hKin_cpt : IsCompact K_in := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const))
    · refine (Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 2)).subset fun z hz => ?_
      rw [mem_closedBall_zero_iff]
      have hs := v0_euc4_norm_sq_split z
      have h1 : ‖euc4FstCLM z‖ ≤ 1 := hz.2.1
      have h2 : ‖euc4SndCLM z‖ ≤ 1 := hz.2.2
      nlinarith [norm_nonneg z, norm_nonneg (euc4FstCLM z), norm_nonneg (euc4SndCLM z)]
  have hFin_inj : Set.InjOn F_in K_in := fun z₁ hz₁ z₂ hz₂ hEq =>
    hJin_inj (hJin_data z₁ hz₁).1 (hJin_data z₂ hz₂).1
      (A.hinj (hJin_data z₁ hz₁).2.1 (hJin_data z₂ hz₂).2.1 hEq)
  let U_H : Set Euc4 := chordDomA3 ∩ torusChordMap ⁻¹' U_donor
  obtain ⟨hUH_open, hH_cd, hH_bij⟩ :=
    cdx25B2_precomp_regular isOpen_chordDomA3 hUdon_open hFdon_cd hFdon_bij
      chordMap_smooth_A3 chordMap_bijective_fderiv_A3
  let J_outCLM : Euc4 →L[ℝ] Euc4 := cdx25B2_radScale (1 / 4)
  let U_out : Set Euc4 := J_outCLM ⁻¹' U_H
  let F_out : Euc4 → M := H ∘ J_out
  obtain ⟨hUout_open, hFout_cd, hFout_bij⟩ :=
    cdx25B2_precomp_regular isOpen_univ hUH_open hH_cd hH_bij J_outCLM.contDiff.contDiffOn
      (fun _ _ => by rw [ContinuousLinearMap.fderiv]; exact cdx25B2_radScale_bij (by norm_num))
  have hUout_eq : Set.univ ∩ J_outCLM ⁻¹' U_H = U_out := Set.univ_inter _
  rw [hUout_eq] at hUout_open hFout_cd hFout_bij
  have hJout_fst (z : Euc4) : ‖(euc4ToEuc2Prod (J_out z)).1‖ = (1 / 4 : ℝ) * ‖(euc4ToEuc2Prod z).1‖ := by
    dsimp only [J_out]; rw [cdx25B2_radScale_eq, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hJout_snd (z : Euc4) : (euc4ToEuc2Prod (J_out z)).2 = (euc4ToEuc2Prod z).2 := by
    dsimp only [J_out]; rw [cdx25B2_radScale_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hJout_mem (z : Euc4) (hz : z ∈ K_out) :
      torusChordMap (J_out z) ∈ modelPuncturedTorus4D ∧ J_out z ∈ U_H := by
    have hmod : torusChordMap (J_out z) ∈ modelPuncturedTorus4D :=
      swRSplice_chord_mem_model (by rw [hJout_fst]; linarith [hz.1])
        (by rw [hJout_fst]; linarith [hz.2.1]) (by rw [hJout_snd]; exact hz.2.2)
    refine ⟨hmod, ⟨⟨?_, ?_⟩, hMod_sub_Udon hmod⟩⟩
    · change ‖(euc4ToEuc2Prod (J_out z)).1‖ < 1; rw [hJout_fst]; linarith [hz.2.1]
    · change ‖(euc4ToEuc2Prod (J_out z)).2‖ < 3 / 2; rw [hJout_snd]; linarith [hz.2.2]
  have hKout_sub : K_out ⊆ U_out := fun z hz => (hJout_mem z hz).2
  have hFout_inj : Set.InjOn F_out K_out := fun z₁ hz₁ z₂ hz₂ hEq => by
    have hch : torusChordMap (J_out z₁) = torusChordMap (J_out z₂) :=
      hFdon_inj (hJout_mem z₁ hz₁).1 (hJout_mem z₂ hz₂).1 hEq
    have hJeq : J_out z₁ = J_out z₂ := by
      rw [← (SwarmV5.torusChordInv_torusChordMap (w := J_out z₁) (by rw [hJout_fst]; linarith [hz₁.2.1])
            (by rw [hJout_snd]; linarith [hz₁.2.2])).2,
          ← (SwarmV5.torusChordInv_torusChordMap (w := J_out z₂) (by rw [hJout_fst]; linarith [hz₂.2.1])
            (by rw [hJout_snd]; linarith [hz₂.2.2])).2, hch]
    exact (cdx25B2_radScale_bij (by norm_num : (1 / 4 : ℝ) ≠ 0)).1 hJeq
  have hAgree : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      F_in z = F_out z := fun z hz1 hz2 => by
    obtain ⟨q, rfl⟩ := cdx25B2_at_radius 1 zero_lt_one hz1 hz2
    let q' : attachingRegion :=
      ⟨(⟨tgReflX2D b_q q.1.1.1, mem_closedBall_zero_iff.mpr
          (by rw [tgReflX2D_norm]; exact (mem_sphere_zero_iff_norm.mp q.2).le)⟩, q.1.2),
       mem_sphere_zero_iff_norm.mpr (by rw [tgReflX2D_norm]; exact mem_sphere_zero_iff_norm.mp q.2)⟩
    have h1 : euc4FstCLM (euc2ProdToEuc4 (q.1.1.1, q.1.2.1)) = q.1.1.1 := by ext i; fin_cases i <;> rfl
    have h2 : euc4SndCLM (euc2ProdToEuc4 (q.1.1.1, q.1.2.1)) = q.1.2.1 := by ext i; fin_cases i <;> rfl
    have hRb : R_bq (euc2ProdToEuc4 ((1 : ℝ) • q.1.1.1, q.1.2.1)) =
        euc2ProdToEuc4 ((1 : ℝ) • q'.1.1.1, q'.1.2.1) := by
      rw [swRSpliceRefl4D_apply]; simp only [one_smul, q', h1, h2]
    change A.F (J_aff (R_bq _)) = H (J_out _)
    rw [hRb]
    have hJ := cdx25B2_radAffine_boundary (3 / 2) (2 / 3) zero_lt_one q'
    norm_num only [sub_self, mul_zero, sub_zero, mul_one] at hJ
    rw [show J_aff _ = _ from hJ, hOut q']
    change H (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D b_q (tgReflX2D b_q q.1.1.1), q.1.2.1)) =
      H (cdx25B2_radScale (1 / 4) (euc2ProdToEuc4 ((1 : ℝ) • q.1.1.1, q.1.2.1)))
    rw [tgReflX2D_invol, cdx25B2_radScale_eq, euc4ToEuc2Prod_euc2ProdToEuc4, one_smul]
  have hDisj_glue : Disjoint (F_in '' (K_in ∩ {z | ‖(euc4ToEuc2Prod z).1‖ < 1})) (F_out '' K_out) := by
    refine hDisj_donor.mono ?_ ?_
    · rintro _ ⟨z, ⟨hzK, hz1⟩, rfl⟩
      have hd := hJin_data z hzK
      have hz1' : ‖(euc4ToEuc2Prod z).1‖ < 1 := hz1
      exact ⟨J_in z, ⟨hd.2.1.1, by linarith [hd.2.2, hz1'], hd.2.1.2.2⟩, rfl⟩
    · rintro _ ⟨z, hzK, rfl⟩
      exact ⟨torusChordMap (J_out z), (hJout_mem z hzK).1, rfl⟩
  have hSeam_V' : F_out '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ V_seam' := by
    rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
    obtain ⟨q, rfl⟩ := cdx25B2_at_radius 1 zero_lt_one hz1 hz2
    have hEq : F_out (euc2ProdToEuc4 ((1 : ℝ) • q.1.1.1, q.1.2.1)) =
        H (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1)) := by
      change H (cdx25B2_radScale (1 / 4) _) = _
      rw [cdx25B2_radScale_eq, euc4ToEuc2Prod_euc2ProdToEuc4, one_smul]
    rw [hEq]
    refine ⟨hV_rim q, ?_⟩
    rintro ⟨z', hz'S, hEq'⟩
    have hq14 : ‖((1 / 4 : ℝ) • q.1.1.1)‖ = 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hch_mod : torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1)) ∈ modelPuncturedTorus4D :=
      swRSplice_chord_mem_model (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq14])
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq14]; norm_num)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp q.1.2.2)
    have hz'_eq := hFdon_inj hz'S.1 hch_mod hEq'
    have hcd := SwarmV5.torusChordInv_torusChordMap
      (w := euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1))
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq14]; norm_num)
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [mem_closedBall_zero_iff.mp q.1.2.2])
    have hnsq := SwarmV5.torusChordInv_fst_norm_sq hcd.1
    rw [hcd.2, euc4ToEuc2Prod_euc2ProdToEuc4, hq14] at hnsq
    have hge : (3 / 8 : ℝ) ^ 2 ≤ ‖torusThickInvTheta z' - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z' - torusBaseE0‖ ^ 2 := hz'S.2
    rw [hz'_eq] at hge
    nlinarith
  have hnum : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
  obtain ⟨δ, W_glue, F_glue, hδ0, hδ8, hW_open, hW_in, hW_sub, hFg_cd, hFg_bij,
      hFg_in, hFg_out, hFg_V', hFg_Kout, hFg_inj⟩ :=
    glueSmooth4DAlongSeamWithInner_injOn (r_in := 1 / 2) (ε₀ := 1 / 2) (ρ := 1)
      le_rfl (by norm_num) le_rfl zero_lt_one le_rfl
      hUout_open hUin_open hV'_open hKin_cpt hKin_sub
      (fun _ hz => hz.2.1) (fun _ hz => hz.2.2) (fun _ hz => hz)
      (by simpa only [hnum] using hKout_sub) hFout_cd hFout_bij
      (by simpa only [hnum] using hFout_inj) hFin_cd hFin_bij hFin_inj hAgree
      (by simpa only [hnum] using hDisj_glue) hSeam_V'
  exact ⟨δ, W_glue, F_glue, hδ0, hδ8, hW_open, hW_in,
    by simpa only [hnum] using hW_sub, hFg_cd, hFg_bij, hFg_in,
    fun w hw h54 => hFg_out w hw (by linarith), hFg_V',
    fun w h1 h2 hv => by
      obtain ⟨w', hw', hFw'⟩ := hFg_Kout w h1 (by linarith) hv
      exact ⟨w', by simpa only [hnum] using hw', hFw'.symm⟩,
    by simpa only [hnum] using hFg_inj⟩

end ChordSeamGlue

#print axioms swRSpliceCollarMap_bijective_fderiv
#print axioms swRSplice_glue_annulus_to_chordSeam

end Poincare4DModern.Core
