/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildALead_07A1_BumpAndMobiusGroup4D

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 3: Exact Compactly Supported 4D Double-Hit Finger-Push Diffeomorphism -/

section FingerMoveModel4D

/-- Radial cutoff in `Euc 2` equal to `1` on `‖w‖ ≤ r_cut` and `0` on `‖w‖ ≥ 1`. -/
def mobiusRadCutoff (r_cut : ℝ) (w : Euc 2) : ℝ :=
  1 - Real.smoothTransition ((((w 0) ^ 2 + (w 1) ^ 2) - r_cut ^ 2) / (1 - r_cut ^ 2))

lemma mobiusRadCutoff_contDiff (r_cut : ℝ) : ContDiff ℝ ∞ (mobiusRadCutoff r_cut) := by
  have hc0 : ContDiff ℝ ∞ (fun w : Euc 2 => w 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hc1 : ContDiff ℝ ∞ (fun w : Euc 2 => w 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((((hc0.pow 2).add (hc1.pow 2)).sub contDiff_const).div_const _))

lemma mobiusRadCutoff_bounds (r_cut : ℝ) (w : Euc 2) :
    0 ≤ mobiusRadCutoff r_cut w ∧ mobiusRadCutoff r_cut w ≤ 1 := by
  unfold mobiusRadCutoff
  constructor <;>
    linarith [Real.smoothTransition.nonneg ((((w 0) ^ 2 + (w 1) ^ 2) - r_cut ^ 2) / (1 - r_cut ^ 2)),
      Real.smoothTransition.le_one ((((w 0) ^ 2 + (w 1) ^ 2) - r_cut ^ 2) / (1 - r_cut ^ 2))]

lemma mobiusRadCutoff_eq_one {r_cut : ℝ} {w : Euc 2} (hr0 : 0 < r_cut) (hr1 : r_cut < 1)
    (hw : ‖w‖ ≤ r_cut) : mobiusRadCutoff r_cut w = 1 := by
  unfold mobiusRadCutoff
  have hsq := childALead07_euc2_norm_sq w
  have hden : 0 < 1 - r_cut ^ 2 := by nlinarith
  have hnum : ((w 0) ^ 2 + (w 1) ^ 2) - r_cut ^ 2 ≤ 0 := by nlinarith [norm_nonneg w]
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden.le), sub_zero]

lemma mobiusRadCutoff_eq_zero {r_cut : ℝ} {w : Euc 2} (hr0 : 0 < r_cut) (hr1 : r_cut < 1)
    (hw : 1 ≤ ‖w‖) : mobiusRadCutoff r_cut w = 0 := by
  unfold mobiusRadCutoff
  have hsq := childALead07_euc2_norm_sq w
  have hden : 0 < 1 - r_cut ^ 2 := by nlinarith
  have hge : 1 ≤ (((w 0) ^ 2 + (w 1) ^ 2) - r_cut ^ 2) / (1 - r_cut ^ 2) :=
    (one_le_div hden).mpr (by nlinarith [norm_nonneg w])
  rw [Real.smoothTransition.one_of_one_le hge, sub_self]

/-- Single compactly supported 2D Möbius displacement `G(s, w) = β(w) • (mobius2D s w - w)`
for `|s| < 1/2`, identically `0` on `‖w‖ ≥ 1` and equal to `mobius2D s w - w` on `‖w‖ ≤ r_cut`. -/
def mobiusStepDisp (r_cut : ℝ) (s : ℝ) (w : Euc 2) : Euc 2 :=
  if ‖w‖ < 3 / 2 then mobiusRadCutoff r_cut w • (mobius2D s w - w) else 0

lemma mobiusStepDisp_eq_zero_of_ge_one {r_cut : ℝ} (hr0 : 0 < r_cut) (hr1 : r_cut < 1)
    (s : ℝ) {w : Euc 2} (hw : 1 ≤ ‖w‖) : mobiusStepDisp r_cut s w = 0 := by
  unfold mobiusStepDisp
  split_ifs with h
  · rw [mobiusRadCutoff_eq_zero hr0 hr1 hw, zero_smul]
  · rfl

lemma mobiusStepDisp_zero (r_cut : ℝ) (w : Euc 2) : mobiusStepDisp r_cut 0 w = 0 := by
  unfold mobiusStepDisp
  split_ifs <;> simp [mobius2D_zero]

lemma mobiusStepDisp_contDiffOn {r_cut : ℝ} (hr0 : 0 < r_cut) (hr1 : r_cut < 1) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Euc 2 => mobiusStepDisp r_cut p.1 p.2)
      {p : ℝ × Euc 2 | |p.1| < 1 / 2} := by
  intro ⟨s, w⟩ hp
  have hs : |s| < 1 / 2 := hp
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hw : ‖w‖ < 5 / 4
  · let U : Set (ℝ × Euc 2) := {p | |p.1| < 1 / 2 ∧ ‖p.2‖ < 3 / 2}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_fst.abs continuous_const).inter
        (isOpen_lt continuous_snd.norm continuous_const)
    have hU_mem : (s, w) ∈ U := ⟨hs, hw.trans (by norm_num)⟩
    have hfs : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => p.1) := contDiff_fst
    have hc0 : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => p.2 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
    have hc1 : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => p.2 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
    have hden_cd : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => mobius2DDen p.1 p.2) :=
      ((contDiff_const.sub (hfs.mul hc0)).pow 2).add ((hfs.mul hc1).pow 2)
    have hden_ne : mobius2DDen s w ≠ 0 :=
      (mobius2DDen_pos (by
        have h1 : |s| * ‖w‖ < (1 / 2 : ℝ) * (3 / 2) := by
          have : ‖w‖ < 3 / 2 := hw.trans (by norm_num)
          nlinarith [abs_nonneg s, norm_nonneg w]
        linarith)).ne'
    have hm0_cd : ContDiffAt ℝ ∞ (fun p : ℝ × Euc 2 => (mobius2D p.1 p.2) 0) (s, w) := by
      have hnum : ContDiffAt ℝ ∞ (fun p : ℝ × Euc 2 => (p.2 0 - p.1) * (1 - p.1 * p.2 0) - p.1 * (p.2 1) ^ 2) (s, w) :=
        (((hc0.sub hfs).mul (contDiff_const.sub (hfs.mul hc0))).sub (hfs.mul (hc1.pow 2))).contDiffAt
      exact hnum.div hden_cd.contDiffAt hden_ne
    have hm1_cd : ContDiffAt ℝ ∞ (fun p : ℝ × Euc 2 => (mobius2D p.1 p.2) 1) (s, w) := by
      have hnum : ContDiffAt ℝ ∞ (fun p : ℝ × Euc 2 => p.2 1 * (1 - p.1 ^ 2)) (s, w) :=
        (hc1.mul (contDiff_const.sub (hfs.pow 2))).contDiffAt
      exact hnum.div hden_cd.contDiffAt hden_ne
    have hm_cd : ContDiffAt ℝ ∞ (fun p : ℝ × Euc 2 => mobius2D p.1 p.2) (s, w) := by
      have hpi : ContDiffAt ℝ ∞ (fun p : ℝ × Euc 2 =>
          (EuclideanSpace.equiv (Fin 2) ℝ).symm ![((mobius2D p.1 p.2) 0), ((mobius2D p.1 p.2) 1)]) (s, w) :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp (s, w)
          (contDiffAt_pi.mpr fun i => by fin_cases i; exacts [by simpa using hm0_cd, by simpa using hm1_cd])
      refine hpi.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => ?_)
      ext i; fin_cases i <;> rfl
    have hloc_cd : ContDiffAt ℝ ∞ (fun p : ℝ × Euc 2 => mobiusRadCutoff r_cut p.2 • (mobius2D p.1 p.2 - p.2)) (s, w) :=
      ((mobiusRadCutoff_contDiff r_cut).comp contDiff_snd).contDiffAt.smul (hm_cd.sub contDiff_snd.contDiffAt)
    refine hloc_cd.congr_of_eventuallyEq ?_
    filter_upwards [hU_open.mem_nhds hU_mem] with p hp
    simp only [mobiusStepDisp, hp.2, ↓reduceIte]
  · push Not at hw
    have hopen : IsOpen {p : ℝ × Euc 2 | 1 < ‖p.2‖} := isOpen_lt continuous_const continuous_snd.norm
    refine (contDiffAt_const (c := (0 : Euc 2))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds (by linarith : (1 : ℝ) < ‖w‖)] with p hp
    exact mobiusStepDisp_eq_zero_of_ge_one hr0 hr1 p.1 hp.le

/-- Existence of a small step threshold `ε_step ∈ (0, 1/4]` such that for every `s ∈ [0, ε_step]`,
the partial derivative `D_w (mobiusStepDisp r_cut s) w` has operator norm `≤ 1/2` everywhere on `Euc 2`. -/
lemma mobiusStepDisp_exists_half_lip {r_cut : ℝ} (hr0 : 0 < r_cut) (hr1 : r_cut < 1) :
    ∃ ε_step : ℝ, 0 < ε_step ∧ ε_step ≤ 1 / 4 ∧
      ∀ (s : ℝ), 0 ≤ s → s ≤ ε_step → ∀ w : Euc 2,
        ‖fderiv ℝ (mobiusStepDisp r_cut s) w‖ ≤ 1 / 2 := by
  let G : ℝ × Euc 2 → Euc 2 := fun p => mobiusStepDisp r_cut p.1 p.2
  let U : Set (ℝ × Euc 2) := {p | |p.1| < 1 / 2}
  have hU_open : IsOpen U := isOpen_lt continuous_fst.abs continuous_const
  have hG_cd : ContDiffOn ℝ ∞ G U := mobiusStepDisp_contDiffOn hr0 hr1
  let F : ℝ × Euc 2 → (Euc 2 →L[ℝ] Euc 2) :=
    fun p => (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ ℝ (Euc 2))
  have hF_eq : ∀ p ∈ U, F p = fderiv ℝ (mobiusStepDisp r_cut p.1) p.2 := fun ⟨s, w⟩ hp => by
    have hdiff : DifferentiableAt ℝ G (s, w) :=
      (hG_cd.contDiffAt (hU_open.mem_nhds hp)).differentiableAt (by simp)
    have hcomp : HasFDerivAt (fun v : Euc 2 => G (s, v))
        ((fderiv ℝ G (s, w)).comp (ContinuousLinearMap.inr ℝ ℝ (Euc 2))) w := by
      have hpair : HasFDerivAt (fun v : Euc 2 => (s, v)) (ContinuousLinearMap.inr ℝ ℝ (Euc 2)) w :=
        (hasFDerivAt_const s w).prodMk (hasFDerivAt_id w)
      exact hdiff.hasFDerivAt.comp w hpair
    exact hcomp.fderiv.symm
  have hF_cont : ContinuousOn (fun p => ‖F p‖) U := by
    have h1 : ContinuousOn (fderiv ℝ G) U := fun p hp =>
      (((hG_cd.contDiffAt (hU_open.mem_nhds hp)).fderiv_right (m := (0 : ℕ∞)) (by simp)).continuousAt).continuousWithinAt
    have h2 : Continuous (fun L : (ℝ × Euc 2) →L[ℝ] Euc 2 =>
        L.comp (ContinuousLinearMap.inr ℝ ℝ (Euc 2))) :=
      ContinuousLinearMap.compL ℝ (Euc 2) (ℝ × Euc 2) (Euc 2) |>.flip
        (ContinuousLinearMap.inr ℝ ℝ (Euc 2)) |>.continuous
    exact (h2.comp_continuousOn h1).norm
  have hF_zero : ∀ w : Euc 2, ‖F (0, w)‖ = 0 := fun w => by
    rw [hF_eq (0, w) (by simp [U])]
    have h0 : mobiusStepDisp r_cut 0 = fun _ => (0 : Euc 2) := funext (mobiusStepDisp_zero r_cut)
    rw [h0, fderiv_const_apply]; simp
  let W_small : Set (ℝ × Euc 2) := U ∩ {p | ‖F p‖ < 1 / 2}
  have hW_open : IsOpen W_small :=
    hF_cont.isOpen_inter_preimage hU_open
      (isOpen_lt (continuous_id : Continuous (fun t : ℝ => t))
        (continuous_const : Continuous (fun _ : ℝ => (1 / 2 : ℝ))))
  let K0 : Set (ℝ × Euc 2) := {0} ×ˢ Metric.closedBall (0 : Euc 2) 1
  have hK0_cpt : IsCompact K0 := isCompact_singleton.prod (isCompact_closedBall 0 1)
  have hK0_sub : K0 ⊆ W_small := by
    rintro ⟨s, w⟩ ⟨hs, _⟩
    rw [Set.mem_singleton_iff] at hs; subst hs
    exact ⟨by simp [U], by change ‖F (0, w)‖ < 1 / 2; rw [hF_zero w]; norm_num⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hK0_cpt.exists_thickening_subset_open hW_open hK0_sub
  refine ⟨min (δ / 2) (1 / 4), lt_min (half_pos hδ_pos) (by norm_num), min_le_right _ _,
    fun s hs0 hs_le w => ?_⟩
  by_cases hw : ‖w‖ ≤ 1
  · have hmem_th : (s, w) ∈ Metric.thickening δ K0 := by
      refine Metric.mem_thickening_iff.mpr ⟨(0, w), ⟨rfl, mem_closedBall_zero_iff.mpr hw⟩, ?_⟩
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero, abs_of_nonneg hs0]
      exact hs_le.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_pos))
    have hmem_W := hδ_sub hmem_th
    rw [← hF_eq (s, w) hmem_W.1]
    exact hmem_W.2.le
  · push Not at hw
    have hopen : IsOpen {v : Euc 2 | 1 < ‖v‖} := isOpen_lt continuous_const continuous_norm
    have hev : mobiusStepDisp r_cut s =ᶠ[𝓝 w] fun _ => (0 : Euc 2) :=
      Filter.eventually_of_mem (hopen.mem_nhds hw) fun v hv =>
        mobiusStepDisp_eq_zero_of_ge_one hr0 hr1 s hv.le
    rw [hev.fderiv_eq, fderiv_const_apply]; norm_num

/-- One compactly supported 4D Möbius step `(x₀, x₁, v) ↦ (x₀, x₁, v + mobiusStepDisp r_cut (χ(x₀,x₁)*ε) v)`
as a global `SmoothEucDiffeo 4`! -/
lemma childALead07_exists_stepDiffeo4D {r_x0 s_lo s_hi r_cut ε : ℝ}
    (hrc0 : 0 < r_cut) (hrc1 : r_cut < 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hHalf : ∀ s, 0 ≤ s → s ≤ ε → ∀ w : Euc 2, ‖fderiv ℝ (mobiusStepDisp r_cut s) w‖ ≤ 1 / 2) :
    let χ : Euc 2 → ℝ := fun q =>
      fingerFlatBump (r_x0 / 3) r_x0 (q 0) * fingerFlatBump s_lo s_hi (q 1)
    ∃ Φ : SmoothEucDiffeo 4,
      ∀ z : Euc 4, Φ.toEquiv z =
        euc2ProdToEuc4 (euc4FstCLM z,
          euc4SndCLM z + mobiusStepDisp r_cut (χ (euc4FstCLM z) * ε) (euc4SndCLM z)) := by
  intro χ
  have hχ_cd : ContDiff ℝ ∞ χ :=
    ((fingerFlatBump_contDiff (r_x0 / 3) r_x0).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
      ((fingerFlatBump_contDiff s_lo s_hi).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
  have hχ_bounds : ∀ q : Euc 2, 0 ≤ χ q ∧ χ q ≤ 1 := fun q => by
    have h1 := fingerFlatBump_bounds (r_x0 / 3) r_x0 (q 0)
    have h2 := fingerFlatBump_bounds s_lo s_hi (q 1)
    exact ⟨mul_nonneg h1.1 h2.1, by nlinarith [h1.1, h1.2, h2.1, h2.2]⟩
  let f : Euc 4 → Euc 4 := fun z =>
    euc2ProdToEuc4 (euc4FstCLM z,
      euc4SndCLM z + mobiusStepDisp r_cut (χ (euc4FstCLM z) * ε) (euc4SndCLM z))
  have hf_cd : ContDiff ℝ ∞ f := by
    have hG_cd := mobiusStepDisp_contDiffOn hrc0 hrc1
    have harg_cd : ContDiff ℝ ∞ (fun z : Euc 4 => (χ (euc4FstCLM z) * ε, euc4SndCLM z)) :=
      ((hχ_cd.comp euc4FstCLM.contDiff).mul contDiff_const).prodMk euc4SndCLM.contDiff
    have hdisp_cd : ContDiff ℝ ∞ (fun z : Euc 4 => mobiusStepDisp r_cut (χ (euc4FstCLM z) * ε) (euc4SndCLM z)) :=
      contDiffOn_univ.mp <|
        (show ContDiffOn ℝ ∞ ((fun p : ℝ × Euc 2 => mobiusStepDisp r_cut p.1 p.2) ∘
            (fun z : Euc 4 => (χ (euc4FstCLM z) * ε, euc4SndCLM z))) Set.univ from
          hG_cd.comp harg_cd.contDiffOn fun z _ => by
            have hb := hχ_bounds (euc4FstCLM z)
            have hnn : 0 ≤ χ (euc4FstCLM z) * ε := mul_nonneg hb.1 hε0.le
            have hle : χ (euc4FstCLM z) * ε ≤ ε := mul_le_of_le_one_left hε0.le hb.2
            change |χ (euc4FstCLM z) * ε| < 1 / 2
            rw [abs_of_nonneg hnn]; linarith)
    exact euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk (euc4SndCLM.contDiff.add hdisp_cd))
  -- Fiber-wise 1/2-Lipschitz bound for each fixed base point `q : Euc 2`:
  have hLip : ∀ q : Euc 2, LipschitzWith (1 / 2 : NNReal) (mobiusStepDisp r_cut (χ q * ε)) := fun q => by
    have hb := hχ_bounds q
    have hnn : 0 ≤ χ q * ε := mul_nonneg hb.1 hε0.le
    have hle : χ q * ε ≤ ε := mul_le_of_le_one_left hε0.le hb.2
    have hcd_q : ContDiff ℝ ∞ (mobiusStepDisp r_cut (χ q * ε)) :=
      contDiffOn_univ.mp <|
        (show ContDiffOn ℝ ∞ ((fun p : ℝ × Euc 2 => mobiusStepDisp r_cut p.1 p.2) ∘
            (fun w : Euc 2 => (χ q * ε, w))) Set.univ from
          (mobiusStepDisp_contDiffOn hrc0 hrc1).comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ _ => by
            change |χ q * ε| < 1 / 2; rw [abs_of_nonneg hnn]; linarith)
    refine LipschitzWith.of_dist_le_mul fun u₁ u₂ => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hcd_q.differentiable (by simp) x)
      (fun x _ => hHalf (χ q * ε) hnn hle x)
      convex_univ (Set.mem_univ u₂) (Set.mem_univ u₁)
    simpa using hmv
  have hf_bij : Function.Bijective f := by
    constructor
    · intro z₁ z₂ hEq
      have hfst : euc4FstCLM z₁ = euc4FstCLM z₂ := by
        have := congrArg euc4FstCLM hEq
        simpa [f, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      have hsnd : euc4SndCLM z₁ + mobiusStepDisp r_cut (χ (euc4FstCLM z₁) * ε) (euc4SndCLM z₁) =
          euc4SndCLM z₂ + mobiusStepDisp r_cut (χ (euc4FstCLM z₁) * ε) (euc4SndCLM z₂) := by
        have := congrArg euc4SndCLM hEq
        simpa [f, hfst, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      have hdist := (hLip (euc4FstCLM z₁)).dist_le_mul (euc4SndCLM z₁) (euc4SndCLM z₂)
      rw [dist_eq_norm, dist_eq_norm] at hdist
      have hsub : euc4SndCLM z₁ - euc4SndCLM z₂ =
          -(mobiusStepDisp r_cut (χ (euc4FstCLM z₁) * ε) (euc4SndCLM z₁) -
            mobiusStepDisp r_cut (χ (euc4FstCLM z₁) * ε) (euc4SndCLM z₂)) := by
        rw [← sub_eq_zero]
        calc (euc4SndCLM z₁ - euc4SndCLM z₂) - -(mobiusStepDisp r_cut (χ (euc4FstCLM z₁) * ε) (euc4SndCLM z₁) -
              mobiusStepDisp r_cut (χ (euc4FstCLM z₁) * ε) (euc4SndCLM z₂))
            = (euc4SndCLM z₁ + mobiusStepDisp r_cut (χ (euc4FstCLM z₁) * ε) (euc4SndCLM z₁)) -
              (euc4SndCLM z₂ + mobiusStepDisp r_cut (χ (euc4FstCLM z₁) * ε) (euc4SndCLM z₂)) := by abel
          _ = 0 := sub_eq_zero.mpr hsnd
      have hn : ‖euc4SndCLM z₁ - euc4SndCLM z₂‖ = 0 := by
        have h1 : ‖euc4SndCLM z₁ - euc4SndCLM z₂‖ ≤ (1 / 2 : ℝ) * ‖euc4SndCLM z₁ - euc4SndCLM z₂‖ :=
          calc ‖euc4SndCLM z₁ - euc4SndCLM z₂‖
              = ‖mobiusStepDisp r_cut (χ (euc4FstCLM z₁) * ε) (euc4SndCLM z₁) -
                  mobiusStepDisp r_cut (χ (euc4FstCLM z₁) * ε) (euc4SndCLM z₂)‖ := by rw [hsub, norm_neg]
            _ ≤ (1 / 2 : ℝ) * ‖euc4SndCLM z₁ - euc4SndCLM z₂‖ := by simpa using hdist
        linarith [norm_nonneg (euc4SndCLM z₁ - euc4SndCLM z₂)]
      have hsnd_eq : euc4SndCLM z₁ = euc4SndCLM z₂ := sub_eq_zero.mp (norm_eq_zero.mp hn)
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
      exact congrArg euc2ProdToEuc4 (Prod.ext hfst hsnd_eq)
    · intro y
      let q := euc4FstCLM y
      let w := euc4SndCLM y
      let T : Euc 2 → Euc 2 := fun v => w - mobiusStepDisp r_cut (χ q * ε) v
      have hT : ContractingWith (1 / 2 : NNReal) T := by
        refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u₁ u₂ => ?_⟩
        change dist (w - mobiusStepDisp r_cut (χ q * ε) u₁) (w - mobiusStepDisp r_cut (χ q * ε) u₂) ≤ _
        rw [dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev, ← dist_eq_norm]
        simpa using (hLip q).dist_le_mul u₁ u₂
      obtain ⟨v, hv, _, _⟩ := hT.exists_fixedPoint 0 (edist_ne_top _ _)
      refine ⟨euc2ProdToEuc4 (q, v), ?_⟩
      dsimp only [f]
      have h1 : euc4FstCLM (euc2ProdToEuc4 (q, v)) = q := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (q, v))).1 = q; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h2 : euc4SndCLM (euc2ProdToEuc4 (q, v)) = v := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (q, v))).2 = v; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [h1, h2]
      have hvw : v + mobiusStepDisp r_cut (χ q * ε) v = w := by
        calc v + mobiusStepDisp r_cut (χ q * ε) v
            = T v + mobiusStepDisp r_cut (χ q * ε) v :=
              congrArg (fun x : Euc 2 => x + mobiusStepDisp r_cut (χ q * ε) v) hv.symm
          _ = w := sub_add_cancel w _
      rw [hvw]
      exact euc2ProdToEuc4_euc4ToEuc2Prod y
  -- Block-triangular derivative is injective (hence bijective) everywhere on `Euc 4`:
  have hf_df : ∀ z : Euc 4, Function.Bijective (fderiv ℝ f z) := fun z => by
    have hinj : Function.Injective (fderiv ℝ f z) := by
      rw [injective_iff_map_eq_zero]
      intro dz hdz
      have hfst_comp : euc4FstCLM ∘ f = euc4FstCLM := by
        funext x; change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hfst_dz : euc4FstCLM dz = 0 := by
        have h1 : fderiv ℝ (euc4FstCLM ∘ f) z = euc4FstCLM.comp (fderiv ℝ f z) := by
          rw [fderiv_comp z euc4FstCLM.differentiableAt (hf_cd.differentiable (by simp) z), euc4FstCLM.fderiv]
        have h2 : fderiv ℝ (euc4FstCLM ∘ f) z = euc4FstCLM := by
          rw [hfst_comp]; exact euc4FstCLM.fderiv
        have h3 := congrArg (fun L : Euc 4 →L[ℝ] Euc 2 => L dz) (h2.symm.trans h1)
        simp only [ContinuousLinearMap.comp_apply, hdz, map_zero] at h3
        exact h3
      -- Since `euc4FstCLM dz = 0`, `dz = euc2ProdToEuc4 (0, dv)` lies purely in the fiber!
      let dv := euc4SndCLM dz
      have hdz_eq : dz = euc2ProdToEuc4CLM (0, dv) := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod dz]
        exact congrArg euc2ProdToEuc4 (Prod.ext hfst_dz rfl)
      let q := euc4FstCLM z
      let w := euc4SndCLM z
      let g : Euc 2 → Euc 4 := fun v => euc2ProdToEuc4 (q, v)
      have hg_fderiv : HasFDerivAt g (euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))) w :=
        euc2ProdToEuc4CLM.hasFDerivAt.comp w ((hasFDerivAt_const q w).prodMk (hasFDerivAt_id w))
      have hcomp_eq : euc4SndCLM ∘ f ∘ g = fun v => v + mobiusStepDisp r_cut (χ q * ε) v := by
        funext v
        change (euc4ToEuc2Prod (f (euc2ProdToEuc4 (q, v)))).2 = _
        dsimp only [f]
        have hq1 : euc4FstCLM (euc2ProdToEuc4 (q, v)) = q := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (q, v))).1 = q; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hv1 : euc4SndCLM (euc2ProdToEuc4 (q, v)) = v := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (q, v))).2 = v; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hq1, hv1]; exact (congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 _))
      have hgw : g w = z := euc2ProdToEuc4_euc4ToEuc2Prod z
      have hcomp_fd : HasFDerivAt (euc4SndCLM ∘ f ∘ g)
          (euc4SndCLM.comp ((fderiv ℝ f z).comp (euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))))) w := by
        have hfg : HasFDerivAt (f ∘ g)
            ((fderiv ℝ f z).comp (euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2)))) w := by
          have h1 := (hf_cd.differentiable (by simp) (g w)).hasFDerivAt.comp w hg_fderiv
          rwa [hgw] at h1
        exact euc4SndCLM.hasFDerivAt.comp w hfg
      have hb := hχ_bounds q
      have hnn : 0 ≤ χ q * ε := mul_nonneg hb.1 hε0.le
      have hle : χ q * ε ≤ ε := mul_le_of_le_one_left hε0.le hb.2
      have hcd_q : ContDiff ℝ ∞ (mobiusStepDisp r_cut (χ q * ε)) :=
        contDiffOn_univ.mp <|
          (show ContDiffOn ℝ ∞ ((fun p : ℝ × Euc 2 => mobiusStepDisp r_cut p.1 p.2) ∘
              (fun w : Euc 2 => (χ q * ε, w))) Set.univ from
            (mobiusStepDisp_contDiffOn hrc0 hrc1).comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ _ => by
              change |χ q * ε| < 1 / 2; rw [abs_of_nonneg hnn]; linarith)
      have hcomp_fd2 : HasFDerivAt (fun v => v + mobiusStepDisp r_cut (χ q * ε) v)
          (ContinuousLinearMap.id ℝ (Euc 2) + fderiv ℝ (mobiusStepDisp r_cut (χ q * ε)) w) w :=
        (hasFDerivAt_id w).add (hcd_q.differentiable (by simp) w).hasFDerivAt
      rw [hcomp_eq] at hcomp_fd
      have hEq_fd := hcomp_fd.unique hcomp_fd2
      have hdv_zero : dv + fderiv ℝ (mobiusStepDisp r_cut (χ q * ε)) w dv = 0 := by
        have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L dv) hEq_fd.symm
        simp only [add_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at h1
        rw [← hdz_eq, hdz, map_zero] at h1
        exact h1
      have hdv_norm : ‖dv‖ ≤ (1 / 2 : ℝ) * ‖dv‖ := by
        have heq : dv = -(fderiv ℝ (mobiusStepDisp r_cut (χ q * ε)) w dv) := eq_neg_of_add_eq_zero_left hdv_zero
        calc ‖dv‖ = ‖fderiv ℝ (mobiusStepDisp r_cut (χ q * ε)) w dv‖ := (congrArg norm heq).trans (norm_neg _)
          _ ≤ ‖fderiv ℝ (mobiusStepDisp r_cut (χ q * ε)) w‖ * ‖dv‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (1 / 2 : ℝ) * ‖dv‖ := mul_le_mul_of_nonneg_right (hHalf (χ q * ε) hnn hle w) (norm_nonneg dv)
      have hdv0 : dv = 0 := norm_eq_zero.mp (by linarith [norm_nonneg dv])
      rw [hdz_eq, hdv0]
      exact euc2ProdToEuc4CLM.map_zero
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  exact childALead07_smoothEucDiffeo4_of_bijective hf_cd hf_bij hf_df


end FingerMoveModel4D



#print axioms Poincare4DModern.Core.mobiusStepDisp_exists_half_lip
#print axioms Poincare4DModern.Core.childALead07_exists_stepDiffeo4D

end Poincare4DModern.Core
