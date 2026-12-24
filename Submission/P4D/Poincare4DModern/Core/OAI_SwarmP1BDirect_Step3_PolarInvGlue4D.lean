import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_ModelDisk4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Module 6A-1b: Closed-Form Polar Right-Inverse Glue

Exports `p1bStep3_polarCollar_rightInv_glue`: explicit closed-form radial-normal map `Q(z, w)`
right-inverting `p1bStep3_polarCollarMap η ρ_base 1` on the outer annulus, gluing any globally
framing-injective `SmoothCap4D b` in `Euc4` with `g.chart` into an embedded model disk
`D_parent : ambientSelfMap` with `DiffeoOn D_parent (zeroSlice closedUnitDisk)` and exact
`SameBoundaryGerm D_parent g.chart`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

set_option maxHeartbeats 800000 in
/-- Closed-form right-inverse glue (`p1bStep3_polarCollar_rightInv_glue`):
Given a globally framing-injective `C : SmoothCap4D b` in `Euc4` agreeing on `r_col ≤ ‖p.1‖` with
`complexTwoToEuc4CLE_A8 ∘ g.chart ∘ p1bStep3_polarCollarMap η ρ_base 1`, glues `C` smoothly with
`g.chart` via the explicit closed-form radial-normal map `Q(z, w)` into an embedded model disk
`D_parent : ambientSelfMap` with `DiffeoOn D_parent (zeroSlice closedUnitDisk)` and exact
`SameBoundaryGerm D_parent g.chart`! -/
theorem p1bStep3_polarCollar_rightInv_glue
    (g : FramedCircle) {η ρ_base : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1 / 2) (hρ0 : 0 < ρ_base) (hρ_small : ρ_base < η / 16)
    {b : FramedDiskBoundary Euc4 (∅ : Set Euc4)}
    (_hb_eq : ∀ p : attachingRegion,
      b.map p = complexTwoToEuc4CLE_A8 (g.chart (p1bStep3_polarCollarMap η ρ_base 1 (handleToEuc4 p.1))))
    (C : SmoothCap4D b) (hC_inj : Function.Injective C.disc.framing)
    {r_col : ℝ} (hrcol_lt : r_col < 1)
    (hC_col : ∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ →
      C.disc.framing p = complexTwoToEuc4CLE_A8 (g.chart (p1bStep3_polarCollarMap η ρ_base 1 (handleToEuc4 p))))
    (hC_disj_outer : Disjoint (complexTwoToEuc4CLE_A8.symm '' (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}))
      (g.chart '' ({z : ℂ | 1 - ρ_base < ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ))))
    (hg_ann_dif : DiffeoOn g.chart (closedUnitAnnulus (1 - 2 * ρ_base) ×ˢ ({(0 : ℂ)} : Set ℂ)))
    {U_priv : Set complexTwoSpace}
    (hC_in_U : complexTwoToEuc4CLE_A8.symm '' (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ⊆ U_priv)
    (hg_in_U : g.chart '' ({z : ℂ | 1 - 2 * ρ_base ≤ ‖z‖ ∧ ‖z‖ < 1} ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ U_priv) :
    ∃ D_parent : ambientSelfMap,
      DiffeoOn D_parent (zeroSlice closedUnitDisk) ∧
      SameBoundaryGerm D_parent g.chart ∧
      D_parent '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_priv := by
  classical
  have hρ32 : ρ_base < 1 / 32 := by linarith
  let a_lo : ℝ := 1 / 4
  let a_hi : ℝ := 1 - 2 * ρ_base
  have ha_lt : a_lo < a_hi := by dsimp [a_lo, a_hi]; linarith
  let ψ_rad : ℝ → ℝ := fun r => Real.smoothTransition ((r - a_lo) / (a_hi - a_lo))
  have hψ_cd : ContDiff ℝ ∞ ψ_rad :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hψ_zero : ∀ r, r ≤ a_lo → ψ_rad r = 0 := fun r hr =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hψ_one : ∀ r, a_hi ≤ r → ψ_rad r = 1 := fun r hr =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith))
  have hψ_nonneg : ∀ r, 0 ≤ ψ_rad r := fun r => Real.smoothTransition.nonneg _
  have hψ_le_one : ∀ r, ψ_rad r ≤ 1 := fun r => Real.smoothTransition.le_one _
  have hψ_mono : Monotone ψ_rad := fun r₁ r₂ hle =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))
  have hψ_deriv_nn : ∀ r, 0 ≤ deriv ψ_rad r := fun r =>
    hψ_mono.deriv_nonneg
  -- Explicit closed-form `Q(z, w) = (u_Q(z, w), v_Q(w))` right inverse of `polarCollarMap η ρ_base 1`.
  let u_Q : complexTwoSpace → Euc2 := fun p =>
    if ‖p.1‖ ≤ a_lo then euc2ToComplex_A9.symm p.1
    else (1 + ψ_rad ‖p.1‖ * Real.sqrt (ρ_base ^ 2 - p.2.im ^ 2) / ‖p.1‖) • euc2ToComplex_A9.symm p.1
  let v_Q : ℂ → Euc2 := fun w => WithLp.toLp 2 ![(8 / ρ_base) * w.re, 8 * Real.arcsin (w.im / ρ_base)]
  let Q : complexTwoSpace → Euc4 := fun p => euc2ProdToEuc4 (u_Q p, v_Q p.2)
  have huQ_eq_pos : ∀ p : complexTwoSpace, 0 < ‖p.1‖ →
      u_Q p = (1 + ψ_rad ‖p.1‖ * Real.sqrt (ρ_base ^ 2 - p.2.im ^ 2) / ‖p.1‖) • euc2ToComplex_A9.symm p.1 := by
    intro p hpos
    unfold u_Q; split_ifs with hle
    · rw [hψ_zero _ hle, zero_mul, zero_div, add_zero, one_smul]
    · rfl
  have huQ_norm : ∀ p : complexTwoSpace, |p.2.im| ≤ ρ_base →
      ‖u_Q p‖ = ‖p.1‖ + ψ_rad ‖p.1‖ * Real.sqrt (ρ_base ^ 2 - p.2.im ^ 2) := by
    intro p hw
    by_cases hle : ‖p.1‖ ≤ a_lo
    · unfold u_Q; rw [ite_eq_left hle, hψ_zero _ hle, zero_mul, add_zero, LinearIsometryEquiv.norm_map]
    · push Not at hle
      have hpos : 0 < ‖p.1‖ := lt_trans (by positivity : (0 : ℝ) < a_lo) hle
      rw [huQ_eq_pos p hpos, norm_smul, LinearIsometryEquiv.norm_map]
      have hfac : 0 ≤ 1 + ψ_rad ‖p.1‖ * Real.sqrt (ρ_base ^ 2 - p.2.im ^ 2) / ‖p.1‖ :=
        add_nonneg zero_le_one (div_nonneg (mul_nonneg (hψ_nonneg _) (Real.sqrt_nonneg _)) hpos.le)
      rw [Real.norm_of_nonneg hfac, add_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
  have hQ_rightInv : ∀ p : complexTwoSpace,
      1 - 2 * ρ_base ≤ ‖p.1‖ → |p.2.im| < ρ_base / 16 → |p.2.re| < ρ_base / 16 →
      p1bStep3_polarCollarMap η ρ_base 1 (Q p) = p := by
    intro p hz hw_im hw_re
    have hw_le : |p.2.im| ≤ ρ_base := by linarith
    have hsq_pos : 0 ≤ ρ_base ^ 2 - p.2.im ^ 2 := by
      have : p.2.im ^ 2 ≤ ρ_base ^ 2 := by rw [← sq_abs p.2.im]; nlinarith [abs_nonneg p.2.im]
      linarith
    have hsqrt_gt : ρ_base / 2 < Real.sqrt (ρ_base ^ 2 - p.2.im ^ 2) := by
      rw [Real.lt_sqrt (by positivity)]
      have h1 : p.2.im ^ 2 ≤ (ρ_base / 16) ^ 2 := by rw [← sq_abs p.2.im]; nlinarith [abs_nonneg p.2.im]
      nlinarith
    have hu_norm : ‖u_Q p‖ = ‖p.1‖ + Real.sqrt (ρ_base ^ 2 - p.2.im ^ 2) := by
      rw [huQ_norm p hw_le, hψ_one _ hz, one_mul]
    have hu_ge : 1 - η / 8 ≤ ‖u_Q p‖ := by linarith
    have hu_gt_half : 1 - η / 2 < ‖(euc4ToEuc2Prod (Q p)).1‖ := by
      simp only [Q, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
    have hu_pos : 0 < ‖u_Q p‖ := by linarith
    have hdiv_le : |p.2.im / ρ_base| ≤ 1 := by
      rw [abs_div, abs_of_pos hρ0]; exact (div_le_one hρ0).mpr hw_le
    have hv1_div : (v_Q p.2) 1 / 8 = Real.arcsin (p.2.im / ρ_base) := by
      simp [v_Q]
    have hsin : Real.sin ((v_Q p.2) 1 / 8) = p.2.im / ρ_base := by
      rw [hv1_div, Real.sin_arcsin (abs_le.mp hdiv_le).1 (abs_le.mp hdiv_le).2]
    have hcos : ρ_base * Real.cos ((v_Q p.2) 1 / 8) = Real.sqrt (ρ_base ^ 2 - p.2.im ^ 2) := by
      rw [hv1_div, Real.cos_arcsin]
      have h1 : 1 - (p.2.im / ρ_base) ^ 2 = (ρ_base ^ 2 - p.2.im ^ 2) / ρ_base ^ 2 := by field_simp [hρ0.ne']
      rw [h1, Real.sqrt_div hsq_pos, Real.sqrt_sq hρ0.le]; field_simp [hρ0.ne']
    rw [p1bStep3_polarCollarMap_eq_outer hu_gt_half]
    simp only [Q, euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep3_radNorm2D,
      p1bStep3_collarChi_one hη0 hu_ge, mul_one, sub_self, zero_mul, zero_add, one_mul, hcos, hsin]
    apply Prod.ext
    · rw [hu_norm, add_sub_cancel_right]
      have hpos1 : 0 < ‖p.1‖ := by linarith
      rw [huQ_eq_pos p hpos1, hψ_one _ hz, one_mul, map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul]
      have hfac : (‖p.1‖ / (‖p.1‖ + Real.sqrt (ρ_base ^ 2 - p.2.im ^ 2))) *
          (1 + Real.sqrt (ρ_base ^ 2 - p.2.im ^ 2) / ‖p.1‖) = 1 := by
        field_simp [hpos1.ne', (by linarith : ‖p.1‖ + Real.sqrt (ρ_base ^ 2 - p.2.im ^ 2) ≠ 0)]
      rw [hfac, one_smul]
    · apply Complex.ext
      · simp only [v_Q, Matrix.cons_val_zero]; field_simp [hρ0.ne']
      · simp only; field_simp [hρ0.ne']
  -- Smoothness & bijective Jacobian of `Q` at every `(z, 0)` with `‖z‖ ≤ 1 - ρ_base`.
  let U_Q : Set complexTwoSpace := {p : complexTwoSpace | |p.2.im| < ρ_base / 2}
  have hUQ_open : IsOpen U_Q :=
    isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_snd)) continuous_const
  have hvQ_cd : ContDiffOn ℝ ∞ v_Q {w : ℂ | |w.im| < ρ_base / 2} := by
    have hre : ContDiff ℝ ∞ (fun w : ℂ => (8 / ρ_base) * w.re) := contDiff_const.mul Complex.reCLM.contDiff
    have him : ContDiffOn ℝ ∞ (fun w : ℂ => 8 * Real.arcsin (w.im / ρ_base)) {w : ℂ | |w.im| < ρ_base / 2} := by
      intro w hw
      change |w.im| < ρ_base / 2 at hw
      have hlt1 : |w.im / ρ_base| < 1 := by
        rw [abs_div, abs_of_pos hρ0, div_lt_one hρ0]; linarith
      have hne1 : w.im / ρ_base ≠ -1 := fun h => by rw [h] at hlt1; norm_num at hlt1
      have hne2 : w.im / ρ_base ≠ 1 := fun h => by rw [h] at hlt1; norm_num at hlt1
      have ha : ContDiffAt ℝ ∞ Real.arcsin (w.im / ρ_base) :=
        Real.contDiffAt_arcsin (n := ∞) hne1 hne2
      exact (contDiffAt_const.mul (ha.comp w (Complex.imCLM.contDiff.contDiffAt.div_const ρ_base))).contDiffWithinAt
    intro w hw
    have hfin : ContDiffAt ℝ ∞ (fun y : ℂ => ![(8 / ρ_base) * y.re, 8 * Real.arcsin (y.im / ρ_base)]) w := by
      refine contDiffAt_pi.mpr fun i => ?_
      fin_cases i
      · exact hre.contDiffAt
      · exact him.contDiffAt ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds hw)
    exact ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp _ hfin).contDiffWithinAt
  have hQ_cd : ContDiffOn ℝ ∞ Q U_Q := by
    intro p hp
    have hu_at : ContDiffAt ℝ ∞ u_Q p := by
      by_cases hlt : ‖p.1‖ < a_lo
      · have hev : u_Q =ᶠ[𝓝 p] fun q : complexTwoSpace => euc2ToComplex_A9.symm q.1 := by
          filter_upwards [(isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).mem_nhds hlt] with q hq
          unfold u_Q; exact ite_eq_left hq.le
        exact (euc2ToComplex_A9.symm.contDiff.contDiffAt.comp p contDiffAt_fst).congr_of_eventuallyEq hev
      · push Not at hlt
        have hpos : 0 < ‖p.1‖ := lt_of_lt_of_le (by positivity : (0 : ℝ) < a_lo) hlt
        have hev : u_Q =ᶠ[𝓝 p] fun q : complexTwoSpace =>
            (1 + ψ_rad ‖q.1‖ * Real.sqrt (ρ_base ^ 2 - q.2.im ^ 2) / ‖q.1‖) • euc2ToComplex_A9.symm q.1 := by
          filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).mem_nhds hpos] with q hq
          exact huQ_eq_pos q hq
        have hnz : p.1 ≠ 0 := norm_pos_iff.mp hpos
        have hnorm_cd : ContDiffAt ℝ ∞ (fun q : complexTwoSpace => ‖q.1‖) p :=
          (contDiffAt_norm (𝕜 := ℝ) hnz).comp p contDiffAt_fst
        have hp' : |p.2.im| < ρ_base / 2 := hp
        have hsq_pos : ρ_base ^ 2 - p.2.im ^ 2 ≠ 0 := by
          have : p.2.im ^ 2 ≤ (ρ_base / 2) ^ 2 := by rw [← sq_abs p.2.im]; nlinarith [abs_nonneg p.2.im, hp']
          nlinarith
        have hsqrt_cd : ContDiffAt ℝ ∞ (fun q : complexTwoSpace => Real.sqrt (ρ_base ^ 2 - q.2.im ^ 2)) p :=
          (ContDiffAt.sqrt (contDiffAt_const.sub ((Complex.imCLM.contDiff.contDiffAt.comp p contDiffAt_snd).pow 2)) hsq_pos)
        have hscal : ContDiffAt ℝ ∞ (fun q : complexTwoSpace =>
            1 + ψ_rad ‖q.1‖ * Real.sqrt (ρ_base ^ 2 - q.2.im ^ 2) / ‖q.1‖) p :=
          contDiffAt_const.add (((hψ_cd.contDiffAt.comp p hnorm_cd).mul hsqrt_cd).div hnorm_cd hpos.ne')
        exact (hscal.smul (euc2ToComplex_A9.symm.contDiff.contDiffAt.comp p contDiffAt_fst)).congr_of_eventuallyEq hev
    have hv_at : ContDiffAt ℝ ∞ (fun q : complexTwoSpace => v_Q q.2) p :=
      (hvQ_cd.contDiffAt ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds hp)).comp p contDiffAt_snd
    exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp _ (hu_at.prodMk hv_at)).contDiffWithinAt
  have hQ_bij : ∀ z : ℂ, Function.Bijective (fderiv ℝ Q (z, 0)) := by
    intro z
    have hp_U : (z, (0 : ℂ)) ∈ U_Q := by simp [U_Q, hρ0]
    have hQ_diff : DifferentiableAt ℝ Q (z, 0) := (hQ_cd.contDiffAt (hUQ_open.mem_nhds hp_U)).differentiableAt (by simp)
    have hinj : Function.Injective (fderiv ℝ Q (z, 0)) := by
      intro h₁ h₂ hEq
      have h0 : fderiv ℝ Q (z, 0) (h₁ - h₂) = 0 := by rw [map_sub, hEq, sub_self]
      set h := h₁ - h₂
      -- First show `h.2 = 0` from the `v_Q` component!
      have hv_d0 : DifferentiableAt ℝ v_Q 0 :=
        (hvQ_cd.contDiffAt ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds
          (by simp [hρ0]))).differentiableAt (by simp)
      have hv_comp : fderiv ℝ v_Q 0 h.2 = 0 := by
        have hcomp : (euc4SndCLM ∘ Q) = (v_Q ∘ Prod.snd) := by
          ext q i; simp [Q, euc4SndCLM]
        have hfd := fderiv_comp (z, (0 : ℂ)) (euc4SndCLM.differentiableAt) hQ_diff
        have h1 : fderiv ℝ (v_Q ∘ Prod.snd) (z, 0) h = 0 := by
          rw [← hcomp, hfd, ContinuousLinearMap.comp_apply, h0, map_zero]
        have h2 : HasFDerivAt (v_Q ∘ Prod.snd)
            ((fderiv ℝ v_Q 0).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) (z, (0 : ℂ)) :=
          hv_d0.hasFDerivAt.comp (z, (0 : ℂ)) (hasFDerivAt_snd (𝕜 := ℝ) (p := (z, (0 : ℂ))))
        rw [h2.fderiv] at h1; exact h1
      have hv_re : (8 / ρ_base) * h.2.re = 0 := by
        have hproj : HasFDerivAt (fun w : ℂ => (v_Q w) 0) ((8 / ρ_base) • Complex.reCLM) 0 := by
          have : (fun w : ℂ => (v_Q w) 0) = fun w : ℂ => (8 / ρ_base) * w.re := by ext w; simp [v_Q]
          rw [this]; exact Complex.reCLM.hasFDerivAt.const_mul (8 / ρ_base)
        have h1 : HasFDerivAt (fun w : ℂ => (v_Q w) 0) ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (fderiv ℝ v_Q 0)) 0 :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp (0 : ℂ) hv_d0.hasFDerivAt
        have heq := h1.unique hproj
        have := congrArg (fun L : ℂ →L[ℝ] ℝ => L h.2) heq
        simpa [hv_comp] using this.symm
      have hv_im : (8 / ρ_base) * h.2.im = 0 := by
        have harc : HasDerivAt (fun t : ℝ => 8 * Real.arcsin (t / ρ_base)) (8 / ρ_base) 0 := by
          have h1 : HasDerivAt Real.arcsin 1 (0 / ρ_base) := by
            rw [zero_div]; simpa using Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
          have h2 : HasDerivAt (fun t : ℝ => t / ρ_base) (1 / ρ_base) 0 := (hasDerivAt_id 0).div_const ρ_base
          have h3 := (h1.comp 0 h2).const_mul 8
          change HasDerivAt (fun t : ℝ => 8 * Real.arcsin (t / ρ_base)) (8 * (1 * (1 / ρ_base))) 0 at h3
          rwa [one_mul, mul_one_div] at h3
        have hproj : HasFDerivAt (fun w : ℂ => (v_Q w) 1) ((8 / ρ_base) • Complex.imCLM) 0 := by
          have : (fun w : ℂ => (v_Q w) 1) = (fun t : ℝ => 8 * Real.arcsin (t / ρ_base)) ∘ Complex.imCLM := by
            ext w; simp [v_Q]
          rw [this]; exact harc.comp_hasFDerivAt 0 Complex.imCLM.hasFDerivAt
        have h1 : HasFDerivAt (fun w : ℂ => (v_Q w) 1) ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (fderiv ℝ v_Q 0)) 0 :=
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp (0 : ℂ) hv_d0.hasFDerivAt
        have heq := h1.unique hproj
        have := congrArg (fun L : ℂ →L[ℝ] ℝ => L h.2) heq
        simpa [hv_comp] using this.symm
      have hh2 : h.2 = 0 := Complex.ext
        ((mul_eq_zero.mp hv_re).resolve_left (by positivity))
        ((mul_eq_zero.mp hv_im).resolve_left (by positivity))
      -- Next show `h.1 = 0` from the `u_Q(·, 0)` slice (coercive radial map!).
      let g₀ : ℂ → ℂ := fun w => euc2ToComplex_A9 (u_Q (w, 0))
      have hg₀_zero : fderiv ℝ g₀ z h.1 = 0 := by
        have hpair : HasFDerivAt (fun w : ℂ => (w, (0 : ℂ)))
            (ContinuousLinearMap.inl ℝ ℂ ℂ) z := (hasFDerivAt_id z).prodMk (hasFDerivAt_const _ z)
        have htot : HasFDerivAt g₀
            ((euc2ToComplex_A9.toContinuousLinearMap.comp euc4FstCLM).comp
              ((fderiv ℝ Q (z, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ))) z := by
          have h0 := (euc2ToComplex_A9.toContinuousLinearMap.comp euc4FstCLM).hasFDerivAt.comp z
            (hQ_diff.hasFDerivAt.comp z hpair)
          convert h0 using 1
          ext w; simp [g₀, Q, euc4FstCLM]
        rw [htot.fderiv]
        change euc2ToComplex_A9 (euc4FstCLM (fderiv ℝ Q (z, 0) (h.1, 0))) = 0
        rw [show (h.1, (0 : ℂ)) = h from Prod.ext rfl hh2.symm, h0, map_zero, map_zero]
      have hh1 : h.1 = 0 := by
        by_cases hlt : ‖z‖ < a_lo
        · have hev : g₀ =ᶠ[𝓝 z] id := by
            filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with w hw
            simp only [g₀, u_Q, ite_eq_left hw.le, LinearIsometryEquiv.apply_symm_apply, id_eq]
          rw [hev.fderiv_eq, fderiv_id] at hg₀_zero; exact hg₀_zero
        · push Not at hlt
          have hpos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity : (0 : ℝ) < a_lo) hlt
          have hnz : z ≠ 0 := norm_pos_iff.mp hpos
          let f_rad : ℝ → ℝ := fun t => t + ρ_base * ψ_rad t
          have hf_rad_d : HasDerivAt f_rad (1 + ρ_base * deriv ψ_rad ‖z‖) ‖z‖ :=
            (hasDerivAt_id ‖z‖).add (((hψ_cd.differentiable (by simp) ‖z‖).hasDerivAt).const_mul ρ_base)
          have hev : g₀ =ᶠ[𝓝 z] fun w : ℂ => (f_rad ‖w‖ / ‖w‖) • w := by
            filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hpos] with w hw
            simp only [g₀, huQ_eq_pos (w, 0) hw, map_smul, LinearIsometryEquiv.apply_symm_apply,
              Complex.zero_im, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hρ0.le, f_rad]
            congr 1; field_simp [hw.ne']
          have hnorm_fd : HasFDerivAt (fun w : ℂ => ‖w‖) ((‖z‖⁻¹ : ℝ) • innerSL ℝ z) z := by
            have hsq : HasFDerivAt (fun w : ℂ => @inner ℝ _ _ w w) ((2 : ℝ) • innerSL ℝ z) z := by
              refine ((hasFDerivAt_id (𝕜 := ℝ) z).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) z)).congr_fderiv ?_
              ext v; simp [real_inner_comm v z]; ring
            have hpos_i : 0 < @inner ℝ _ _ z z := by rw [real_inner_self_eq_norm_sq]; exact pow_pos hpos 2
            have hsqrt := (Real.hasDerivAt_sqrt hpos_i.ne').comp_hasFDerivAt
              (f := fun w : ℂ => @inner ℝ _ _ w w) z hsq
            have heq_n : (Real.sqrt ∘ fun w : ℂ => @inner ℝ _ _ w w) = fun w : ℂ => ‖w‖ := funext fun w => by
              change Real.sqrt (@inner ℝ _ _ w w) = ‖w‖
              rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg w)]
            rw [heq_n] at hsqrt
            refine hsqrt.congr_fderiv ?_; ext v
            simp only [smul_apply, real_inner_self_eq_norm_sq, Real.sqrt_sq hpos.le, smul_eq_mul]
            field_simp [hpos.ne']
          have hq_d : HasDerivAt (fun t : ℝ => f_rad t / t)
              (((1 + ρ_base * deriv ψ_rad ‖z‖) * ‖z‖ - f_rad ‖z‖) / ‖z‖ ^ 2) ‖z‖ := by
            have h0 := hf_rad_d.div (hasDerivAt_id ‖z‖) hpos.ne'
            change HasDerivAt (fun t : ℝ => f_rad t / t)
              (((1 + ρ_base * deriv ψ_rad ‖z‖) * ‖z‖ - f_rad ‖z‖ * 1) / ‖z‖ ^ 2) ‖z‖ at h0
            rwa [mul_one] at h0
          have htot : HasFDerivAt (fun w : ℂ => (f_rad ‖w‖ / ‖w‖) • w)
              ((f_rad ‖z‖ / ‖z‖) • ContinuousLinearMap.id ℝ ℂ +
                (((((1 + ρ_base * deriv ψ_rad ‖z‖) * ‖z‖ - f_rad ‖z‖) / ‖z‖ ^ 2) •
                  ((‖z‖⁻¹ : ℝ) • innerSL ℝ z)).smulRight z)) z := by
            exact (hq_d.comp_hasFDerivAt (f := fun w : ℂ => ‖w‖) z hnorm_fd).smul
              (hasFDerivAt_id (𝕜 := ℝ) z)
          rw [hev.fderiv_eq, htot.fderiv] at hg₀_zero
          have hinner0 : @inner ℝ ℂ _ (fderiv ℝ (fun w : ℂ => (f_rad ‖w‖ / ‖w‖) • w) z h.1) h.1 = 0 := by
            rw [htot.fderiv, hg₀_zero, inner_zero_left]
          rw [htot.fderiv] at hinner0
          simp only [add_apply, ContinuousLinearMap.smulRight_apply,
            smul_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
            inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
            real_inner_comm h.1 z, smul_eq_mul] at hinner0
          set ip := @inner ℝ ℂ _ z h.1
          have hinner0' : (f_rad ‖z‖ / ‖z‖) * ‖h.1‖ ^ 2 +
              (((1 + ρ_base * deriv ψ_rad ‖z‖) * ‖z‖ - f_rad ‖z‖) / ‖z‖ ^ 2) * (‖z‖⁻¹ * ip) * ip = 0 := by
            simpa [ip, real_inner_comm] using hinner0
          have hcs : ip ^ 2 ≤ ‖z‖ ^ 2 * ‖h.1‖ ^ 2 := by
            have := abs_real_inner_le_norm z h.1
            nlinarith [abs_nonneg ip, sq_abs ip, norm_nonneg z, norm_nonneg h.1]
          have hrew : (f_rad ‖z‖ / ‖z‖) * ‖h.1‖ ^ 2 +
              (((1 + ρ_base * deriv ψ_rad ‖z‖) * ‖z‖ - f_rad ‖z‖) / ‖z‖ ^ 2) * (‖z‖⁻¹ * ip) * ip =
              (f_rad ‖z‖ / ‖z‖ ^ 3) * (‖z‖ ^ 2 * ‖h.1‖ ^ 2 - ip ^ 2) +
              ((1 + ρ_base * deriv ψ_rad ‖z‖) / ‖z‖ ^ 2) * ip ^ 2 := by
            field_simp [hpos.ne']; ring
          have hfr_ge : ‖z‖ ≤ f_rad ‖z‖ := by dsimp [f_rad]; nlinarith [hψ_nonneg ‖z‖]
          have hfp_ge : 1 ≤ 1 + ρ_base * deriv ψ_rad ‖z‖ := by nlinarith [hψ_deriv_nn ‖z‖]
          have hterm1 : (1 / ‖z‖ ^ 2) * (‖z‖ ^ 2 * ‖h.1‖ ^ 2 - ip ^ 2) ≤
              (f_rad ‖z‖ / ‖z‖ ^ 3) * (‖z‖ ^ 2 * ‖h.1‖ ^ 2 - ip ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by linarith)
            rw [div_le_div_iff₀ (pow_pos hpos 2) (pow_pos hpos 3)]; nlinarith [pow_pos hpos 2]
          have hterm2 : (1 / ‖z‖ ^ 2) * ip ^ 2 ≤ ((1 + ρ_base * deriv ψ_rad ‖z‖) / ‖z‖ ^ 2) * ip ^ 2 :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hfp_ge (sq_nonneg _)) (sq_nonneg _)
          have hsum_ge : ‖h.1‖ ^ 2 ≤ 0 := by
            have h1 : (1 / ‖z‖ ^ 2) * (‖z‖ ^ 2 * ‖h.1‖ ^ 2 - ip ^ 2) + (1 / ‖z‖ ^ 2) * ip ^ 2 = ‖h.1‖ ^ 2 := by
              field_simp [hpos.ne']; ring
            linarith [hinner0', hrew, hterm1, hterm2, h1]
          exact norm_eq_zero.mp (by nlinarith [norm_nonneg h.1])
      exact sub_eq_zero.mp (Prod.ext hh1 hh2)
    have hfr : Module.finrank ℝ complexTwoSpace = Module.finrank ℝ Euc4 := by
      rw [Module.finrank_prod, Complex.finrank_real_complex, finrank_euclideanSpace_fin]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hinj⟩
  -- Pick `δ_cut > 0` so `r_cut := 1 - ρ_base - δ_cut` has `Q` landing in `{r_col < ‖u‖ < 1, ‖v‖ < 1}`!
  let δ_cut : ℝ := min (ρ_base / 4) ((1 - r_col) / 4)
  have hδcut_pos : 0 < δ_cut := lt_min (by positivity) (by linarith)
  let r_cut : ℝ := 1 - ρ_base - δ_cut
  let ψ_emb : Euc4 → complexTwoSpace := fun x => complexTwoToEuc4CLE_A8.symm (C.disc.extMap x)
  let D_parent : ambientSelfMap := fun p => if ‖p.1‖ < r_cut then ψ_emb (Q p) else g.chart p
  -- On the overlap band `1 - ρ_base - 2*δ_cut < ‖p.1‖ < 1 - ρ_base - δ_cut/2`, `|p.2.re|, |p.2.im| < ε_w`,
  -- `ψ_emb (Q p) = g.chart p` identically!
  let ε_w : ℝ := min (ρ_base / 16) (min (δ_cut / 4) (ρ_base * Real.sin (1 / 16)))
  have hsin16_pos : 0 < Real.sin (1 / 16 : ℝ) := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hεw_pos : 0 < ε_w := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hvQ_norm_lt : ∀ w : ℂ, |w.re| < ε_w → |w.im| < ε_w → ‖v_Q w‖ < 1 := by
    intro w hre him
    have hre1 : |(8 / ρ_base) * w.re| < 1 / 2 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 / ρ_base)]
      have h1 : |w.re| < ρ_base / 16 := lt_of_lt_of_le hre (min_le_left _ _)
      have h2 : (8 / ρ_base) * |w.re| < (8 / ρ_base) * (ρ_base / 16) := mul_lt_mul_of_pos_left h1 (by positivity)
      rw [show (8 / ρ_base) * (ρ_base / 16) = 1 / 2 by field_simp [hρ0.ne']; ring] at h2; exact h2
    have him1 : |8 * Real.arcsin (w.im / ρ_base)| < 1 / 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      have h1 : |w.im| < ρ_base * Real.sin (1 / 16) :=
        lt_of_lt_of_le him ((min_le_right _ _).trans (min_le_right _ _))
      have h2 : |w.im / ρ_base| < Real.sin (1 / 16) := by
        rw [abs_div, abs_of_pos hρ0, div_lt_iff₀ hρ0]; linarith
      have ha_lt : |Real.arcsin (w.im / ρ_base)| < 1 / 16 := by
        rw [abs_lt] at h2 ⊢
        constructor
        · rw [show -(1 / 16 : ℝ) = Real.arcsin (Real.sin (-(1 / 16))) from
            (Real.arcsin_sin (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])).symm]
          exact Real.arcsin_lt_arcsin (by rw [Real.sin_neg]; linarith [Real.sin_le_one (1 / 16)])
            (by rw [Real.sin_neg]; exact h2.1) (by linarith [Real.sin_le_one (1 / 16)])
        · rw [show (1 / 16 : ℝ) = Real.arcsin (Real.sin (1 / 16)) from
            (Real.arcsin_sin (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])).symm]
          exact Real.arcsin_lt_arcsin (by linarith [Real.sin_le_one (1 / 16)]) h2.2 (Real.sin_le_one _)
      linarith
    have hsq : ‖v_Q w‖ ^ 2 < 1 := by
      rw [euc2_norm_sq_expand]
      simp only [v_Q, Matrix.cons_val_zero, Matrix.cons_val_one]
      have ha : ((8 / ρ_base) * w.re) ^ 2 < (1 / 2) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg ((8 / ρ_base) * w.re)]
      have hb : (8 * Real.arcsin (w.im / ρ_base)) ^ 2 < (1 / 2) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (8 * Real.arcsin (w.im / ρ_base))]
      linarith
    nlinarith [norm_nonneg (v_Q w)]
  have hoverlap : ∀ p : complexTwoSpace,
      1 - ρ_base - 2 * δ_cut < ‖p.1‖ → ‖p.1‖ < 1 - ρ_base - δ_cut / 2 →
      |p.2.re| < ε_w → |p.2.im| < ε_w →
      ψ_emb (Q p) = g.chart p := by
    intro p hlo hhi hre him
    have hre16 : |p.2.re| < ρ_base / 16 := lt_of_lt_of_le hre (min_le_left _ _)
    have him16 : |p.2.im| < ρ_base / 16 := lt_of_lt_of_le him (min_le_left _ _)
    have himd4 : |p.2.im| < δ_cut / 4 := lt_of_lt_of_le him ((min_le_right _ _).trans (min_le_left _ _))
    have hδ_le_ρ : δ_cut ≤ ρ_base / 4 := min_le_left _ _
    have hδ_le_rc : δ_cut ≤ (1 - r_col) / 4 := min_le_right _ _
    have hz_ge : 1 - 2 * ρ_base ≤ ‖p.1‖ := by linarith
    have hu_n : ‖u_Q p‖ = ‖p.1‖ + Real.sqrt (ρ_base ^ 2 - p.2.im ^ 2) := by
      rw [huQ_norm p (by linarith), hψ_one _ hz_ge, one_mul]
    have hsqrt_le : Real.sqrt (ρ_base ^ 2 - p.2.im ^ 2) ≤ ρ_base :=
      Real.sqrt_le_iff.mpr ⟨hρ0.le, by nlinarith [sq_nonneg p.2.im]⟩
    have hsqrt_ge : ρ_base - δ_cut / 4 ≤ Real.sqrt (ρ_base ^ 2 - p.2.im ^ 2) := by
      rw [Real.le_sqrt (by linarith) (by rw [← sq_abs p.2.im]; nlinarith [abs_nonneg p.2.im])]
      have hsq : p.2.im ^ 2 ≤ (δ_cut / 4) ^ 2 := by rw [← sq_abs p.2.im]; nlinarith [abs_nonneg p.2.im]
      nlinarith
    have hu_le1 : ‖u_Q p‖ ≤ 1 := by linarith
    have hu_ge_rc : r_col ≤ ‖u_Q p‖ := by linarith
    have hv_le1 : ‖v_Q p.2‖ ≤ 1 := (hvQ_norm_lt p.2 hre him).le
    let sh : StandardHandle := (⟨u_Q p, mem_closedBall_zero_iff.mpr hu_le1⟩, ⟨v_Q p.2, mem_closedBall_zero_iff.mpr hv_le1⟩)
    have hsh_eq : handleToEuc4 sh = Q p := rfl
    dsimp only [ψ_emb]
    rw [← hsh_eq, C.disc.extMap_eq sh, hC_col sh hu_ge_rc, hsh_eq,
      hQ_rightInv p hz_ge him16 hre16, ContinuousLinearEquiv.symm_apply_apply]
  have hQ_inner_handle : ∀ z : ℂ, ‖z‖ ≤ 1 - ρ_base →
      ∃ u : ClosedD2, Q (z, 0) = handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) ∧
        (u : Euc2) = u_Q (z, 0) ∧ ‖(u : Euc2)‖ = ‖z‖ + ρ_base * ψ_rad ‖z‖ := by
    intro z hz
    have hnu : ‖u_Q (z, 0)‖ = ‖z‖ + ρ_base * ψ_rad ‖z‖ := by
      rw [huQ_norm (z, 0) (by simp [hρ0.le])]
      simp [Real.sqrt_sq hρ0.le, mul_comm]
    have hle1 : ‖u_Q (z, 0)‖ ≤ 1 := by
      rw [hnu]; nlinarith [hψ_le_one ‖z‖]
    have hv0 : v_Q 0 = 0 := by ext i; fin_cases i <;> simp [v_Q]
    refine ⟨⟨u_Q (z, 0), mem_closedBall_zero_iff.mpr hle1⟩, ?_, rfl, hnu⟩
    simp only [Q, handleToEuc4, hv0]
  have hD_loc : ∀ x ∈ zeroSlice closedUnitDisk, LocalDiffeoAt D_parent x := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    have hw0 : w = 0 := hw; subst hw0
    by_cases hlt : ‖z‖ < r_cut
    · have hev : D_parent =ᶠ[𝓝 (z, (0 : ℂ))] (ψ_emb ∘ Q) := by
        filter_upwards [(isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).mem_nhds hlt] with p hp
        exact ite_eq_left hp
      obtain ⟨u, huEq, _, _⟩ := hQ_inner_handle z (by dsimp only [r_cut] at hlt; linarith)
      let sh : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hC_cd : ContDiff ℝ ∞ C.disc.extMap :=
        contMDiff_iff_contDiff.mp C.disc.contMDiff_extMap
      have hψ_cd : ContDiff ℝ ∞ ψ_emb := complexTwoToEuc4CLE_A8.symm.contDiff.comp hC_cd
      have hψQ_cd : ContDiffOn ℝ ∞ (ψ_emb ∘ Q) U_Q := hψ_cd.comp_contDiffOn hQ_cd
      have hC_bij : Function.Bijective (fderiv ℝ C.disc.extMap (Q (z, 0))) := by
        rw [huEq]; simpa using C.bij_fderiv sh
      have hψ_bij : Function.Bijective (fderiv ℝ ψ_emb (Q (z, 0))) := by
        change Function.Bijective (fderiv ℝ (⇑complexTwoToEuc4CLE_A8.symm ∘ C.disc.extMap) (Q (z, 0)))
        rw [fderiv_comp _ complexTwoToEuc4CLE_A8.symm.differentiableAt (hC_cd.differentiable (by simp) _)]
        have hcle_fd : fderiv ℝ (⇑complexTwoToEuc4CLE_A8.symm) (C.disc.extMap (Q (z, 0))) =
            complexTwoToEuc4CLE_A8.symm.toContinuousLinearMap :=
          complexTwoToEuc4CLE_A8.symm.toContinuousLinearMap.fderiv
        rw [hcle_fd]
        exact complexTwoToEuc4CLE_A8.symm.bijective.comp hC_bij
      have hψQ_bij : Function.Bijective (fderiv ℝ (ψ_emb ∘ Q) (z, 0)) := by
        rw [fderiv_comp _ (hψ_cd.differentiable (by simp) _)
          ((hQ_cd.contDiffAt (hUQ_open.mem_nhds (by simp [U_Q, hρ0]))).differentiableAt (by simp))]
        exact hψ_bij.comp (hQ_bij z)
      have hsm : SmoothAt (ψ_emb ∘ Q) (z, 0) :=
        SmoothAt.of_contDiffOn hψQ_cd (hUQ_open.mem_nhds (by simp [U_Q, hρ0]))
      have hiso : (differential (ψ_emb ∘ Q) (z, 0)).IsInvertible := by
        rw [differential_eq_fderiv]; exact make_iso hψQ_bij
      exact (LocalDiffeoAt.of_iso hsm hiso).congrNear hev
    · push Not at hlt
      have hg_at : LocalDiffeoAt g.chart (z, 0) :=
        hg_ann_dif.localDiffeoAt (z, 0) ⟨⟨by dsimp only [r_cut] at hlt; linarith [min_le_left (ρ_base / 4) ((1 - r_col) / 4)],
          mem_closedUnitDisk_iff.mp hz⟩, rfl⟩
      by_cases hgt : r_cut < ‖z‖
      · have hev : D_parent =ᶠ[𝓝 (z, (0 : ℂ))] g.chart := by
          filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).mem_nhds hgt] with p hp
          exact ite_eq_right (not_lt.mpr hp.le)
        exact hg_at.congrNear hev
      · have heq_r : ‖z‖ = r_cut := le_antisymm (not_lt.mp hgt) hlt
        let W_ov : Set complexTwoSpace :=
          {p | 1 - ρ_base - 2 * δ_cut < ‖p.1‖ ∧ ‖p.1‖ < 1 - ρ_base - δ_cut / 2 ∧
               |p.2.re| < ε_w ∧ |p.2.im| < ε_w}
        have hWov_open : IsOpen W_ov :=
          (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).inter
            ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
              ((isOpen_lt (continuous_abs.comp (Complex.continuous_re.comp continuous_snd)) continuous_const).inter
                (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_snd)) continuous_const)))
        have hz_in_ov : (z, (0 : ℂ)) ∈ W_ov :=
          ⟨by dsimp only [r_cut] at heq_r; linarith, by dsimp only [r_cut] at heq_r; linarith,
            by simp [hεw_pos], by simp [hεw_pos]⟩
        have hev : D_parent =ᶠ[𝓝 (z, (0 : ℂ))] g.chart := by
          filter_upwards [hWov_open.mem_nhds hz_in_ov] with p hp
          dsimp only [D_parent]; split_ifs
          · exact hoverlap p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
          · rfl
        exact hg_at.congrNear hev
  -- Global injectivity of `D_parent` on `zeroSlice closedUnitDisk`:
  have hQ_inj0 : InjOn (fun z : ℂ => Q (z, 0)) (closedBall (0 : ℂ) (1 - ρ_base)) := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have huEq : u_Q (z₁, 0) = u_Q (z₂, 0) := by
      have := congrArg (fun x => (euc4ToEuc2Prod x).1) hEq
      simpa [Q] using this
    have hn1 := huQ_norm (z₁, 0) (by simp [hρ0.le])
    have hn2 := huQ_norm (z₂, 0) (by simp [hρ0.le])
    simp only [Complex.zero_im, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hρ0.le] at hn1 hn2
    have hnorm_eq : ‖z₁‖ = ‖z₂‖ := by
      rcases lt_trichotomy ‖z₁‖ ‖z₂‖ with hlt | heq | hgt
      · have hm : ψ_rad ‖z₁‖ ≤ ψ_rad ‖z₂‖ := hψ_mono hlt.le
        have : ‖u_Q (z₁, 0)‖ < ‖u_Q (z₂, 0)‖ := by nlinarith
        rw [huEq] at this; exact (lt_irrefl _ this).elim
      · exact heq
      · have hm : ψ_rad ‖z₂‖ ≤ ψ_rad ‖z₁‖ := hψ_mono hgt.le
        have : ‖u_Q (z₂, 0)‖ < ‖u_Q (z₁, 0)‖ := by nlinarith
        rw [huEq] at this; exact (lt_irrefl _ this).elim
    by_cases hz0 : ‖z₁‖ = 0
    · exact (norm_eq_zero.mp hz0).trans (norm_eq_zero.mp (hnorm_eq ▸ hz0)).symm
    · have hpos1 : 0 < ‖z₁‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz0)
      have hpos2 : 0 < ‖z₂‖ := hnorm_eq ▸ hpos1
      rw [huQ_eq_pos (z₁, 0) hpos1, huQ_eq_pos (z₂, 0) hpos2, hnorm_eq] at huEq
      have hfac_pos : 0 < 1 + ψ_rad ‖z₂‖ * Real.sqrt (ρ_base ^ 2 - (0 : ℂ).im ^ 2) / ‖z₂‖ :=
        add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg (hψ_nonneg _) (Real.sqrt_nonneg _)) hpos2.le)
      exact euc2ToComplex_A9.symm.injective (smul_right_injective Euc2 hfac_pos.ne' huEq)
  have hD_inj : InjOn D_parent (zeroSlice closedUnitDisk) := by
    rintro ⟨z₁, w₁⟩ ⟨hz₁, hw₁⟩ ⟨z₂, w₂⟩ ⟨hz₂, hw₂⟩ hEq
    have hw1 : w₁ = 0 := hw₁; subst hw1; have hw2 : w₂ = 0 := hw₂; subst hw2
    have hcross : ∀ (a b : ℂ), a ∈ closedUnitDisk → b ∈ closedUnitDisk →
        ‖a‖ < r_cut → r_cut ≤ ‖b‖ → ψ_emb (Q (a, 0)) = g.chart (b, 0) → False := by
      intro a b _ hb ha_lt hb_ge hE
      obtain ⟨ua, huaEq, _, huaN⟩ := hQ_inner_handle a (by dsimp only [r_cut] at ha_lt; linarith)
      have hua_open : (ua : Euc2) ∈ OpenD2 := by
        rw [mem_ball_zero_iff, huaN]
        dsimp only [r_cut] at ha_lt
        nlinarith [hψ_le_one ‖a‖]
      have hmemC : ψ_emb (Q (a, 0)) ∈ complexTwoToEuc4CLE_A8.symm ''
          (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := by
        refine ⟨C.disc.framing (ua, ⟨0, mem_closedBall_self zero_le_one⟩),
          ⟨(ua, ⟨0, mem_closedBall_self zero_le_one⟩), hua_open, rfl⟩, ?_⟩
        dsimp only [ψ_emb]; rw [huaEq, C.disc.extMap_eq]
      by_cases hb_gt : 1 - ρ_base < ‖b‖
      · exact Set.disjoint_left.mp hC_disj_outer hmemC
          (hE ▸ ⟨(b, 0), ⟨⟨hb_gt, mem_closedUnitDisk_iff.mp hb⟩, rfl⟩, rfl⟩)
      · push Not at hb_gt
        have hb_ge2 : 1 - 2 * ρ_base ≤ ‖b‖ := by
          dsimp only [r_cut] at hb_ge; linarith [min_le_left (ρ_base / 4) ((1 - r_col) / 4)]
        obtain ⟨ub, hubEq, _, hubN⟩ := hQ_inner_handle b hb_gt
        have hub_rc : r_col ≤ ‖(ub : Euc2)‖ := by
          rw [hubN, hψ_one _ hb_ge2, mul_one]
          dsimp only [r_cut] at hb_ge; linarith [min_le_right (ρ_base / 4) ((1 - r_col) / 4)]
        have hb_eq_C : g.chart (b, 0) = ψ_emb (Q (b, 0)) := by
          dsimp only [ψ_emb]
          rw [hubEq, C.disc.extMap_eq, hC_col (ub, ⟨0, mem_closedBall_self zero_le_one⟩) hub_rc,
            ← hubEq, hQ_rightInv (b, 0) hb_ge2 (by simp [hρ0]) (by simp [hρ0]),
            ContinuousLinearEquiv.symm_apply_apply]
        rw [hb_eq_C] at hE
        have hC_eq : C.disc.framing (ua, ⟨0, mem_closedBall_self zero_le_one⟩) =
            C.disc.framing (ub, ⟨0, mem_closedBall_self zero_le_one⟩) := by
          apply complexTwoToEuc4CLE_A8.symm.injective
          dsimp only [ψ_emb] at hE
          rwa [← C.disc.extMap_eq, ← C.disc.extMap_eq, ← huaEq, ← hubEq]
        have huab : ua = ub := congrArg Prod.fst (hC_inj hC_eq)
        have hna : ‖(ua : Euc2)‖ < 1 - δ_cut := by
          rw [huaN]; dsimp only [r_cut] at ha_lt; nlinarith [hψ_le_one ‖a‖]
        have hnb : 1 - δ_cut ≤ ‖(ub : Euc2)‖ := by
          rw [hubN, hψ_one _ hb_ge2, mul_one]; dsimp only [r_cut] at hb_ge; linarith
        rw [huab] at hna; linarith
    by_cases h1 : ‖z₁‖ < r_cut <;> by_cases h2 : ‖z₂‖ < r_cut
    · simp only [D_parent, ite_eq_left h1, ite_eq_left h2] at hEq
      obtain ⟨u₁, hu₁Eq, _, _⟩ := hQ_inner_handle z₁ (by dsimp only [r_cut] at h1; linarith)
      obtain ⟨u₂, hu₂Eq, _, _⟩ := hQ_inner_handle z₂ (by dsimp only [r_cut] at h2; linarith)
      have hC_eq : C.disc.framing (u₁, ⟨0, mem_closedBall_self zero_le_one⟩) =
          C.disc.framing (u₂, ⟨0, mem_closedBall_self zero_le_one⟩) := by
        apply complexTwoToEuc4CLE_A8.symm.injective
        dsimp only [ψ_emb] at hEq
        rwa [← C.disc.extMap_eq, ← C.disc.extMap_eq, ← hu₁Eq, ← hu₂Eq]
      have hu12 : u₁ = u₂ := congrArg Prod.fst (hC_inj hC_eq)
      have hQeq : Q (z₁, 0) = Q (z₂, 0) := by rw [hu₁Eq, hu₂Eq, hu12]
      exact Prod.ext (hQ_inj0 (mem_closedBall_zero_iff.mpr (by dsimp only [r_cut] at h1; linarith))
        (mem_closedBall_zero_iff.mpr (by dsimp only [r_cut] at h2; linarith)) hQeq) rfl
    · simp only [D_parent, ite_eq_left h1, ite_eq_right h2] at hEq
      exact (hcross z₁ z₂ hz₁ hz₂ h1 (not_lt.mp h2) hEq).elim
    · simp only [D_parent, ite_eq_right h1, ite_eq_left h2] at hEq
      exact (hcross z₂ z₁ hz₂ hz₁ h2 (not_lt.mp h1) hEq.symm).elim
    · simp only [D_parent, ite_eq_right h1, ite_eq_right h2] at hEq
      push Not at h1 h2
      exact hg_ann_dif.injOn
        ⟨⟨by dsimp only [r_cut] at h1; linarith [min_le_left (ρ_base / 4) ((1 - r_col) / 4)], mem_closedUnitDisk_iff.mp hz₁⟩, rfl⟩
        ⟨⟨by dsimp only [r_cut] at h2; linarith [min_le_left (ρ_base / 4) ((1 - r_col) / 4)], mem_closedUnitDisk_iff.mp hz₂⟩, rfl⟩ hEq
  refine ⟨D_parent, ⟨hD_loc, hD_inj⟩, ?_, ?_⟩
  · -- `SameBoundaryGerm D_parent g.chart` (identical on `{r_cut < ‖p.1‖}` ⊇ `attachingCircle`!)
    have hopen : IsOpen {p : complexTwoSpace | r_cut < ‖p.1‖} :=
      isOpen_lt continuous_const (continuous_norm.comp continuous_fst)
    refine Filter.eventually_of_mem (hopen.mem_nhdsSet.mpr ?_) ?_
    · rintro ⟨z, w⟩ hzw
      have hz1 : ‖z‖ = 1 := (attachingCircle_iff.mp hzw).1
      show r_cut < ‖z‖; rw [hz1]; dsimp [r_cut]; linarith
    · intro p hp; exact ite_eq_right (not_lt.mpr (le_of_lt hp))
  · -- `D_parent '' zeroSlice (ball 0 1) ⊆ U_priv`
    rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    dsimp only [D_parent]; split_ifs with hlt
    · obtain ⟨u, huEq, _, huN⟩ := hQ_inner_handle z (by dsimp only [r_cut] at hlt; linarith)
      have hu_open : (u : Euc2) ∈ OpenD2 := by
        rw [mem_ball_zero_iff, huN]; dsimp only [r_cut] at hlt; nlinarith [hψ_le_one ‖z‖]
      refine hC_in_U ⟨C.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩),
        ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu_open, rfl⟩, ?_⟩
      dsimp only [ψ_emb]; rw [huEq, C.disc.extMap_eq]
    · push Not at hlt
      exact hg_in_U ⟨(z, 0), ⟨⟨by dsimp only [r_cut] at hlt; linarith [min_le_left (ρ_base / 4) ((1 - r_col) / 4)], hz1⟩, rfl⟩, rfl⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_polarCollar_rightInv_glue
