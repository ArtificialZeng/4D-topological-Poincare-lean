-- AUTO-GENERATED W4 V5 PORT from `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusClose3_01_NeckGlue.lean`
-- by AGY #60 (`../tmp/port_torus_v5.py`). Targets `P1AStage4TorusAttachments_v5_canon`.

import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusNeckDisj4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusParallelLift4D_V5
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SeamCollarAndGlue4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Closer — Module 01: Reusable Neck-to-Parallel-Torus Gluing Engine
(`BKKPR15_16Stage4_SwarmTorusClose3_01_NeckGlue`)

Width-parameterized smooth 4D gluing engine connecting a transverse start sheet `F_start` along an
embedded 4D guide chart `E` (guide axis `{y = 0, s ∈ [0, L] × {0}}`) to a lifted shifted-Clifford
parallel torus `swarmLiftParTorus Qv hLift l sgn α ρ_par`.

Fixed `(sgn, r_punc, ρ_neck_max, y_min)` with `y_min > 0` are chosen **independent** of the final
normal thinning width `ρ' ∈ (0, ρ_neck_max]`, eliminating all cyclic dependencies across `k = l`
self-intersections and locally finite infinite families `κ`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Small Norm Helpers, Smooth Ramps & Openness of Bijective Differential -/

section SmoothRamps

private lemma euc2_abs_coord_le (v : Euc 2) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i

private lemma euc4_norm_sq_split (z : Euc4) :
    ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring

private lemma euc4_norm_le_sum (z : Euc4) :
    ‖z‖ ≤ ‖(euc4ToEuc2Prod z).1‖ + ‖(euc4ToEuc2Prod z).2‖ := by
  have h := euc4_norm_sq_split z
  nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2]

private lemma euc2ProdToEuc4_norm_le (u v : Euc 2) :
    ‖euc2ProdToEuc4 (u, v)‖ ≤ ‖u‖ + ‖v‖ := by
  simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using euc4_norm_le_sum (euc2ProdToEuc4 (u, v))

private lemma bijective_of_leftInv_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A B : E →L[ℝ] E}
    (h : B.comp A = ContinuousLinearMap.id ℝ E) : Function.Bijective A := by
  have hinj : Function.Injective A := fun u v huv => by
    have hu : B (A u) = u := by simpa using congrArg (fun L : E →L[ℝ] E => L u) h
    have hv : B (A v) = v := by simpa using congrArg (fun L : E →L[ℝ] E => L v) h
    rw [← hu, ← hv, huv]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Smooth bump transitioning from `0` on `(-∞, 3/8 + 1/512]` to `1` on `[7/16 - 1/512, ∞)`. -/
def close3RadBump (s : ℝ) : ℝ :=
  Real.smoothTransition ((s - (3 / 8 + 1 / 512 : ℝ)) / ((7 / 16 - 1 / 512 : ℝ) - (3 / 8 + 1 / 512 : ℝ)))

/-- Smooth strictly increasing radial ramp from `r * (4 * s - 1/2)` (for `s ≤ 3/8 + 1/512`)
to `s` (for `s ≥ 7/16 - 1/512`), valid for all `0 < r < 1/4`. -/
def close3RadRamp (r s : ℝ) : ℝ :=
  (1 - close3RadBump s) * (r * (4 * s - 1 / 2)) + close3RadBump s * s

lemma contDiff_close3RadBump : ContDiff ℝ ∞ close3RadBump :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

lemma close3RadBump_eq_zero {s : ℝ} (hs : s ≤ 3 / 8 + 1 / 512) : close3RadBump s = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

lemma close3RadBump_eq_one {s : ℝ} (hs : 7 / 16 - 1 / 512 ≤ s) : close3RadBump s = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [one_le_div (by norm_num)]; linarith)

lemma close3RadBump_mem_Icc (s : ℝ) : close3RadBump s ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma close3RadBump_mono : Monotone close3RadBump := fun _ _ hab =>
  Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by norm_num))

lemma deriv_close3RadBump_nonneg (s : ℝ) : 0 ≤ deriv close3RadBump s :=
  close3RadBump_mono.deriv_nonneg

lemma contDiff_close3RadRamp (r : ℝ) : ContDiff ℝ ∞ (close3RadRamp r) :=
  ((contDiff_const.sub contDiff_close3RadBump).mul
    (contDiff_const.mul ((contDiff_const.mul contDiff_id).sub contDiff_const))).add
    (contDiff_close3RadBump.mul contDiff_id)

lemma close3RadRamp_eq_lo {r s : ℝ} (hs : s ≤ 3 / 8 + 1 / 512) :
    close3RadRamp r s = r * (4 * s - 1 / 2) := by
  simp [close3RadRamp, close3RadBump_eq_zero hs]

lemma close3RadRamp_eq_hi {r s : ℝ} (hs : 7 / 16 - 1 / 512 ≤ s) :
    close3RadRamp r s = s := by
  simp [close3RadRamp, close3RadBump_eq_one hs]

lemma deriv_close3RadRamp_pos {r s : ℝ} (hr0 : 0 < r) (hr : r < 1 / 4) (hs : 0 ≤ s) :
    0 < deriv (close3RadRamp r) s := by
  have hb : HasDerivAt close3RadBump (deriv close3RadBump s) s :=
    (contDiff_close3RadBump.differentiable (by simp) s).hasDerivAt
  have hlin : HasDerivAt (fun t : ℝ => r * (4 * t - 1 / 2)) (4 * r) s := by
    simpa [mul_assoc, mul_comm] using (((hasDerivAt_id s).const_mul (4 : ℝ)).sub_const (1 / 2 : ℝ)).const_mul r
  have h1 : HasDerivAt (fun t : ℝ => 1 - close3RadBump t) (-(deriv close3RadBump s)) s := by
    simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub hb
  have hf : HasDerivAt (close3RadRamp r)
      ((-(deriv close3RadBump s)) * (r * (4 * s - 1 / 2)) + (1 - close3RadBump s) * (4 * r) +
        (deriv close3RadBump s * s + close3RadBump s * 1)) s :=
    (h1.fun_mul hlin).fun_add (hb.fun_mul (hasDerivAt_id s))
  rw [hf.deriv]
  obtain ⟨hb0, hb1⟩ := close3RadBump_mem_Icc s
  have hbd := deriv_close3RadBump_nonneg s
  have hgap : 0 < s - r * (4 * s - 1 / 2) := by nlinarith
  have hbase : 0 < (1 - close3RadBump s) * (4 * r) + close3RadBump s := by nlinarith
  have hterm : 0 ≤ deriv close3RadBump s * (s - r * (4 * s - 1 / 2)) := mul_nonneg hbd hgap.le
  linarith

lemma close3RadRamp_strictMonoOn {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 4) :
    StrictMonoOn (close3RadRamp r) (Set.Ici (0 : ℝ)) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) (contDiff_close3RadRamp r).continuous.continuousOn
    fun _ hx => deriv_close3RadRamp_pos hr0 hr (interior_subset hx)

lemma close3RadRamp_bounds {r s : ℝ} (hr0 : 0 < r) (hr : r < 1 / 4)
    (hs1 : 3 / 8 ≤ s) (hs2 : s ≤ 1 / 2) :
    r ≤ close3RadRamp r s ∧ close3RadRamp r s ≤ s := by
  have hm := close3RadRamp_strictMonoOn hr0 hr
  have hlo : close3RadRamp r (3 / 8) = r := by rw [close3RadRamp_eq_lo (by norm_num)]; ring
  have h1 : r ≤ close3RadRamp r s := by
    rcases eq_or_lt_of_le hs1 with rfl | hlt
    · exact hlo.ge
    · exact hlo.symm.le.trans (hm (by norm_num) (show (0 : ℝ) ≤ s by linarith) hlt).le
  obtain ⟨hb0, hb1⟩ := close3RadBump_mem_Icc s
  have hgap : r * (4 * s - 1 / 2) ≤ s := by nlinarith
  exact ⟨h1, by unfold close3RadRamp; nlinarith⟩

/-- Smooth normal-width ramp equal to `c` on `(-∞, 7/16]` and `1` on `[1/2 - 1/512, ∞)`. -/
def close3WidthRamp (c s : ℝ) : ℝ :=
  c + (1 - c) * Real.smoothTransition ((s - (7 / 16 : ℝ)) / ((1 / 2 - 1 / 512 : ℝ) - (7 / 16 : ℝ)))

lemma contDiff_close3WidthRamp (c : ℝ) : ContDiff ℝ ∞ (close3WidthRamp c) :=
  contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))

lemma close3WidthRamp_eq_lo {c s : ℝ} (hs : s ≤ 7 / 16) : close3WidthRamp c s = c := by
  unfold close3WidthRamp
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]; ring

lemma close3WidthRamp_eq_hi {c s : ℝ} (hs : 1 / 2 - 1 / 512 ≤ s) : close3WidthRamp c s = 1 := by
  unfold close3WidthRamp
  rw [Real.smoothTransition.one_of_one_le (by rw [one_le_div (by norm_num)]; linarith)]; ring

lemma close3WidthRamp_bounds {c s : ℝ} (hc1 : c ≤ 1) :
    c ≤ close3WidthRamp c s ∧ close3WidthRamp c s ≤ 1 := by
  unfold close3WidthRamp
  have h0 := Real.smoothTransition.nonneg ((s - (7 / 16 : ℝ)) / ((1 / 2 - 1 / 512 : ℝ) - (7 / 16 : ℝ)))
  have h1 := Real.smoothTransition.le_one ((s - (7 / 16 : ℝ)) / ((1 / 2 - 1 / 512 : ℝ) - (7 / 16 : ℝ)))
  exact ⟨by nlinarith, by nlinarith⟩

/-- Smooth radial + normal-width map `(q, v) ↦ ((f ‖q‖ / ‖q‖) • q, g ‖q‖ • v)` on `{q ≠ 0}`. -/
def close3RadScale4D (f g : ℝ → ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (((f ‖(euc4ToEuc2Prod z).1‖) * ‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod z).1,
    (g ‖(euc4ToEuc2Prod z).1‖) • (euc4ToEuc2Prod z).2)

lemma contDiffOn_close3RadScale4D {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiffOn ℝ ∞ (close3RadScale4D f g) {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} := by
  let U : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0}
  have hq : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) U := euc4FstCLM.contDiff.contDiffOn
  have hv : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2) U := euc4SndCLM.contDiff.contDiffOn
  have hn : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) U := hq.norm ℝ fun _ hz => hz
  have hni : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖⁻¹) U :=
    hn.inv fun _ hz => norm_ne_zero_iff.mpr hz
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
    ((((hf.comp_contDiffOn hn).mul hni).smul hq).prodMk ((hg.comp_contDiffOn hn).smul hv))

lemma close3RadScale4D_bijective_fderiv {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {z : Euc4} (hq : (euc4ToEuc2Prod z).1 ≠ 0)
    (hf_pos : 0 < f ‖(euc4ToEuc2Prod z).1‖)
    (hfd_ne : deriv f ‖(euc4ToEuc2Prod z).1‖ ≠ 0)
    (hg_ne : g ‖(euc4ToEuc2Prod z).1‖ ≠ 0) :
    Function.Bijective (fderiv ℝ (close3RadScale4D f g) z) := by
  let q := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  let s := ‖q‖
  have hs : 0 < s := norm_pos_iff.mpr hq
  have hn_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖(euc4ToEuc2Prod w).1‖) z :=
    euc4FstCLM.contDiff.contDiffAt.norm ℝ hq
  have hn_hd : HasFDerivAt (fun w : Euc4 => ‖(euc4ToEuc2Prod w).1‖)
      (fderiv ℝ (fun w : Euc4 => ‖(euc4ToEuc2Prod w).1‖) z) z :=
    (hn_cd.differentiableAt (by simp)).hasFDerivAt
  have hnorm_sq : HasFDerivAt (fun w : Euc4 => ‖(euc4ToEuc2Prod w).1‖ ^ 2)
      ((2 : ℝ) • (innerSL ℝ q).comp euc4FstCLM) z := by
    have hi := euc4FstCLM.hasFDerivAt.inner ℝ euc4FstCLM.hasFDerivAt (x := z)
    have hfun : (fun w : Euc4 => @inner ℝ (Euc 2) _ (euc4FstCLM w) (euc4FstCLM w)) =
        fun w : Euc4 => ‖(euc4ToEuc2Prod w).1‖ ^ 2 := by
      ext w; exact real_inner_self_eq_norm_sq _
    have hL : (innerSL ℝ (euc4FstCLM z)).comp euc4FstCLM + (innerSL ℝ (euc4FstCLM z)).comp euc4FstCLM =
        (2 : ℝ) • (innerSL ℝ q).comp euc4FstCLM := by
      ext w; simp [q, euc4FstCLM, two_mul]
    have hi' : HasFDerivAt (fun w : Euc4 => @inner ℝ (Euc 2) _ (euc4FstCLM w) (euc4FstCLM w))
        ((2 : ℝ) • (innerSL ℝ q).comp euc4FstCLM) z := by
      convert hi using 1; ext w
      simp [q, euc4FstCLM, two_mul, real_inner_comm]
    rwa [hfun] at hi'
  have hnorm_hd_val : ∀ h : Euc4,
      fderiv ℝ (fun w : Euc4 => ‖(euc4ToEuc2Prod w).1‖) z h =
        s⁻¹ * @inner ℝ (Euc 2) _ q (euc4ToEuc2Prod h).1 := by
    intro h
    have hpow := (hn_hd.pow 2).unique hnorm_sq
    have happ := congrArg (fun L : Euc4 →L[ℝ] ℝ => L h) hpow
    have h1 : 2 * s * fderiv ℝ (fun w : Euc4 => ‖(euc4ToEuc2Prod w).1‖) z h =
        2 * @inner ℝ (Euc 2) _ q (euc4ToEuc2Prod h).1 := by
      simpa [s, q, smul_eq_mul, euc4FstCLM, nsmul_eq_mul] using happ
    field_simp [hs.ne']; linarith
  have hα_deriv : HasDerivAt (fun t : ℝ => f t * t⁻¹)
      (deriv f s * s⁻¹ + f s * (-(s ^ 2)⁻¹)) s :=
    (hf.differentiable (by simp) s).hasDerivAt.fun_mul (hasDerivAt_inv hs.ne')
  have hα_hd : HasFDerivAt (fun w : Euc4 => f ‖(euc4ToEuc2Prod w).1‖ * ‖(euc4ToEuc2Prod w).1‖⁻¹)
      ((deriv f s * s⁻¹ + f s * (-(s ^ 2)⁻¹)) • fderiv ℝ (fun w : Euc4 => ‖(euc4ToEuc2Prod w).1‖) z) z :=
    show HasFDerivAt ((fun t : ℝ => f t * t⁻¹) ∘ fun w : Euc4 => ‖(euc4ToEuc2Prod w).1‖) _ z from
      hα_deriv.comp_hasFDerivAt z hn_hd
  have hβ_hd : HasFDerivAt (fun w : Euc4 => g ‖(euc4ToEuc2Prod w).1‖)
      ((deriv g s) • fderiv ℝ (fun w : Euc4 => ‖(euc4ToEuc2Prod w).1‖) z) z :=
    show HasFDerivAt (g ∘ fun w : Euc4 => ‖(euc4ToEuc2Prod w).1‖) _ z from
      (hg.differentiable (by simp) s).hasDerivAt.comp_hasFDerivAt z hn_hd
  have hfst_hd := hα_hd.fun_smul (euc4FstCLM.hasFDerivAt (x := z))
  have hsnd_hd := hβ_hd.fun_smul (euc4SndCLM.hasFDerivAt (x := z))
  have htot : HasFDerivAt (close3RadScale4D f g) _ z :=
    euc2ProdToEuc4CLM.hasFDerivAt.comp z (hfst_hd.prodMk hsnd_hd)
  have hinj : Function.Injective (fderiv ℝ (close3RadScale4D f g) z) := by
    rw [injective_iff_map_eq_zero]; intro h hh
    rw [htot.fderiv] at hh
    have hp0 := congrArg euc4ToEuc2Prod hh
    have hpe : euc4ToEuc2Prod (euc2ProdToEuc4CLM (
        ((f s * s⁻¹) • euc4FstCLM + ((deriv f s * s⁻¹ + f s * -(s ^ 2)⁻¹) •
            fderiv ℝ (fun w : Euc4 => ‖(euc4ToEuc2Prod w).1‖) z).smulRight q) h,
        (g s • euc4SndCLM + (deriv g s •
            fderiv ℝ (fun w : Euc4 => ‖(euc4ToEuc2Prod w).1‖) z).smulRight v) h)) = (0, 0) := by
      have hz0 : euc4ToEuc2Prod 0 = (0, 0) :=
        Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
      simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, s, q, v,
        euc4FstCLM, euc4SndCLM, hz0] using hp0
    change euc4ToEuc2Prod (euc2ProdToEuc4 _) = (0, 0) at hpe
    rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hpe
    have h1 : (f s * s⁻¹) • (euc4ToEuc2Prod h).1 +
        ((deriv f s * s⁻¹ + f s * -(s ^ 2)⁻¹) * (s⁻¹ * @inner ℝ (Euc 2) _ q (euc4ToEuc2Prod h).1)) • q = 0 := by
      have := congrArg Prod.fst hpe
      simpa [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
        hnorm_hd_val h, euc4FstCLM] using this
    have hdot := congrArg (fun u : Euc 2 => @inner ℝ (Euc 2) _ q u) h1
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_zero_right, real_inner_self_eq_norm_sq] at hdot
    have hsimp : deriv f s * @inner ℝ (Euc 2) _ q (euc4ToEuc2Prod h).1 = 0 := by
      have halg : f s * s⁻¹ * @inner ℝ (Euc 2) _ q (euc4ToEuc2Prod h).1 +
          (deriv f s * s⁻¹ + f s * -(s ^ 2)⁻¹) * (s⁻¹ * @inner ℝ (Euc 2) _ q (euc4ToEuc2Prod h).1) * s ^ 2 =
          deriv f s * @inner ℝ (Euc 2) _ q (euc4ToEuc2Prod h).1 := by
        field_simp [hs.ne']; ring
      change f s * s⁻¹ * @inner ℝ (Euc 2) _ q (euc4ToEuc2Prod h).1 +
          (deriv f s * s⁻¹ + f s * -(s ^ 2)⁻¹) * (s⁻¹ * @inner ℝ (Euc 2) _ q (euc4ToEuc2Prod h).1) * s ^ 2 = 0 at hdot
      linarith
    have hinner0 : @inner ℝ (Euc 2) _ q (euc4ToEuc2Prod h).1 = 0 :=
      (mul_eq_zero.mp hsimp).resolve_left hfd_ne
    have hh1 : (euc4ToEuc2Prod h).1 = 0 := by
      rw [hinner0, mul_zero, mul_zero, zero_smul, add_zero] at h1
      exact (smul_eq_zero.mp h1).resolve_left (mul_ne_zero hf_pos.ne' (inv_ne_zero hs.ne'))
    have hh2 : (euc4ToEuc2Prod h).2 = 0 := by
      have h2 : g s • (euc4ToEuc2Prod h).2 = 0 := by
        have := congrArg Prod.snd hpe
        simpa [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
          hnorm_hd_val h, euc4SndCLM, hinner0] using this
      exact (smul_eq_zero.mp h2).resolve_left hg_ne
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod h]
    have hpe : euc4ToEuc2Prod h = (0, 0) := Prod.ext hh1 hh2
    rw [hpe]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma close3RadScale4D_injOn {f g : ℝ → ℝ} {S : Set ℝ}
    (hf_inj : Set.InjOn f S) (hf_pos : ∀ s ∈ S, 0 < f s) (hg_ne : ∀ s ∈ S, g s ≠ 0)
    (hS_pos : ∀ s ∈ S, 0 < s) :
    Set.InjOn (close3RadScale4D f g) {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ∈ S} := by
  intro z₁ hz₁ z₂ hz₂ hEq
  have hp := congrArg euc4ToEuc2Prod hEq
  simp only [close3RadScale4D, euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at hp
  have hfp1 := hf_pos _ hz₁; have hfp2 := hf_pos _ hz₂
  have hs1 := hS_pos _ hz₁; have hs2 := hS_pos _ hz₂
  have hn1 : ‖(f ‖(euc4ToEuc2Prod z₁).1‖ * ‖(euc4ToEuc2Prod z₁).1‖⁻¹) • (euc4ToEuc2Prod z₁).1‖ =
      f ‖(euc4ToEuc2Prod z₁).1‖ := by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hfp1.le (inv_nonneg.mpr hs1.le)),
      mul_assoc, inv_mul_cancel₀ hs1.ne', mul_one]
  have hn2 : ‖(f ‖(euc4ToEuc2Prod z₂).1‖ * ‖(euc4ToEuc2Prod z₂).1‖⁻¹) • (euc4ToEuc2Prod z₂).1‖ =
      f ‖(euc4ToEuc2Prod z₂).1‖ := by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hfp2.le (inv_nonneg.mpr hs2.le)),
      mul_assoc, inv_mul_cancel₀ hs2.ne', mul_one]
  have hneq : ‖(euc4ToEuc2Prod z₁).1‖ = ‖(euc4ToEuc2Prod z₂).1‖ :=
    hf_inj hz₁ hz₂ (by rw [← hn1, ← hn2, hp.1])
  have hqeq : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 :=
    smul_right_injective (Euc 2) (mul_ne_zero hfp2.ne' (inv_ne_zero hs2.ne')) (by simpa [hneq] using hp.1)
  have hveq : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 :=
    smul_right_injective (Euc 2) (hg_ne _ hz₂) (by simpa [hneq] using hp.2)
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, Prod.ext hqeq hveq]

private lemma continuous_detCLM4D :
    Continuous (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) := by
  let b4 := EuclideanSpace.basisFun (Fin 4) ℝ
  have hEq : (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) =
      fun L => ∑ perm : Equiv.Perm (Fin 4), ((Equiv.Perm.sign perm : ℤ) : ℝ) *
        ∏ i : Fin 4, (L (b4.toBasis i)) (perm i) := by
    funext L; rw [← LinearMap.det_toMatrix b4.toBasis, Matrix.det_apply]
    refine Finset.sum_congr rfl fun perm _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]; congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [LinearMap.toMatrix_apply]; rfl
  rw [hEq]
  refine continuous_finsetSum _ fun perm _ => continuous_const.mul (continuous_finsetProd _ fun i _ => ?_)
  exact (EuclideanSpace.proj (𝕜 := ℝ) (perm i)).continuous.comp
    (ContinuousLinearMap.apply ℝ Euc4 (b4.toBasis i)).continuous

/-- In 4D, bijectivity of `fderiv ℝ (chartAt Euc4 (f z) ∘ f) z` is an open condition. -/
lemma isOpen_bij_fderiv_contMDiffOn
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {f : Euc4 → M} {U : Set Euc4} (hU : IsOpen U)
    (hf : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f U) :
    IsOpen {z ∈ U | Function.Bijective (fderiv ℝ (chartAt Euc4 (f z) ∘ f) z)} := by
  rw [isOpen_iff_mem_nhds]
  intro z₀ ⟨hz₀U, hbij₀⟩
  let e₀ := chartAt Euc4 (f z₀)
  let V : Set Euc4 := U ∩ f ⁻¹' e₀.source
  have hV_open : IsOpen V := hf.continuousOn.isOpen_inter_preimage hU e₀.open_source
  have hz₀V : z₀ ∈ V := ⟨hz₀U, mem_chart_source Euc4 (f z₀)⟩
  have hg_at : ∀ x ∈ V, ContDiffAt ℝ ∞ (e₀ ∘ f) x := fun x hx =>
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (f z₀))).contMDiffAt
        (e₀.open_source.mem_nhds hx.2)).comp x (hf.contMDiffAt (hU.mem_nhds hx.1)))
  let detFn : Euc4 → ℝ := fun x => LinearMap.det (fderiv ℝ (e₀ ∘ f) x).toLinearMap
  have hdet_cont : ContinuousOn detFn V := fun x hx =>
    (continuous_detCLM4D.continuousAt.comp
      (((hg_at x hx).fderiv_right (m := (0 : ℕ∞)) (by simp)).continuousAt)).continuousWithinAt
  have hdet₀ : detFn z₀ ≠ 0 := by
    dsimp only [detFn]
    let eLin : Euc4 ≃ₗ[ℝ] Euc4 := LinearEquiv.ofBijective (fderiv ℝ (e₀ ∘ f) z₀).toLinearMap hbij₀
    have hu : IsUnit ((fderiv ℝ (e₀ ∘ f) z₀).toLinearMap : Module.End ℝ Euc4) :=
      ⟨⟨eLin.toLinearMap, eLin.symm.toLinearMap, LinearMap.ext eLin.apply_symm_apply,
        LinearMap.ext eLin.symm_apply_apply⟩, rfl⟩
    exact ((LinearMap.isUnit_iff_isUnit_det _).mp hu).ne_zero
  let W : Set Euc4 := V ∩ detFn ⁻¹' {t : ℝ | t ≠ 0}
  have hW_open : IsOpen W := hdet_cont.isOpen_inter_preimage hV_open isOpen_ne
  refine Filter.mem_of_superset (hW_open.mem_nhds ⟨hz₀V, hdet₀⟩) fun x ⟨hxV, hdetx⟩ => ⟨hxV.1, ?_⟩
  have hbij_e0 : Function.Bijective (fderiv ℝ (e₀ ∘ f) x) := by
    have hu : IsUnit ((fderiv ℝ (e₀ ∘ f) x).toLinearMap : Module.End ℝ Euc4) :=
      (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdetx)
    have hinj : Function.Injective (fderiv ℝ (e₀ ∘ f) x) := fun a b hab => by
      have hmul := hu.unit.inv_mul
      have ha : (hu.unit⁻¹ : (Module.End ℝ Euc4)ˣ).val ((fderiv ℝ (e₀ ∘ f) x) a) = a :=
        LinearMap.congr_fun hmul a
      have hb : (hu.unit⁻¹ : (Module.End ℝ Euc4)ˣ).val ((fderiv ℝ (e₀ ∘ f) x) b) = b :=
        LinearMap.congr_fun hmul b
      rw [← ha, ← hb, hab]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let ex := chartAt Euc4 (f x)
  have hfx_ex : f x ∈ ex.source := mem_chart_source Euc4 (f x)
  have htr_fwd : ContDiffAt ℝ ∞ (ex ∘ e₀.symm) (e₀ (f x)) :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (f x))).contMDiffAt
        (ex.open_source.mem_nhds (by rw [e₀.left_inv hxV.2]; exact hfx_ex))).comp (e₀ (f x))
        ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (f z₀))).contMDiffAt
          (e₀.open_target.mem_nhds (e₀.map_source hxV.2))))
  have htr_bwd : ContDiffAt ℝ ∞ (e₀ ∘ ex.symm) (ex (f x)) :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (f z₀))).contMDiffAt
        (e₀.open_source.mem_nhds (by rw [ex.left_inv hfx_ex]; exact hxV.2))).comp (ex (f x))
        ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (f x))).contMDiffAt
          (ex.open_target.mem_nhds (ex.map_source hfx_ex))))
  have htr_bij : Function.Bijective (fderiv ℝ (ex ∘ e₀.symm) (e₀ (f x))) := by
    have hopen : IsOpen (e₀.target ∩ e₀.symm ⁻¹' ex.source) :=
      e₀.continuousOn_invFun.isOpen_inter_preimage e₀.open_target ex.open_source
    have hmem : e₀ (f x) ∈ e₀.target ∩ e₀.symm ⁻¹' ex.source :=
      ⟨e₀.map_source hxV.2, show e₀.symm (e₀ (f x)) ∈ ex.source by rwa [e₀.left_inv hxV.2]⟩
    have hev : (e₀ ∘ ex.symm) ∘ (ex ∘ e₀.symm) =ᶠ[𝓝 (e₀ (f x))] id :=
      Filter.Eventually.mono (hopen.mem_nhds hmem) fun y hy => by
        simp only [Function.comp_apply, id_eq]; rw [ex.left_inv hy.2, e₀.right_inv hy.1]
    have hcomp := fderiv_comp (e₀ (f x))
      (show DifferentiableAt ℝ (e₀ ∘ ex.symm) ((ex ∘ e₀.symm) (e₀ (f x))) by
        simpa [Function.comp_apply, e₀.left_inv hxV.2] using htr_bwd.differentiableAt (by simp))
      (htr_fwd.differentiableAt (by simp))
    rw [hev.fderiv_eq, fderiv_id] at hcomp
    exact bijective_of_leftInv_clm hcomp.symm
  have hev_fx : ex ∘ f =ᶠ[𝓝 x] (ex ∘ e₀.symm) ∘ (e₀ ∘ f) :=
    Filter.Eventually.mono (hV_open.mem_nhds hxV) fun y hy => by
      simp only [Function.comp_apply, e₀.left_inv hy.2]
  rw [hev_fx.fderiv_eq,
    fderiv_comp x (htr_fwd.differentiableAt (by simp)) ((hg_at x hxV).differentiableAt (by simp))]
  exact htr_bij.comp hbij_e0

end SmoothRamps

/-! ## Section 2: Chord-Coordinate Inverse & Sign-Flip Identities on `modelPuncturedTorus4D` -/

section ChordCoords

/-- Open chord domain inside `torusThickOpenDom` where `θ₀ > 0` and `φ₀ > 0`. -/
def close3ChordDom : Set Euc4 :=
  torusThickOpenDom ∩ {z : Euc4 | 0 < (torusThickInvTheta z) 0 ∧ 0 < (torusThickInvPhi z) 0}

lemma isOpen_close3ChordDom : IsOpen close3ChordDom := by
  have hθ : ContinuousOn torusThickInvTheta torusThickOpenDom :=
    (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn
  have hφ : ContinuousOn torusThickInvPhi torusThickOpenDom :=
    ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
  have hpos0 : IsOpen {b : Euc 2 | (0 : ℝ) < b 0} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 := hθ.isOpen_inter_preimage isOpen_torusThickOpenDom hpos0
  have h2 := hφ.isOpen_inter_preimage isOpen_torusThickOpenDom hpos0
  have heq : close3ChordDom =
      (torusThickOpenDom ∩ torusThickInvTheta ⁻¹' {b : Euc 2 | 0 < b 0}) ∩
      (torusThickOpenDom ∩ torusThickInvPhi ⁻¹' {b : Euc 2 | 0 < b 0}) := by
    ext z; simp only [close3ChordDom, mem_inter_iff, mem_ofPred_eq, mem_preimage]; tauto
  rw [heq]; exact h1.inter h2

/-- Smooth inverse `torusChordMap⁻¹` on `close3ChordDom`. -/
def close3ChordInv (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (WithLp.toLp 2 ![chordInv (torusThickInvTheta z), chordInv (torusThickInvPhi z)],
    torusThickInvV z)

/-- The `q ∈ Euc 2` chord coordinate on `close3ChordDom`. -/
def close3Q (z : Euc4) : Euc 2 :=
  WithLp.toLp 2 ![chordInv (torusThickInvTheta z), chordInv (torusThickInvPhi z)]

lemma close3ChordInv_fst (z : Euc4) : (euc4ToEuc2Prod (close3ChordInv z)).1 = close3Q z := by
  simp [close3ChordInv, close3Q]

lemma close3ChordInv_snd (z : Euc4) : (euc4ToEuc2Prod (close3ChordInv z)).2 = torusThickInvV z := by
  simp [close3ChordInv]

lemma contDiffOn_close3Q : ContDiffOn ℝ ∞ close3Q close3ChordDom := by
  have hθ : ContDiffOn ℝ ∞ torusThickInvTheta close3ChordDom :=
    (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).mono Set.inter_subset_left
  have hφ : ContDiffOn ℝ ∞ torusThickInvPhi close3ChordDom :=
    ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).mono Set.inter_subset_left
  have hq0 : ContDiffOn ℝ ∞ (fun z => chordInv (torusThickInvTheta z)) close3ChordDom :=
    contDiffOn_chordInv.comp hθ fun z hz => by change -1 < (torusThickInvTheta z) 0; linarith [hz.2.1]
  have hq1 : ContDiffOn ℝ ∞ (fun z => chordInv (torusThickInvPhi z)) close3ChordDom :=
    contDiffOn_chordInv.comp hφ fun z hz => by change -1 < (torusThickInvPhi z) 0; linarith [hz.2.2]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i => by fin_cases i; exact hq0; exact hq1)

lemma contDiffOn_close3V : ContDiffOn ℝ ∞ torusThickInvV close3ChordDom :=
  ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).mono Set.inter_subset_left

lemma contDiffOn_close3ChordInv : ContDiffOn ℝ ∞ close3ChordInv close3ChordDom :=
  euc2ProdToEuc4CLM.contDiff.comp_contDiffOn (contDiffOn_close3Q.prodMk contDiffOn_close3V)

lemma contDiffOn_torusChordMap_ball :
    ContDiffOn ℝ ∞ torusChordMap {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 2} := by
  unfold torusChordMap torusThickMap
  let U : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 2}
  have hq0 : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1 0) U :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4FstCLM.contDiff).contDiffOn
  have hq1 : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1 1) U :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4FstCLM.contDiff).contDiffOn
  have hv0 : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2 0) U :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffOn
  have hv1 : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2 1) U :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffOn
  have hc0 : ContDiffOn ℝ ∞ (fun z : Euc4 => chordS1 ((euc4ToEuc2Prod z).1 0)) U :=
    contDiffOn_chordS1.comp hq0 fun z hz => abs_lt.mp ((euc2_abs_coord_le _ 0).trans_lt hz)
  have hc1 : ContDiffOn ℝ ∞ (fun z : Euc4 => chordS1 ((euc4ToEuc2Prod z).1 1)) U :=
    contDiffOn_chordS1.comp hq1 fun z hz => abs_lt.mp ((euc2_abs_coord_le _ 1).trans_lt hz)
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
    (((contDiffOn_const.add (contDiffOn_const.mul hv0)).smul hc0).prodMk
     ((contDiffOn_const.add (contDiffOn_const.mul hv1)).smul hc1))

lemma close3_torusThickInv_unit {z : Euc4} (hz : z ∈ torusThickOpenDom) :
    ‖torusThickInvTheta z‖ = 1 ∧ ‖torusThickInvPhi z‖ = 1 ∧
    |(torusThickInvV z) 0| < 2 ∧ |(torusThickInvV z) 1| < 2 := by
  have h1 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
  have h2 : 0 < ‖(euc4ToEuc2Prod z).2‖ := by linarith [hz.2.2.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold torusThickInvTheta
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h1, inv_mul_cancel₀ h1.ne']
  · unfold torusThickInvPhi
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h2, inv_mul_cancel₀ h2.ne']
  · have : (torusThickInvV z) 0 = 4 * (‖(euc4ToEuc2Prod z).1‖ - 1) := by simp [torusThickInvV]
    rw [this, abs_lt]; constructor <;> linarith [hz.1, hz.2.1]
  · have : (torusThickInvV z) 1 = 4 * (‖(euc4ToEuc2Prod z).2‖ - 1) := by simp [torusThickInvV]
    rw [this, abs_lt]; constructor <;> linarith [hz.2.2.1, hz.2.2.2]

lemma torusChordMap_close3ChordInv {z : Euc4} (hz : z ∈ close3ChordDom) :
    torusChordMap (close3ChordInv z) = z := by
  obtain ⟨hθ, hφ, _, _⟩ := close3_torusThickInv_unit hz.1
  unfold torusChordMap close3ChordInv
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [chordS1_chordInv hθ (by linarith [hz.2.1]), chordS1_chordInv hφ (by linarith [hz.2.2])]
  exact torusThickMap_rightInverse hz.1

lemma close3ChordInv_torusChordMap {q v : Euc 2} (hq : ‖q‖ ≤ 1)
    (hv0 : |v 0| < 2) (hv1 : |v 1| < 2) :
    torusChordMap (euc2ProdToEuc4 (q, v)) ∈ close3ChordDom ∧
    close3ChordInv (torusChordMap (euc2ProdToEuc4 (q, v))) = euc2ProdToEuc4 (q, v) := by
  have hq0 : |q 0| ≤ 1 := (euc2_abs_coord_le q 0).trans hq
  have hq1 : |q 1| ≤ 1 := (euc2_abs_coord_le q 1).trans hq
  obtain ⟨k1, k2, k3, kdom⟩ := torusThickInv_leftInverse_open
    (norm_chordS1 (hq0.trans (by norm_num))) (norm_chordS1 (hq1.trans (by norm_num))) hv0 hv1
  have hmem : torusChordMap (euc2ProdToEuc4 (q, v)) ∈ close3ChordDom := by
    refine ⟨kdom, ?_, ?_⟩
    · change 0 < (torusThickInvTheta (torusThickMap (chordS1 (q 0)) (chordS1 (q 1)) v)) 0
      rw [k1]; simp only [chordS1, Matrix.cons_val_zero]
      have : q 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hq0, abs_nonneg (q 0)]
      linarith
    · change 0 < (torusThickInvPhi (torusThickMap (chordS1 (q 0)) (chordS1 (q 1)) v)) 0
      rw [k2]; simp only [chordS1, Matrix.cons_val_zero]
      have : q 1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hq1, abs_nonneg (q 1)]
      linarith
  refine ⟨hmem, ?_⟩
  unfold close3ChordInv torusChordMap
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [k1, k2, k3, chordInv_chordS1 (hq0.trans_lt (by norm_num)),
    chordInv_chordS1 (hq1.trans_lt (by norm_num))]
  congr 1; apply Prod.ext
  · ext i; fin_cases i <;> simp
  · rfl

lemma close3Q_norm_sq {z : Euc4} (hz : z ∈ close3ChordDom) :
    ‖close3Q z‖ ^ 2 = ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
      ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 := by
  obtain ⟨hθ, hφ, _, _⟩ := close3_torusThickInv_unit hz.1
  have hsq : ∀ θ : Euc 2, ‖θ‖ = 1 → 0 < θ 0 → chordInv θ ^ 2 = ‖θ - torusBaseE0‖ ^ 2 := fun θ hu h0 => by
    have hθsq : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by rw [← euc2_norm_sq_expand, hu]; norm_num
    have hd : ‖θ - torusBaseE0‖ ^ 2 = 2 * (1 - θ 0) := by
      rw [euc2_norm_sq_expand]; simp [torusBaseE0]; nlinarith
    rw [chordInv, div_pow, Real.sq_sqrt (by linarith : 0 ≤ (1 + θ 0) / 2), hd,
      div_eq_iff (by linarith : (1 + θ 0) / 2 ≠ 0)]
    nlinarith
  rw [euc2_norm_sq_expand]; simp only [close3Q, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hsq _ hθ hz.2.1, hsq _ hφ hz.2.2]

lemma close3_mem_close3ChordDom_of_dist_lt {z : Euc4} (hz : z ∈ torusThickOpenDom)
    (hd : ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 < 2) :
    z ∈ close3ChordDom := by
  obtain ⟨hθ, hφ, _, _⟩ := close3_torusThickInv_unit hz
  have hf : ∀ θ : Euc 2, ‖θ‖ = 1 → ‖θ - torusBaseE0‖ ^ 2 = 2 * (1 - θ 0) := fun θ hu => by
    have hθsq : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by rw [← euc2_norm_sq_expand, hu]; norm_num
    rw [euc2_norm_sq_expand]; simp [torusBaseE0]; nlinarith
  have h1 := hf _ hθ; have h2 := hf _ hφ
  refine ⟨hz, ?_, ?_⟩ <;> nlinarith [sq_nonneg ‖torusThickInvTheta z - torusBaseE0‖,
    sq_nonneg ‖torusThickInvPhi z - torusBaseE0‖]

lemma close3ChordInv_bijective_fderiv {z : Euc4} (hz : z ∈ close3ChordDom) (hq : ‖close3Q z‖ < 1) :
    Function.Bijective (fderiv ℝ close3ChordInv z) := by
  have hev : torusChordMap ∘ close3ChordInv =ᶠ[𝓝 z] id :=
    Filter.Eventually.mono (isOpen_close3ChordDom.mem_nhds hz) fun _ hw => torusChordMap_close3ChordInv hw
  have hf1 : DifferentiableAt ℝ close3ChordInv z :=
    (contDiffOn_close3ChordInv.contDiffAt (isOpen_close3ChordDom.mem_nhds hz)).differentiableAt (by simp)
  have hf2 : DifferentiableAt ℝ torusChordMap (close3ChordInv z) :=
    (contDiffOn_torusChordMap_ball.contDiffAt
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds
        (show ‖(euc4ToEuc2Prod (close3ChordInv z)).1‖ < 2 by rw [close3ChordInv_fst]; linarith))).differentiableAt (by simp)
  have hcomp := fderiv_comp z hf2 hf1
  rw [hev.fderiv_eq, fderiv_id] at hcomp
  exact bijective_of_leftInv_clm hcomp.symm

lemma torusChordMap_bijective_fderiv {q v : Euc 2} (hq : ‖q‖ < 1)
    (hv0 : |v 0| < 2) (hv1 : |v 1| < 2) :
    Function.Bijective (fderiv ℝ torusChordMap (euc2ProdToEuc4 (q, v))) := by
  let U : Set Euc4 := {w | ‖(euc4ToEuc2Prod w).1‖ < 1 ∧ |(euc4ToEuc2Prod w).2 0| < 2 ∧ |(euc4ToEuc2Prod w).2 1| < 2}
  have hU_open : IsOpen U :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4SndCLM.continuous).abs continuous_const).inter
       (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4SndCLM.continuous).abs continuous_const))
  have hzU : euc2ProdToEuc4 (q, v) ∈ U := ⟨by simpa using hq, by simpa using hv0, by simpa using hv1⟩
  have hev : close3ChordInv ∘ torusChordMap =ᶠ[𝓝 (euc2ProdToEuc4 (q, v))] id :=
    Filter.Eventually.mono (hU_open.mem_nhds hzU) fun w hw => by
      simpa [Function.comp_apply, euc2ProdToEuc4_euc4ToEuc2Prod] using
        (close3ChordInv_torusChordMap hw.1.le hw.2.1 hw.2.2).2
  have hmem := (close3ChordInv_torusChordMap hq.le hv0 hv1).1
  have hf1 : DifferentiableAt ℝ torusChordMap (euc2ProdToEuc4 (q, v)) :=
    (contDiffOn_torusChordMap_ball.contDiffAt
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds
        (show ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (q, v))).1‖ < 2 by
          rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith))).differentiableAt (by simp)
  have hf2 : DifferentiableAt ℝ close3ChordInv (torusChordMap (euc2ProdToEuc4 (q, v))) :=
    (contDiffOn_close3ChordInv.contDiffAt (isOpen_close3ChordDom.mem_nhds hmem)).differentiableAt (by simp)
  have hcomp := fderiv_comp (euc2ProdToEuc4 (q, v)) hf2 hf1
  rw [hev.fderiv_eq, fderiv_id] at hcomp
  exact bijective_of_leftInv_clm hcomp.symm

/-- Open chord ball `{z ∈ close3ChordDom | ‖close3Q z‖ < R}` around the torus puncture center. -/
def close3ChordBall (R : ℝ) : Set Euc4 :=
  {z ∈ close3ChordDom | ‖close3Q z‖ < R}

lemma isOpen_close3ChordBall (R : ℝ) : IsOpen (close3ChordBall R) :=
  contDiffOn_close3Q.continuousOn.norm.isOpen_inter_preimage isOpen_close3ChordDom
    (isOpen_lt continuous_id continuous_const)

lemma torusChordMap_mem_swarmFullThickTorus4D {q v : Euc 2} (hq : ‖q‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    torusChordMap (euc2ProdToEuc4 (q, v)) ∈ swarmFullThickTorus4D :=
  ⟨chordS1 (q 0), chordS1 (q 1), v,
    norm_chordS1 ((euc2_abs_coord_le q 0).trans (hq.trans (by norm_num))),
    norm_chordS1 ((euc2_abs_coord_le q 1).trans (hq.trans (by norm_num))), hv, rfl⟩

lemma torusBasisAMap_not_mem_close3ChordDom (p : attachingRegion) :
    torusBasisAMap p ∉ close3ChordDom := by
  intro h
  set v := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0
  have hθ : ‖p.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hφ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hv : ‖v‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  obtain ⟨_, k2, _, _⟩ := torusThickInv_leftInverse_open hθ hφ
    ((euc2_abs_coord_le v 0).trans_lt (by linarith))
    ((euc2_abs_coord_le v 1).trans_lt (by linarith))
  have hpos : 0 < (torusThickInvPhi (torusBasisAMap p)) 0 := h.2.2
  unfold torusBasisAMap at hpos; rw [k2] at hpos
  simp only [rotAngle2D, torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_neg, mul_one, mul_zero, sub_zero] at hpos
  have hw0 : |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 0| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    linarith [(euc2_abs_coord_le (p.1.2 : Euc 2) 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)]
  have hcos : 0 < Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hw0).1, Real.pi_gt_three],
      by linarith [(abs_le.mp hw0).2, Real.pi_gt_three]⟩
  linarith

lemma torusBasisBMap_not_mem_close3ChordDom (p : attachingRegion) :
    torusBasisBMap p ∉ close3ChordDom := by
  intro h
  set v := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0
  have hθ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hφ : ‖p.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hv : ‖v‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  obtain ⟨k1, _, _, _⟩ := torusThickInv_leftInverse_open hθ hφ
    ((euc2_abs_coord_le v 0).trans_lt (by linarith))
    ((euc2_abs_coord_le v 1).trans_lt (by linarith))
  have hpos : 0 < (torusThickInvTheta (torusBasisBMap p)) 0 := h.2.1
  unfold torusBasisBMap at hpos; rw [k1] at hpos
  simp only [rotAngle2D, torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_neg, mul_one, mul_zero, sub_zero] at hpos
  have hw0 : |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 0| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    linarith [(euc2_abs_coord_le (p.1.2 : Euc 2) 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)]
  have hcos : 0 < Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hw0).1, Real.pi_gt_three],
      by linarith [(abs_le.mp hw0).2, Real.pi_gt_three]⟩
  linarith

/-- Reflected round chord parametrization `BoundaryS1 ≃ₜ torusPuncturedBdry` matching `tgReflX2D b_q`. -/
def close3SeamHomeo (b_q : Bool) : BoundaryS1 ≃ₜ torusPuncturedBdry :=
  let reflS1 : BoundaryS1 ≃ₜ BoundaryS1 :=
    { toFun := fun s => ⟨tgReflX2D b_q s.1, by
        rw [mem_sphere_zero_iff_norm, tgReflX2D_norm, mem_sphere_zero_iff_norm.mp s.2]⟩
      invFun := fun s => ⟨tgReflX2D b_q s.1, by
        rw [mem_sphere_zero_iff_norm, tgReflX2D_norm, mem_sphere_zero_iff_norm.mp s.2]⟩
      left_inv := fun s => Subtype.ext (tgReflX2D_invol b_q s.1)
      right_inv := fun s => Subtype.ext (tgReflX2D_invol b_q s.1)
      continuous_toFun := ((tgReflX2D b_q).continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((tgReflX2D b_q).continuous.comp continuous_subtype_val).subtype_mk _ }
  let hs_le (s : BoundaryS1) (i : Fin 2) : |(4 : ℝ)⁻¹ * s.1 i| < 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4⁻¹)]
    linarith [(euc2_abs_coord_le s.1 i).trans_eq (mem_sphere_zero_iff_norm.mp s.2)]
  let toBdry : BoundaryS1 → torusPuncturedBdry := fun s =>
    ⟨(⟨chordS1 ((4 : ℝ)⁻¹ * s.1 0), mem_sphere_zero_iff_norm.mpr (norm_chordS1 (hs_le s 0).le)⟩,
      ⟨chordS1 ((4 : ℝ)⁻¹ * s.1 1), mem_sphere_zero_iff_norm.mpr (norm_chordS1 (hs_le s 1).le)⟩), by
      change ‖chordS1 ((4 : ℝ)⁻¹ * s.1 0) - torusBaseE0‖ ^ 2 +
        ‖chordS1 ((4 : ℝ)⁻¹ * s.1 1) - torusBaseE0‖ ^ 2 = 1 / 16
      rw [norm_sq_chordS1_sub_e0 (hs_le s 0).le, norm_sq_chordS1_sub_e0 (hs_le s 1).le]
      have hs : s.1 0 ^ 2 + s.1 1 ^ 2 = 1 := by
        rw [← euc2_norm_sq_expand, mem_sphere_zero_iff_norm.mp s.2]; norm_num
      nlinarith⟩
  let fromBdry : torusPuncturedBdry → BoundaryS1 := fun q =>
    ⟨WithLp.toLp 2 ![4 * chordInv q.1.1.1, 4 * chordInv q.1.2.1], by
      have hsq : ∀ θ : BoundaryS1, ‖θ.1 - torusBaseE0‖ ^ 2 ≤ 1 / 16 →
          chordInv θ.1 ^ 2 = ‖θ.1 - torusBaseE0‖ ^ 2 := fun θ hle => by
        have hu : θ.1 0 ^ 2 + θ.1 1 ^ 2 = 1 := by
          rw [← euc2_norm_sq_expand, mem_sphere_zero_iff_norm.mp θ.2]; norm_num
        have hd : ‖θ.1 - torusBaseE0‖ ^ 2 = 2 * (1 - θ.1 0) := by
          rw [euc2_norm_sq_expand]; simp [torusBaseE0]; nlinarith
        have hpos : 0 < (1 + θ.1 0) / 2 := by linarith
        rw [chordInv, div_pow, Real.sq_sqrt hpos.le, hd, div_eq_iff hpos.ne']; nlinarith
      have hqeq : ‖q.1.1.1 - torusBaseE0‖ ^ 2 + ‖q.1.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := q.2
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, euc2_norm_sq_expand]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
      rw [hsq q.1.1 (by nlinarith [sq_nonneg ‖q.1.2.1 - torusBaseE0‖]),
          hsq q.1.2 (by nlinarith [sq_nonneg ‖q.1.1.1 - torusBaseE0‖])]
      linarith⟩
  let hθ_gt (q : torusPuncturedBdry) : -1 < q.1.1.1 0 ∧ -1 < q.1.2.1 0 := by
    have hqeq : ‖q.1.1.1 - torusBaseE0‖ ^ 2 + ‖q.1.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := q.2
    have hf : ∀ θ : BoundaryS1, ‖θ.1 - torusBaseE0‖ ^ 2 = 2 * (1 - θ.1 0) := fun θ => by
      have hu : θ.1 0 ^ 2 + θ.1 1 ^ 2 = 1 := by
        rw [← euc2_norm_sq_expand, mem_sphere_zero_iff_norm.mp θ.2]; norm_num
      rw [euc2_norm_sq_expand]; simp [torusBaseE0]; nlinarith
    have h1 := hf q.1.1; have h2 := hf q.1.2
    exact ⟨by nlinarith [sq_nonneg ‖q.1.2.1 - torusBaseE0‖],
           by nlinarith [sq_nonneg ‖q.1.1.1 - torusBaseE0‖]⟩
  let chordHomeo : BoundaryS1 ≃ₜ torusPuncturedBdry :=
    { toFun := toBdry
      invFun := fromBdry
      left_inv := fun s => Subtype.ext (by
        ext i; fin_cases i
        · change 4 * chordInv (chordS1 ((4 : ℝ)⁻¹ * s.1 0)) = s.1 0
          rw [chordInv_chordS1 (hs_le s 0)]; ring
        · change 4 * chordInv (chordS1 ((4 : ℝ)⁻¹ * s.1 1)) = s.1 1
          rw [chordInv_chordS1 (hs_le s 1)]; ring)
      right_inv := fun q => Subtype.ext (Prod.ext
        (Subtype.ext (by
          change chordS1 ((4 : ℝ)⁻¹ * (4 * chordInv q.1.1.1)) = q.1.1.1
          rw [show (4 : ℝ)⁻¹ * (4 * chordInv q.1.1.1) = chordInv q.1.1.1 by ring]
          exact chordS1_chordInv (mem_sphere_zero_iff_norm.mp q.1.1.2) (hθ_gt q).1))
        (Subtype.ext (by
          change chordS1 ((4 : ℝ)⁻¹ * (4 * chordInv q.1.2.1)) = q.1.2.1
          rw [show (4 : ℝ)⁻¹ * (4 * chordInv q.1.2.1) = chordInv q.1.2.1 by ring]
          exact chordS1_chordInv (mem_sphere_zero_iff_norm.mp q.1.2.2) (hθ_gt q).2)))
      continuous_toFun := by
        have hc : Continuous chordS1 := by
          unfold chordS1
          exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
            (continuous_pi fun i => by fin_cases i <;> fun_prop)
        refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
        · exact (hc.comp (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
            continuous_subtype_val))).subtype_mk _
        · exact (hc.comp (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
            continuous_subtype_val))).subtype_mk _
      continuous_invFun := by
        refine Continuous.subtype_mk ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
          (continuous_pi fun i => ?_)) _
        fin_cases i
        · exact continuous_const.mul (contDiffOn_chordInv.continuousOn.comp_continuous
            (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
            fun q => (hθ_gt q).1)
        · exact continuous_const.mul (contDiffOn_chordInv.continuousOn.comp_continuous
            (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
            fun q => (hθ_gt q).2) }
  reflS1.trans chordHomeo

lemma close3SeamHomeo_torusThickMap (b_q : Bool) (s : BoundaryS1) (v : Euc 2) :
    torusThickMap (close3SeamHomeo b_q s).1.1.1 (close3SeamHomeo b_q s).1.2.1 v =
      torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D b_q s.1, v)) := by
  dsimp only [close3SeamHomeo, torusChordMap]
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  simp only [PiLp.smul_apply, smul_eq_mul, one_div]
  rfl

lemma tgReflY2D_eq_swarmParFlipV1 (sgnV1 : Bool) (v : Euc 2) :
    tgReflY2D sgnV1 v = swarmParFlipV1 (!sgnV1) v := by
  cases sgnV1 <;> ext i <;> fin_cases i <;> simp [tgReflY2D, swarmParFlipV1]

lemma tgReflX2D_tgReflY2D_comm (bx by_ : Bool) (v : Euc 2) :
    tgReflX2D bx (tgReflY2D by_ v) = tgReflY2D by_ (tgReflX2D bx v) := by
  ext i; fin_cases i <;> cases bx <;> cases by_ <;> simp [tgReflX2D, tgReflY2D]

lemma swarmParTorusMap_flip_v (sgnV1 : Bool) (α ρ : ℝ) {θ φ v : Euc 2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv0 : |v 0| < 2) (hv1 : |v 1| < 2) :
    swarmParTorusMap false α ρ (torusThickMap θ φ (tgReflY2D sgnV1 v)) =
      swarmParTorusMap (!sgnV1) α ρ (torusThickMap θ φ v) := by
  have hvy0 : |(tgReflY2D sgnV1 v) 0| < 2 := by simpa [tgReflY2D] using hv0
  have hvy1 : |(tgReflY2D sgnV1 v) 1| < 2 := by cases sgnV1 <;> simpa [tgReflY2D] using hv1
  obtain ⟨k1, k2, k3, _⟩ := torusThickInv_leftInverse_open hθ hφ hvy0 hvy1
  obtain ⟨m1, m2, m3, _⟩ := torusThickInv_leftInverse_open hθ hφ hv0 hv1
  unfold swarmParTorusMap swarmParStrip4D swarmParPreMap
  rw [k1, k2, k3, m1, m2, m3]
  simp only [swarmParFlipV1, Bool.false_eq_true, ↓reduceIte]
  rw [tgReflY2D_eq_swarmParFlipV1]
  cases sgnV1 <;> simp [swarmParFlipV1]

private lemma not_mem_close3ChordBall_flipV {θ φ v : Euc 2} {R : ℝ}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv0 : |v 0| < 2) (hv1 : |v 1| < 2)
    (hnot : torusThickMap θ φ v ∉ close3ChordBall R) :
    torusThickMap θ φ (tgReflY2D false v) ∉ close3ChordBall R := by
  intro hmem; apply hnot
  have hvy0 : |(tgReflY2D false v) 0| < 2 := by simpa [tgReflY2D] using hv0
  have hvy1 : |(tgReflY2D false v) 1| < 2 := by simpa [tgReflY2D] using hv1
  obtain ⟨k1, k2, _, _⟩ := torusThickInv_leftInverse_open hθ hφ hvy0 hvy1
  obtain ⟨m1, m2, _, mdom⟩ := torusThickInv_leftInverse_open hθ hφ hv0 hv1
  have hqeq : close3Q (torusThickMap θ φ v) = close3Q (torusThickMap θ φ (tgReflY2D false v)) := by
    simp [close3Q, k1, k2, m1, m2]
  exact ⟨⟨mdom, by rw [m1]; simpa [k1] using hmem.1.2.1,
    by rw [m2]; simpa [k2] using hmem.1.2.2⟩, hqeq ▸ hmem.2⟩

lemma swarmParTorusMap_far_image_eq (sgn : Bool) (α ρ R : ℝ) :
    swarmParTorusMap sgn α ρ '' (swarmFullThickTorus4D \ close3ChordBall R) =
      swarmParTorusMap false α ρ '' (swarmFullThickTorus4D \ close3ChordBall R) := by
  cases sgn
  · rfl
  · ext y; constructor <;> rintro ⟨_, ⟨⟨θ, φ, v, hθ, hφ, hv, rfl⟩, hnot⟩, rfl⟩
    · have hv0 : |v 0| < 2 := ((euc2_abs_coord_le v 0).trans hv).trans_lt (by norm_num)
      have hv1 : |v 1| < 2 := ((euc2_abs_coord_le v 1).trans hv).trans_lt (by norm_num)
      exact ⟨torusThickMap θ φ (tgReflY2D false v),
        ⟨⟨θ, φ, tgReflY2D false v, hθ, hφ, by rwa [tgReflY2D_norm], rfl⟩,
          not_mem_close3ChordBall_flipV hθ hφ hv0 hv1 hnot⟩,
        swarmParTorusMap_flip_v false α ρ hθ hφ hv0 hv1⟩
    · have hv0 : |v 0| < 2 := ((euc2_abs_coord_le v 0).trans hv).trans_lt (by norm_num)
      have hv1 : |v 1| < 2 := ((euc2_abs_coord_le v 1).trans hv).trans_lt (by norm_num)
      have hvy0 : |(tgReflY2D false v) 0| < 2 := by simpa [tgReflY2D] using hv0
      have hvy1 : |(tgReflY2D false v) 1| < 2 := by simpa [tgReflY2D] using hv1
      refine ⟨torusThickMap θ φ (tgReflY2D false v),
        ⟨⟨θ, φ, tgReflY2D false v, hθ, hφ, by rwa [tgReflY2D_norm], rfl⟩,
          not_mem_close3ChordBall_flipV hθ hφ hv0 hv1 hnot⟩, ?_⟩
      have h := swarmParTorusMap_flip_v false α ρ hθ hφ hvy0 hvy1
      rw [tgReflY2D_invol] at h; exact h.symm

end ChordCoords

/-! ## Section 3: Modular Region Helpers & Master Glued Neck-Torus Theorem -/

section GluedParTorus

/-- Closed thin guide box around `{0} × ([0, L] × {0})` in `Euc4 = Euc 2 × Euc 2`. -/
def close3GuideBox (L R_cap ε_cap : ℝ) : Set Euc4 :=
  {p : Euc4 | ‖(euc4ToEuc2Prod p).1‖ ≤ R_cap ∧
    (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-ε_cap) (L + ε_cap) ∧
    |(euc4ToEuc2Prod p).2 1| ≤ ε_cap}

lemma isCompact_close3GuideBox (L R_cap ε_cap : ℝ) : IsCompact (close3GuideBox L R_cap ε_cap) := by
  have hcl : IsClosed (close3GuideBox L R_cap ε_cap) :=
    (isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
      ((isClosed_Icc.preimage ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4SndCLM.continuous)).inter
       (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4SndCLM.continuous).abs continuous_const))
  have hbd : Bornology.IsBounded (close3GuideBox L R_cap ε_cap) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Euc4)]
    refine ⟨max R_cap 0 + (|L| + max ε_cap 0 + max ε_cap 0), fun p hp => ?_⟩
    rw [mem_closedBall_zero_iff]
    have h1 : ‖(euc4ToEuc2Prod p).1‖ ≤ max R_cap 0 := hp.1.trans (le_max_left _ _)
    have h20 : |(euc4ToEuc2Prod p).2 0| ≤ |L| + max ε_cap 0 :=
      abs_le.mpr ⟨by linarith [hp.2.1.1, abs_nonneg L, le_max_left ε_cap 0],
                  by linarith [hp.2.1.2, le_abs_self L, le_max_left ε_cap 0]⟩
    have h21 : |(euc4ToEuc2Prod p).2 1| ≤ max ε_cap 0 := hp.2.2.trans (le_max_left _ _)
    have h2 : ‖(euc4ToEuc2Prod p).2‖ ≤ |(euc4ToEuc2Prod p).2 0| + |(euc4ToEuc2Prod p).2 1| := by
      have hsq := euc2_norm_sq_expand (euc4ToEuc2Prod p).2
      nlinarith [norm_nonneg (euc4ToEuc2Prod p).2, abs_nonneg ((euc4ToEuc2Prod p).2 0),
        abs_nonneg ((euc4ToEuc2Prod p).2 1), sq_abs ((euc4ToEuc2Prod p).2 0), sq_abs ((euc4ToEuc2Prod p).2 1)]
    linarith [euc4_norm_le_sum p]
  exact isCompact_iff_isClosed_bounded.mpr ⟨hcl, hbd⟩

private def close3AnnBand (a b : ℝ) : Set Euc4 :=
  {z ∈ close3ChordDom | a < ‖close3Q z‖ ∧ ‖close3Q z‖ < b ∧ ‖torusThickInvV z‖ < 9 / 8}

private lemma isOpen_close3AnnBand (a b : ℝ) : IsOpen (close3AnnBand a b) := by
  have ha := contDiffOn_close3Q.continuousOn.norm.isOpen_inter_preimage
    isOpen_close3ChordDom (isOpen_lt (continuous_const (y := a)) continuous_id)
  have hb := contDiffOn_close3Q.continuousOn.norm.isOpen_inter_preimage
    isOpen_close3ChordDom (isOpen_lt continuous_id (continuous_const (y := b)))
  have hc := contDiffOn_close3V.continuousOn.norm.isOpen_inter_preimage
    isOpen_close3ChordDom (isOpen_lt continuous_id (continuous_const (y := (9 / 8 : ℝ))))
  have heq : close3AnnBand a b =
      ((close3ChordDom ∩ (fun z => ‖close3Q z‖) ⁻¹' {t | a < t}) ∩
       (close3ChordDom ∩ (fun z => ‖close3Q z‖) ⁻¹' {t | t < b})) ∩
      (close3ChordDom ∩ (fun z => ‖torusThickInvV z‖) ⁻¹' {t | t < 9 / 8}) := by
    ext z; simp only [close3AnnBand, mem_inter_iff, mem_ofPred_eq, mem_preimage]; tauto
  rw [heq]; exact (ha.inter hb).inter hc

private def close3UOfQ (b_q : Bool) (q : Euc 2) : Euc 2 :=
  tgReflX2D b_q (((2 - 4 * ‖q‖) * ‖q‖⁻¹) • q)

private lemma close3UOfQ_norm (b_q : Bool) (q : Euc 2) (hq0 : 0 < ‖q‖) (hq2 : ‖q‖ < 1 / 2) :
    ‖close3UOfQ b_q q‖ = 2 - 4 * ‖q‖ := by
  unfold close3UOfQ
  have h24 : 0 ≤ (2 - 4 * ‖q‖) * ‖q‖⁻¹ := mul_nonneg (by linarith) (inv_nonneg.mpr hq0.le)
  rw [tgReflX2D_norm, norm_smul, Real.norm_of_nonneg h24, mul_assoc, inv_mul_cancel₀ hq0.ne', mul_one]

private def close3NeckPre (b_q : Bool) (lam : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (close3UOfQ b_q (close3Q z), lam • torusThickInvV z)

private lemma close3NeckPre_eq_comp (b_q : Bool) (lam : ℝ) :
    close3NeckPre b_q lam =
      (tgRefl4D b_q true) ∘ close3RadScale4D (fun s => 2 - 4 * s) (fun _ => lam) ∘ close3ChordInv := by
  ext z i
  simp only [close3NeckPre, close3UOfQ, Function.comp_apply, close3RadScale4D,
    close3ChordInv_fst, close3ChordInv_snd, tgRefl4D_apply]
  have hy : tgReflY2D true (lam • torusThickInvV z) = lam • torusThickInvV z := by
    ext j; fin_cases j <;> simp [tgReflY2D]
  rw [hy]

private lemma contDiffOn_close3NeckPre (b_q : Bool) (lam : ℝ) :
    ContDiffOn ℝ ∞ (close3NeckPre b_q lam) (close3AnnBand (1 / 4 - 1 / 512) (3 / 8 + 1 / 512)) := by
  rw [close3NeckPre_eq_comp]
  exact (tgRefl4D b_q true).contDiff.comp_contDiffOn
    ((contDiffOn_close3RadScale4D (contDiff_const.sub (contDiff_const.mul contDiff_id)) contDiff_const).comp
      (contDiffOn_close3ChordInv.mono fun _ hz => hz.1)
      fun z hz => show (euc4ToEuc2Prod (close3ChordInv z)).1 ≠ 0 by
        rw [close3ChordInv_fst]; exact norm_ne_zero_iff.mp (by linarith [hz.2.1]))

private lemma close3NeckPre_bij (b_q : Bool) {lam : ℝ} (hlam0 : 0 < lam)
    {z : Euc4} (hz : z ∈ close3ChordDom) (hq1 : 1 / 4 ≤ ‖close3Q z‖) (hq2 : ‖close3Q z‖ ≤ 3 / 8) :
    Function.Bijective (fderiv ℝ (close3NeckPre b_q lam) z) := by
  rw [close3NeckPre_eq_comp]
  have hb1 := close3ChordInv_bijective_fderiv hz (by linarith)
  have hb2 : Function.Bijective
      (fderiv ℝ (close3RadScale4D (fun s => 2 - 4 * s) (fun _ => lam)) (close3ChordInv z)) := by
    refine close3RadScale4D_bijective_fderiv (f := fun s : ℝ => 2 - 4 * s) (g := fun _ : ℝ => lam)
      (contDiff_const.sub (contDiff_const.mul contDiff_id)) contDiff_const
      (by rw [close3ChordInv_fst]; exact norm_ne_zero_iff.mp (by linarith))
      (by rw [close3ChordInv_fst]; linarith) ?_ hlam0.ne'
    have hd : HasDerivAt (fun s : ℝ => 2 - 4 * s) (-4) ‖(euc4ToEuc2Prod (close3ChordInv z)).1‖ := by
      simpa using (hasDerivAt_const _ (2 : ℝ)).fun_sub ((hasDerivAt_id _).const_mul (4 : ℝ))
    rw [hd.deriv]; norm_num
  have hb3 : Function.Bijective (fderiv ℝ (tgRefl4D b_q true)
      (close3RadScale4D (fun s => 2 - 4 * s) (fun _ => lam) (close3ChordInv z))) := by
    rw [(tgRefl4D b_q true).fderiv]
    exact ⟨Function.LeftInverse.injective (tgRefl4D_invol b_q true),
           Function.RightInverse.surjective (tgRefl4D_invol b_q true)⟩
  have hd1 : DifferentiableAt ℝ close3ChordInv z :=
    (contDiffOn_close3ChordInv.contDiffAt (isOpen_close3ChordDom.mem_nhds hz)).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (close3RadScale4D (fun s => 2 - 4 * s) (fun _ => lam)) (close3ChordInv z) :=
    ((contDiffOn_close3RadScale4D (contDiff_const.sub (contDiff_const.mul contDiff_id)) contDiff_const).contDiffAt
      ((isOpen_ne.preimage euc4FstCLM.continuous).mem_nhds
        (show (euc4ToEuc2Prod (close3ChordInv z)).1 ≠ 0 by
          rw [close3ChordInv_fst]; exact norm_ne_zero_iff.mp (by linarith)))).differentiableAt (by simp)
  rw [fderiv_comp z (tgRefl4D b_q true).differentiableAt (hd2.comp z hd1), fderiv_comp z hd2 hd1]
  exact hb3.comp (hb2.comp hb1)

private lemma close3RampChord_props {r_p ρ' : ℝ} (hrp0 : 0 < r_p) (hrp : r_p < 1 / 4)
    (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1)
    {z : Euc4} (_hz : z ∈ close3ChordDom) (hq1 : 3 / 8 ≤ ‖close3Q z‖) (hq2 : ‖close3Q z‖ ≤ 1 / 2)
    (hv : ‖torusThickInvV z‖ ≤ 1) :
    let w := close3RadScale4D (close3RadRamp r_p) (close3WidthRamp ρ') (close3ChordInv z)
    ‖(euc4ToEuc2Prod w).1‖ = close3RadRamp r_p ‖close3Q z‖ ∧
    ‖(euc4ToEuc2Prod w).1‖ ≤ ‖close3Q z‖ ∧
    ‖(euc4ToEuc2Prod w).2‖ ≤ 1 ∧
    torusChordMap w ∈ swarmFullThickTorus4D ∧
    torusChordMap w ∈ close3ChordDom ∧
    close3ChordInv (torusChordMap w) = w := by
  have hrb := close3RadRamp_bounds hrp0 hrp hq1 hq2
  have hwb := close3WidthRamp_bounds (s := ‖close3Q z‖) hρ'1
  have hq0 : 0 < ‖close3Q z‖ := by linarith
  have hwn : ‖(euc4ToEuc2Prod (close3RadScale4D (close3RadRamp r_p) (close3WidthRamp ρ')
      (close3ChordInv z))).1‖ = close3RadRamp r_p ‖close3Q z‖ := by
    have hnn : 0 ≤ close3RadRamp r_p ‖close3Q z‖ * ‖close3Q z‖⁻¹ :=
      mul_nonneg (by linarith [hrb.1]) (inv_nonneg.mpr hq0.le)
    simp only [close3RadScale4D, euc4ToEuc2Prod_euc2ProdToEuc4, close3ChordInv_fst]
    rw [norm_smul, Real.norm_of_nonneg hnn, mul_assoc, inv_mul_cancel₀ hq0.ne', mul_one]
  have hvn : ‖(euc4ToEuc2Prod (close3RadScale4D (close3RadRamp r_p) (close3WidthRamp ρ')
      (close3ChordInv z))).2‖ ≤ 1 := by
    simp only [close3RadScale4D, euc4ToEuc2Prod_euc2ProdToEuc4, close3ChordInv_fst, close3ChordInv_snd]
    rw [norm_smul, Real.norm_of_nonneg (by linarith [hwb.1] : 0 ≤ close3WidthRamp ρ' ‖close3Q z‖)]
    nlinarith [hwb.2]
  have hw_le1 : ‖(euc4ToEuc2Prod (close3RadScale4D (close3RadRamp r_p) (close3WidthRamp ρ')
      (close3ChordInv z))).1‖ ≤ 1 := by linarith [hrb.2]
  have hv0 := ((euc2_abs_coord_le _ 0).trans hvn).trans_lt (by norm_num : (1 : ℝ) < 2)
  have hv1 := ((euc2_abs_coord_le _ 1).trans hvn).trans_lt (by norm_num : (1 : ℝ) < 2)
  have hinv := close3ChordInv_torusChordMap hw_le1 hv0 hv1
  refine ⟨hwn, hwn ▸ hrb.2, hvn, ?_, ?_, ?_⟩
  · simpa [euc2ProdToEuc4_euc4ToEuc2Prod] using torusChordMap_mem_swarmFullThickTorus4D hw_le1 hvn
  · simpa [euc2ProdToEuc4_euc4ToEuc2Prod] using hinv.1
  · simpa [euc2ProdToEuc4_euc4ToEuc2Prod] using hinv.2

private lemma close3RampChord_inj {r_p ρ' : ℝ} (hrp0 : 0 < r_p) (hrp : r_p < 1 / 4)
    (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1)
    {z₁ z₂ : Euc4} (hz₁ : z₁ ∈ close3ChordDom) (hz₂ : z₂ ∈ close3ChordDom)
    (h1l : 3 / 8 ≤ ‖close3Q z₁‖) (h1u : ‖close3Q z₁‖ ≤ 1 / 2) (hv1 : ‖torusThickInvV z₁‖ ≤ 1)
    (h2l : 3 / 8 ≤ ‖close3Q z₂‖) (h2u : ‖close3Q z₂‖ ≤ 1 / 2) (hv2 : ‖torusThickInvV z₂‖ ≤ 1)
    (heq : torusChordMap (close3RadScale4D (close3RadRamp r_p) (close3WidthRamp ρ') (close3ChordInv z₁)) =
           torusChordMap (close3RadScale4D (close3RadRamp r_p) (close3WidthRamp ρ') (close3ChordInv z₂))) :
    z₁ = z₂ := by
  have p1 := close3RampChord_props hrp0 hrp hρ'0 hρ'1 hz₁ h1l h1u hv1
  have p2 := close3RampChord_props hrp0 hrp hρ'0 hρ'1 hz₂ h2l h2u hv2
  have hreq : close3RadScale4D (close3RadRamp r_p) (close3WidthRamp ρ') (close3ChordInv z₁) =
      close3RadScale4D (close3RadRamp r_p) (close3WidthRamp ρ') (close3ChordInv z₂) := by
    rw [← p1.2.2.2.2.2, ← p2.2.2.2.2.2, heq]
  have hci := close3RadScale4D_injOn (S := Set.Ici (3 / 8 : ℝ))
    ((close3RadRamp_strictMonoOn hrp0 hrp).mono fun s hs => show (0 : ℝ) ≤ s by linarith [mem_Ici.mp hs]).injOn
    (fun s hs => by
      have h0 : close3RadRamp r_p (3 / 8) = r_p := by rw [close3RadRamp_eq_lo (by norm_num)]; ring
      rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hlt
      · linarith
      · linarith [close3RadRamp_strictMonoOn hrp0 hrp (by norm_num)
          (show (0 : ℝ) ≤ s by linarith [mem_Ici.mp hs]) hlt])
    (fun _ _ => (lt_of_lt_of_le hρ'0 (close3WidthRamp_bounds hρ'1).1).ne')
    (fun _ hs => by linarith [mem_Ici.mp hs])
    (show (3 / 8 : ℝ) ≤ ‖(euc4ToEuc2Prod (close3ChordInv z₁)).1‖ by rw [close3ChordInv_fst]; exact h1l)
    (show (3 / 8 : ℝ) ≤ ‖(euc4ToEuc2Prod (close3ChordInv z₂)).1‖ by rw [close3ChordInv_fst]; exact h2l) hreq
  rw [← torusChordMap_close3ChordInv hz₁, ← torusChordMap_close3ChordInv hz₂, hci]

private lemma close3_model_v_norm {z : Euc4} (hz : z ∈ modelPuncturedTorus4D) :
    ‖torusThickInvV z‖ ≤ 1 := by
  rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, _, rfl⟩
  have hvn := mem_closedBall_zero_iff.mp v.2
  obtain ⟨_, _, k3, _⟩ := torusThickInv_leftInverse_open
    (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
    ((euc2_abs_coord_le v.1 0).trans_lt (by linarith))
    ((euc2_abs_coord_le v.1 1).trans_lt (by linarith))
  rwa [k3]

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

private lemma close3_chart_comp_diffAt
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {F : Euc4 → M} {U : Set Euc4} (hU : IsOpen U)
    (hF : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U) {p : Euc4} (hp : p ∈ U) :
    DifferentiableAt ℝ (chartAt Euc4 (F p) ∘ F) p := by
  have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F p)) (F p) :=
    (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (F p))).contMDiffAt
      ((chartAt Euc4 (F p)).open_source.mem_nhds (mem_chart_source Euc4 (F p)))
  have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F p := hF.contMDiffAt (hU.mem_nhds hp)
  exact (contMDiffAt_iff_contDiffAt.mp (h1.comp p h2)).differentiableAt (by simp)

/-- Output of a single glued neck + parallel lifted Clifford torus at chosen normal width `ρ'`. -/
structure Close3GluedNeckTorus
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ) (sgn : Bool) (α ρ_par : ℝ)
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ_par) (hρ : ρ_par ≤ 1 / 32)
    (E : Euc4 → M) (L R_cap ε_cap y_min : ℝ)
    (F_start : Euc4 → M) (u_s : Euc 2) (r_punc r_H ρ' : ℝ) where
  torusMap : Euc4 → M
  torusOpenDom : Set Euc4
  seamParam : BoundaryS1 ≃ₜ torusPuncturedBdry
  htor_open : IsOpen torusOpenDom
  htor_dom : modelPuncturedTorus4D ⊆ torusOpenDom
  htor_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ torusMap torusOpenDom
  htor_bij : ∀ z ∈ torusOpenDom,
    Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap z) ∘ torusMap) z)
  htor_inj : Set.InjOn torusMap modelPuncturedTorus4D
  hseam_glue : ∀ p : attachingRegion,
    F_start (euc2ProdToEuc4 (u_s + r_punc • p.1.1.1, ρ' • p.1.2.1)) =
      torusMap (torusThickMap (seamParam ⟨p.1.1.1, p.2⟩).1.1.1
        (seamParam ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1)
  hseam_collar_eq : ∀ u v : Euc 2, 63 / 64 ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
    ∃ z ∈ modelPuncturedTorus4D,
      (‖u‖ < 1 → ‖v‖ < 1 → z ∈ modelPuncturedTorus4DInt) ∧
      torusMap z = F_start (euc2ProdToEuc4 (u_s + r_punc • u, ρ' • v))
  hbasisA : ∀ p : attachingRegion,
    torusMap (torusBasisAMap p) =
      ((Qv.capSmooth l (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
        sgn (show |8 * α| ≤ 1 / 2 by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith)
        hρ0 hρ).disc.framing p.1
  hbasisB : ∀ p : attachingRegion,
    torusMap (torusBasisBMap p) =
      ((Qv.capSmooth l (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
        sgn (show |-(8 * α)| ≤ 1 / 2 by
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith)
        hρ0 hρ).disc.framing p.1
  himage_cases : ∀ z ∈ modelPuncturedTorus4D,
    (z ∈ close3ChordDom ∧ 1 / 4 ≤ ‖close3Q z‖ ∧ ‖close3Q z‖ ≤ 3 / 8 ∧
      ∃ p ∈ close3GuideBox L R_cap ε_cap, y_min ≤ ‖(euc4ToEuc2Prod p).1‖ ∧ torusMap z = E p) ∨
    (∃ w ∈ swarmFullThickTorus4D \ close3ChordBall r_punc,
      (w ∈ close3ChordBall (7 / 16 - 1 / 512) → ‖torusThickInvV w‖ ≤ ρ') ∧
      torusMap z = (swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap w)
  himage_subset : torusMap '' modelPuncturedTorus4D ⊆
    E '' {p ∈ close3GuideBox L R_cap ε_cap | y_min ≤ ‖(euc4ToEuc2Prod p).1‖} ∪
    (swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap '' (swarmFullThickTorus4D \ close3ChordBall r_punc)
  hneck_disj_start_near : ∀ z ∈ modelPuncturedTorus4D,
    z ∈ close3ChordDom → 1 / 4 < ‖close3Q z‖ → ‖close3Q z‖ ≤ 3 / 8 →
    ∀ u_s' w_s : Euc 2, r_punc ≤ ‖u_s'‖ → ‖u_s'‖ ≤ r_H / 2 → ‖w_s‖ ≤ ρ' →
      torusMap z ≠ F_start (euc2ProdToEuc4 (u_s + u_s', w_s))
  hbdry_eq_start : ∀ z ∈ modelPuncturedTorus4D,
    z ∈ close3ChordDom → ‖close3Q z‖ = 1 / 4 →
    ∃ (u v : Euc 2), ‖u‖ = 1 ∧ ‖v‖ ≤ 1 ∧
      torusMap z = F_start (euc2ProdToEuc4 (u_s + r_punc • u, ρ' • v))

set_option maxHeartbeats 8000000 in
set_option cleanup.letToHave false in
/-- **Master Width-Parameterized Neck-to-Parallel-Torus Gluing Theorem (`exists_close3_glued_parTorus_family`)**. -/
theorem exists_close3_glued_parTorus_family
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ) {α ρ_par : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ_par) (hρ : ρ_par ≤ α / 8)
    {E : Euc4 → M} {U_E : Set Euc4}
    (hUE_open : IsOpen U_E)
    (hE_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E U_E)
    (hE_bij : ∀ p ∈ U_E, Function.Bijective (fderiv ℝ (chartAt Euc4 (E p) ∘ E) p))
    (hE_inj : Set.InjOn E U_E)
    {L R_cap ε_cap r_H r_start_max ρ_max_in : ℝ}
    (hL : 0 < L) (hRcap : 0 < R_cap) (hεcap : 0 < ε_cap)
    (hrH0 : 0 < r_H) (hrH_lt : r_H < 1 / 4)
    (hrs_max : 0 < r_start_max) (hρ_max_in : 0 < ρ_max_in)
    (hBox_sub : close3GuideBox L R_cap ε_cap ⊆ U_E)
    {F_start : Euc4 → M} {u_s : Euc 2}
    {H_start H_end : Euc4 → Euc4}
    (hHs_cd : ContDiffOn ℝ ∞ H_start (Metric.ball (0 : Euc4) r_H)) (hHs0 : H_start 0 = 0)
    (hHs_bij : Function.Bijective (fderiv ℝ H_start 0))
    (hAs_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H_start 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))))
    (hHs_axis : ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H →
      (euc4ToEuc2Prod (H_start (euc2ProdToEuc4 (u, 0)))).1 ≠ 0)
    (hHs_sub : ∀ z ∈ Metric.ball (0 : Euc4) r_H, H_start z ∈ U_E)
    (hHs_eq : ∀ u v : Euc 2, euc2ProdToEuc4 (u, v) ∈ Metric.ball (0 : Euc4) r_H →
      E (H_start (euc2ProdToEuc4 (u, v))) = F_start (euc2ProdToEuc4 (u_s + u, v)))
    (hHe_cd : ContDiffOn ℝ ∞ H_end (Metric.ball (0 : Euc4) r_H)) (hHe0 : H_end 0 = 0)
    (hHe_bij : Function.Bijective (fderiv ℝ H_end 0))
    (hAe_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H_end 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))))
    (hHe_axis : ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H →
      (euc4ToEuc2Prod (H_end (euc2ProdToEuc4 (u, 0)))).1 ≠ 0)
    (hHe_sub : ∀ z ∈ Metric.ball (0 : Euc4) r_H,
      euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0]) + H_end z ∈ U_E)
    (hHe_eq : ∀ u v : Euc 2, euc2ProdToEuc4 (u, v) ∈ Metric.ball (0 : Euc4) r_H →
      E (euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0]) + H_end (euc2ProdToEuc4 (u, v))) =
        (swarmLiftParTorus Qv hLift l false
          (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap
          (torusChordMap (euc2ProdToEuc4 (u, tgReflX2D false v))))
    (hBox_disj_far : Disjoint (E '' close3GuideBox L R_cap ε_cap)
      ((swarmLiftParTorus Qv hLift l false
        (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap ''
          (swarmFullThickTorus4D \ close3ChordBall (r_H / 2)))) :
    let hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
    let hρ32 : ρ_par ≤ 1 / 32 := by linarith
    ∃ (sgn : Bool) (r_punc ρ_neck_max y_min : ℝ),
      0 < r_punc ∧ r_punc ≤ r_start_max ∧ r_punc < r_H / 4 ∧
      0 < ρ_neck_max ∧ ρ_neck_max ≤ ρ_max_in ∧ ρ_neck_max ≤ 1 ∧ ρ_neck_max < r_H / 4 ∧
      0 < y_min ∧
      (∀ (ρ' : ℝ), 0 < ρ' → ρ' ≤ ρ_neck_max →
        Nonempty (Close3GluedNeckTorus Qv hLift l sgn α ρ_par hα16 hρ0 hρ32
          E L R_cap ε_cap y_min F_start u_s r_punc r_H ρ')) := by
  classical
  have hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
  have hρ32 : ρ_par ≤ 1 / 32 := by linarith
  obtain ⟨b_q, sgnV1, r_p, ρ_n, wScale, U_tube, φ_euc,
      hrp0, hrp_smax, _, hrp_rH, hρn0, hρn_in, hρn_rH,
      hw0, hw_max, _, hUtube_open, hφ_cd, hφ_bij, hφ_inj,
      hTube_in, hOuter, hInner, hBox, hStart_disj, hEnd_disj⟩ :=
    exists_matched_tubeNeck4D_disj hL hRcap hεcap hrH0 hrs_max (by norm_num : (0 : ℝ) < 1 / 8)
      (lt_min hρ_max_in (by norm_num : (0 : ℝ) < 1 / 2))
      hHs_cd hHs0 hHs_bij hAs_bij hHs_axis hHe_cd hHe0 hHe_bij hAe_bij hHe_axis
  have hrp_q : r_p < 1 / 4 := by linarith
  have hρn_max : ρ_n ≤ ρ_max_in := hρn_in.trans (min_le_left _ _)
  have hρn_half : ρ_n ≤ 1 / 2 := hρn_in.trans (min_le_right _ _)
  -- Compact minimum `y_min > 0` of radial distance from the guide axis:
  let K_ann : Set Euc4 :=
    {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hKann_cpt : IsCompact K_ann := isCompact_iff_isClosed_bounded.mpr
    ⟨(isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
      ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
       (isClosed_le euc4SndCLM.continuous.norm continuous_const)),
     Metric.isBounded_iff_subset_closedBall (0 : Euc4) |>.mpr
      ⟨2, fun z hz => mem_closedBall_zero_iff.mpr (by linarith [euc4_norm_le_sum z, hz.2.1, hz.2.2])⟩⟩
  have hRad_cont : ContinuousOn (fun z => ‖(euc4ToEuc2Prod (φ_euc (tubeNeck4D 1 L wScale z))).1‖) K_ann :=
    euc4FstCLM.continuous.norm.comp_continuousOn
      (hφ_cd.continuousOn.comp ((tubeNeck4D_contDiffOn 1 L wScale).continuousOn.mono
        fun _ hz => norm_ne_zero_iff.mp (by linarith [hz.1]))
        fun z hz => hTube_in z (by linarith [hz.1]) (by linarith [hz.2.1]) (by linarith [hz.2.2]))
  obtain ⟨z_min, hzmin_mem, hzmin_le⟩ := hKann_cpt.exists_isMinOn
    ⟨euc2ProdToEuc4 (torusBaseE0, 0), by simp [K_ann, norm_torusBaseE0]; norm_num⟩ hRad_cont
  let y_min : ℝ := ‖(euc4ToEuc2Prod (φ_euc (tubeNeck4D 1 L wScale z_min))).1‖
  have hymin_pos : 0 < y_min :=
    (hBox z_min (by linarith [hzmin_mem.1]) (by linarith [hzmin_mem.2.1]) (by linarith [hzmin_mem.2.2])).1
  let sgn : Bool := !sgnV1
  let T_sgn := swarmLiftParTorus Qv hLift l sgn hα16 hρ0 hρ32
  have hBox_disj_far_sgn : Disjoint (E '' close3GuideBox L R_cap ε_cap)
      (T_sgn.torusMap '' (swarmFullThickTorus4D \ close3ChordBall (r_H / 2))) := by
    have h1 : T_sgn.torusMap = (Qv.Q.cornerChart l).chart.scaledEmbed ∘ swarmParTorusMap sgn α ρ_par :=
      funext T_sgn.torusMap_eq
    have h2 : (swarmLiftParTorus Qv hLift l false hα16 hρ0 hρ32).torusMap =
        (Qv.Q.cornerChart l).chart.scaledEmbed ∘ swarmParTorusMap false α ρ_par :=
      funext (swarmLiftParTorus Qv hLift l false hα16 hρ0 hρ32).torusMap_eq
    rw [h1, Set.image_comp, swarmParTorusMap_far_image_eq, ← Set.image_comp, ← h2]
    exact hBox_disj_far
  refine ⟨sgn, r_p, ρ_n, y_min, hrp0, hrp_smax, hrp_rH,
    hρn0, hρn_max, by linarith, hρn_rH, hymin_pos, ?_⟩
  intro ρ' hρ'0 hρ'le
  have hρ'1 : ρ' ≤ 1 := by linarith
  have hρ'rH : ρ' < r_H / 4 := hρ'le.trans_lt hρn_rH
  let lam : ℝ := ρ' / ρ_n
  have hlam0 : 0 < lam := div_pos hρ'0 hρn0
  have hlam1 : lam ≤ 1 := (div_le_one hρn0).mpr hρ'le
  have hlam_mul : ρ_n * lam = ρ' := mul_div_cancel₀ ρ' hρn0.ne'
  let axisL : Euc4 := euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0])
  have hTsgn_eq_He : ∀ w v : Euc 2, ‖w‖ ≤ 1 → |v 0| < 2 → |v 1| < 2 →
      euc2ProdToEuc4 (w, tgReflX2D false (tgReflY2D sgnV1 v)) ∈ Metric.ball (0 : Euc4) r_H →
      E (axisL + H_end (euc2ProdToEuc4 (w, tgReflX2D false (tgReflY2D sgnV1 v)))) =
        T_sgn.torusMap (torusChordMap (euc2ProdToEuc4 (w, v))) := by
    intro w v hw hv0 hv1 hball
    rw [hHe_eq w _ hball, tgReflX2D_invol, (swarmLiftParTorus Qv hLift l false hα16 hρ0 hρ32).torusMap_eq,
      T_sgn.torusMap_eq]
    exact congrArg (Qv.Q.cornerChart l).chart.scaledEmbed
      (swarmParTorusMap_flip_v sgnV1 α ρ_par
        (norm_chordS1 ((euc2_abs_coord_le w 0).trans (hw.trans (by norm_num))))
        (norm_chordS1 ((euc2_abs_coord_le w 1).trans (hw.trans (by norm_num)))) hv0 hv1)
  let ramp4D : Euc4 → Euc4 := close3RadScale4D (close3RadRamp r_p) (close3WidthRamp ρ')
  let pre2 : Euc4 → Euc4 := fun z => torusChordMap (ramp4D (close3ChordInv z))
  let map1 : Euc4 → M := fun z => E (φ_euc (tubeNeck4D 1 L wScale (close3NeckPre b_q lam z)))
  let map2 : Euc4 → M := fun z => T_sgn.torusMap (pre2 z)
  let U1 : Set Euc4 := close3AnnBand (1 / 4 - 1 / 512) (3 / 8 + 1 / 512)
  let U2raw : Set Euc4 := close3AnnBand (3 / 8 - 1 / 512) (1 / 2 + 1 / 512)
  have hpre2_rad_lt : ∀ z ∈ U2raw, ‖(euc4ToEuc2Prod (ramp4D (close3ChordInv z))).1‖ < 1 := by
    intro z hz
    have hq0 : 0 < ‖close3Q z‖ := by linarith [hz.2.1]
    have hfr_pos : 0 < close3RadRamp r_p ‖close3Q z‖ := by
      have h0 : close3RadRamp r_p (3 / 8 - 1 / 512) = r_p * (4 * (3 / 8 - 1 / 512) - 1 / 2) :=
        close3RadRamp_eq_lo (by norm_num)
      linarith [close3RadRamp_strictMonoOn hrp0 hrp_q (by norm_num) hq0.le hz.2.1,
        show 0 < r_p * (4 * (3 / 8 - 1 / 512) - 1 / 2) by nlinarith]
    obtain ⟨hb0, hb1⟩ := close3RadBump_mem_Icc ‖close3Q z‖
    have hfr_lt : close3RadRamp r_p ‖close3Q z‖ < 1 := by
      have hq_hi : ‖close3Q z‖ < 1 / 2 + 1 / 512 := hz.2.2.1
      have hlin_lt : r_p * (4 * ‖close3Q z‖ - 1 / 2) < 1 := by nlinarith
      unfold close3RadRamp
      set b := close3RadBump ‖close3Q z‖
      have hsub : 1 - ((1 - b) * (r_p * (4 * ‖close3Q z‖ - 1 / 2)) + b * ‖close3Q z‖) =
          (1 - b) * (1 - r_p * (4 * ‖close3Q z‖ - 1 / 2)) + b * (1 - ‖close3Q z‖) := by ring
      rcases eq_or_lt_of_le hb0 with hb_eq | hb_pos
      · rw [← hb_eq]; linarith only [hlin_lt]
      · have hp1 : 0 ≤ (1 - b) * (1 - r_p * (4 * ‖close3Q z‖ - 1 / 2)) :=
          mul_nonneg (by linarith only [hb1]) (by linarith only [hlin_lt])
        have hp2 : 0 < b * (1 - ‖close3Q z‖) := mul_pos hb_pos (by linarith only [hq_hi])
        linarith only [hsub, hp1, hp2]
    simp only [ramp4D, close3RadScale4D, euc4ToEuc2Prod_euc2ProdToEuc4, close3ChordInv_fst]
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hfr_pos.le (inv_nonneg.mpr hq0.le)),
      mul_assoc, inv_mul_cancel₀ hq0.ne', mul_one]
    exact hfr_lt
  have hpre2_cd : ContDiffOn ℝ ∞ pre2 U2raw :=
    contDiffOn_torusChordMap_ball.comp
      ((contDiffOn_close3RadScale4D (contDiff_close3RadRamp r_p) (contDiff_close3WidthRamp ρ')).comp
        (contDiffOn_close3ChordInv.mono fun _ hz => hz.1)
        fun z hz => show (euc4ToEuc2Prod (close3ChordInv z)).1 ≠ 0 by
          rw [close3ChordInv_fst]; exact norm_ne_zero_iff.mp (by linarith [hz.2.1]))
      fun z hz => (hpre2_rad_lt z hz).trans (by norm_num)
  let U2 : Set Euc4 := U2raw ∩ pre2 ⁻¹' T_sgn.torusOpenDom
  let U3 : Set Euc4 := T_sgn.torusOpenDom \
    {z ∈ torusThickOpenDom | ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
      ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 ≤ (1 / 2 - 1 / 512 : ℝ) ^ 2}
  have hU1_open : IsOpen U1 := isOpen_close3AnnBand _ _
  have hU2_open : IsOpen U2 := hpre2_cd.continuousOn.isOpen_inter_preimage (isOpen_close3AnnBand _ _) T_sgn.htor_open
  have hU3_open : IsOpen U3 := by
    have hsum : ContinuousOn (fun z => ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z - torusBaseE0‖ ^ 2) torusThickOpenDom :=
      (((contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn.sub continuousOn_const).norm.pow 2).add
      ((((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn.sub continuousOn_const).norm.pow 2)
    have hgt := hsum.isOpen_inter_preimage isOpen_torusThickOpenDom
      (isOpen_lt (continuous_const (y := ((1 / 2 - 1 / 512 : ℝ) ^ 2))) continuous_id)
    have heq : U3 = T_sgn.torusOpenDom ∩ (torusThickOpenDom ∩
        (fun z => ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2) ⁻¹'
          {t | (1 / 2 - 1 / 512 : ℝ) ^ 2 < t}) := by
      ext z; simp only [U3, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
      constructor
      · rintro ⟨hT, hnot⟩; exact ⟨hT, hT.1.1, lt_of_not_ge fun hle => hnot ⟨hT.1.1, hle⟩⟩
      · rintro ⟨hT, _, hlt⟩; exact ⟨hT, fun ⟨_, hle⟩ => not_lt.mpr hle hlt⟩
    rw [heq]; exact T_sgn.htor_open.inter hgt
  -- Overlap agreements:
  have h12 : ∀ z ∈ U1 ∩ U2, map1 z = map2 z := by
    intro z ⟨hz1, hz2, _⟩
    set q := close3Q z; set v := torusThickInvV z
    have hq_pos : 0 < ‖q‖ := by linarith [hz2.2.1]
    have hu_n := close3UOfQ_norm b_q q hq_pos (by linarith only [hz1.2.2.1])
    have hlv : ‖lam • v‖ ≤ 9 / 8 := by rw [norm_smul, Real.norm_of_nonneg hlam0.le]; nlinarith [hz1.2.2.2]
    have hinn := hInner (close3UOfQ b_q q) (lam • v)
      (by rw [hu_n]; linarith [hz1.2.2.1]) (by rw [hu_n]; linarith [hz2.2.1]) hlv
    have hw_eq : r_p • tgReflX2D b_q (((3 / 2 - ‖close3UOfQ b_q q‖) * ‖close3UOfQ b_q q‖⁻¹) • close3UOfQ b_q q) =
        (close3RadRamp r_p ‖q‖ * ‖q‖⁻¹) • q := by
      rw [hu_n]; unfold close3UOfQ
      rw [map_smul, tgReflX2D_invol, smul_smul, smul_smul, close3RadRamp_eq_lo hz1.2.2.1.le]
      congr 1; field_simp [show 2 - 4 * ‖q‖ ≠ 0 by linarith [hz1.2.2.1], hq_pos.ne']; ring
    have hv_eq : ρ_n • tgReflY2D sgnV1 (tgReflX2D false (lam • v)) =
        tgReflX2D false (tgReflY2D sgnV1 (close3WidthRamp ρ' ‖q‖ • v)) := by
      rw [close3WidthRamp_eq_lo (by linarith [hz1.2.2.1] : ‖q‖ ≤ 7 / 16),
        map_smul, map_smul, map_smul, map_smul, smul_smul, hlam_mul, tgReflX2D_tgReflY2D_comm]
    dsimp only [map1, map2, pre2, close3NeckPre, ramp4D, close3RadScale4D]
    rw [hinn, close3ChordInv_fst, close3ChordInv_snd, hw_eq, hv_eq]
    set w := (close3RadRamp r_p ‖q‖ * ‖q‖⁻¹) • q
    set v' := close3WidthRamp ρ' ‖q‖ • v
    have hwn : ‖w‖ ≤ r_p * (33 / 32) := by
      have hpos : 0 ≤ r_p * (4 * ‖q‖ - 1 / 2) * ‖q‖⁻¹ :=
        mul_nonneg (mul_nonneg hrp0.le (by linarith [hz2.2.1])) (inv_nonneg.mpr hq_pos.le)
      dsimp only [w]; rw [close3RadRamp_eq_lo hz1.2.2.1.le, norm_smul, Real.norm_of_nonneg hpos,
        mul_assoc, inv_mul_cancel₀ hq_pos.ne', mul_one]; nlinarith [hz1.2.2.1]
    have hv'n : ‖v'‖ ≤ ρ' * (9 / 8) := by
      dsimp only [v']; rw [close3WidthRamp_eq_lo (by linarith [hz1.2.2.1] : ‖q‖ ≤ 7 / 16),
        norm_smul, Real.norm_of_nonneg hρ'0.le]; nlinarith [hz1.2.2.2]
    have hball : euc2ProdToEuc4 (w, tgReflX2D false (tgReflY2D sgnV1 v')) ∈ Metric.ball (0 : Euc4) r_H := by
      rw [mem_ball_zero_iff]
      have := euc2ProdToEuc4_norm_le w (tgReflX2D false (tgReflY2D sgnV1 v'))
      rw [tgReflX2D_norm, tgReflY2D_norm] at this; linarith
    exact hTsgn_eq_He w v' (by linarith) ((euc2_abs_coord_le v' 0).trans_lt (by linarith))
      ((euc2_abs_coord_le v' 1).trans_lt (by linarith)) hball
  have h23 : ∀ z ∈ U2 ∩ U3, map2 z = T_sgn.torusMap z := by
    intro z ⟨⟨hz2, _⟩, hz3⟩
    have hq_ge : 1 / 2 - 1 / 512 < ‖close3Q z‖ := by
      by_contra hle; push Not at hle
      exact hz3.2 ⟨hz2.1.1, by rw [← close3Q_norm_sq hz2.1]; nlinarith [norm_nonneg (close3Q z)]⟩
    dsimp only [map2, pre2, ramp4D, close3RadScale4D]
    rw [close3ChordInv_fst, close3ChordInv_snd,
      close3RadRamp_eq_hi (by linarith : 7 / 16 - 1 / 512 ≤ ‖close3Q z‖),
      close3WidthRamp_eq_hi hq_ge.le, mul_inv_cancel₀ (by linarith : ‖close3Q z‖ ≠ 0), one_smul, one_smul]
    exact congrArg T_sgn.torusMap (torusChordMap_close3ChordInv hz2.1)
  have h13_disj : Disjoint U1 U3 := Set.disjoint_left.mpr fun z hz1 hz3 =>
    hz3.2 ⟨hz1.1.1, by rw [← close3Q_norm_sq hz1.1]; nlinarith [hz1.2.2.1, norm_nonneg (close3Q z)]⟩
  let fRaw : Euc4 → M := fun z => if z ∈ U1 then map1 z else if z ∈ U2 then map2 z else T_sgn.torusMap z
  let Uraw : Set Euc4 := U1 ∪ U2 ∪ U3
  have hfRaw_U1 : ∀ z ∈ U1, fRaw z = map1 z := fun z hz => ite_eq_left hz
  have hfRaw_U2 : ∀ z ∈ U2, fRaw z = map2 z := fun z hz => by
    dsimp only [fRaw]
    by_cases h1 : z ∈ U1
    · rw [ite_eq_left h1]; exact h12 z ⟨h1, hz⟩
    · rw [ite_eq_right h1, ite_eq_left hz]
  have hfRaw_U3 : ∀ z ∈ U3, fRaw z = T_sgn.torusMap z := fun z hz => by
    dsimp only [fRaw]
    have h1 : z ∉ U1 := fun h => Set.disjoint_left.mp h13_disj h hz
    rw [ite_eq_right h1]
    by_cases h2 : z ∈ U2
    · rw [ite_eq_left h2]; exact h23 z ⟨h2, hz⟩
    · rw [ite_eq_right h2]
  have hU1_tube : ∀ z ∈ U1, tubeNeck4D 1 L wScale (close3NeckPre b_q lam z) ∈ U_tube ∧
      φ_euc (tubeNeck4D 1 L wScale (close3NeckPre b_q lam z)) ∈ close3GuideBox L R_cap ε_cap := by
    intro z hz
    have hun := close3UOfQ_norm b_q (close3Q z) (by linarith only [hz.2.1]) (by linarith only [hz.2.2.1])
    have h1 : 63 / 128 ≤ ‖(euc4ToEuc2Prod (close3NeckPre b_q lam z)).1‖ := by
      simp only [close3NeckPre, euc4ToEuc2Prod_euc2ProdToEuc4, hun]; linarith only [hz.2.2.1]
    have h2 : ‖(euc4ToEuc2Prod (close3NeckPre b_q lam z)).1‖ ≤ 129 / 128 := by
      simp only [close3NeckPre, euc4ToEuc2Prod_euc2ProdToEuc4, hun]; linarith only [hz.2.1]
    have h3 : ‖(euc4ToEuc2Prod (close3NeckPre b_q lam z)).2‖ ≤ 9 / 8 := by
      simp only [close3NeckPre, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hlam0.le]
      nlinarith only [hlam1, hz.2.2.2, norm_nonneg (torusThickInvV z)]
    have hb := hBox _ h1 h2 h3
    exact ⟨hTube_in _ h1 h2 h3, ⟨hb.2.1, hb.2.2.1, hb.2.2.2⟩⟩
  have hmap1_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ map1 U1 :=
    hE_cd.comp (hφ_cd.comp ((tubeNeck4D_contDiffOn 1 L wScale).comp (contDiffOn_close3NeckPre b_q lam)
      fun z hz => show (euc4ToEuc2Prod (close3NeckPre b_q lam z)).1 ≠ 0 from norm_ne_zero_iff.mp (by
        rw [close3NeckPre, euc4ToEuc2Prod_euc2ProdToEuc4,
          close3UOfQ_norm b_q (close3Q z) (by linarith only [hz.2.1]) (by linarith only [hz.2.2.1])]
        linarith only [hz.2.2.1]))
      fun z hz => (hU1_tube z hz).1).contMDiffOn fun z hz => hBox_sub (hU1_tube z hz).2
  have hmap2_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ map2 U2 :=
    T_sgn.htor_cd.comp (hpre2_cd.mono Set.inter_subset_left).contMDiffOn fun _ hz => hz.2
  have hfRaw_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ fRaw Uraw := by
    intro z hz
    rcases hz with (h1 | h2) | h3
    · exact ((hmap1_cd.contMDiffAt (hU1_open.mem_nhds h1)).congr_of_eventuallyEq
        (Filter.Eventually.mono (hU1_open.mem_nhds h1) hfRaw_U1)).contMDiffWithinAt
    · exact ((hmap2_cd.contMDiffAt (hU2_open.mem_nhds h2)).congr_of_eventuallyEq
        (Filter.Eventually.mono (hU2_open.mem_nhds h2) hfRaw_U2)).contMDiffWithinAt
    · exact ((T_sgn.htor_cd.contMDiffAt (T_sgn.htor_open.mem_nhds h3.1)).congr_of_eventuallyEq
        (Filter.Eventually.mono (hU3_open.mem_nhds h3) hfRaw_U3)).contMDiffWithinAt
  -- Three-way partition of `modelPuncturedTorus4D`:
  let inR1 (z : Euc4) : Prop := z ∈ close3ChordDom ∧ 1 / 4 ≤ ‖close3Q z‖ ∧ ‖close3Q z‖ ≤ 3 / 8
  let inR2 (z : Euc4) : Prop := z ∈ close3ChordDom ∧ 3 / 8 < ‖close3Q z‖ ∧ ‖close3Q z‖ ≤ 1 / 2
  have hmem_U2 : ∀ z, z ∈ close3ChordDom → 3 / 8 ≤ ‖close3Q z‖ → ‖close3Q z‖ ≤ 1 / 2 →
      ‖torusThickInvV z‖ ≤ 1 → z ∈ U2 := fun z hcd hlo hhi hv =>
    ⟨⟨hcd, by linarith, by linarith, by linarith⟩,
     T_sgn.htor_dom_full (close3RampChord_props hrp0 hrp_q hρ'0 hρ'1 hcd hlo hhi hv).2.2.2.1⟩
  have hpart : ∀ z ∈ modelPuncturedTorus4D,
      (inR1 z ∧ z ∈ U1 ∧ ‖torusThickInvV z‖ ≤ 1) ∨
      (inR2 z ∧ z ∈ U2 ∧ ‖torusThickInvV z‖ ≤ 1) ∨
      (z ∈ U3 ∧ z ∈ swarmFullThickTorus4D ∧ z ∉ close3ChordBall (1 / 2)) := by
    intro z hz
    rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hθφ, _⟩, rfl⟩
    have hθu := mem_sphere_zero_iff_norm.mp θ.2
    have hφu := mem_sphere_zero_iff_norm.mp φ.2
    have hvn := mem_closedBall_zero_iff.mp v.2
    obtain ⟨k1, k2, k3, kdom⟩ := torusThickInv_leftInverse_open hθu hφu
      ((euc2_abs_coord_le v.1 0).trans_lt (by linarith))
      ((euc2_abs_coord_le v.1 1).trans_lt (by linarith))
    set d2 := ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2
    by_cases h1 : d2 ≤ (3 / 8 : ℝ) ^ 2
    · have hcd := close3_mem_close3ChordDom_of_dist_lt kdom (by rw [k1, k2]; linarith)
      have hqsq : ‖close3Q (torusThickMap θ.1 φ.1 v.1)‖ ^ 2 = d2 := by rw [close3Q_norm_sq hcd, k1, k2]
      have hql : 1 / 4 ≤ ‖close3Q (torusThickMap θ.1 φ.1 v.1)‖ := by
        have : (1 / 16 : ℝ) ≤ d2 := hθφ; nlinarith [norm_nonneg (close3Q (torusThickMap θ.1 φ.1 v.1))]
      have hqu : ‖close3Q (torusThickMap θ.1 φ.1 v.1)‖ ≤ 3 / 8 := by
        nlinarith [norm_nonneg (close3Q (torusThickMap θ.1 φ.1 v.1))]
      exact Or.inl ⟨⟨hcd, hql, hqu⟩, ⟨hcd, by linarith, by linarith, by rw [k3]; linarith⟩, by rw [k3]; exact hvn⟩
    · by_cases h2 : d2 ≤ (1 / 2 : ℝ) ^ 2
      · have hcd := close3_mem_close3ChordDom_of_dist_lt kdom (by rw [k1, k2]; linarith)
        have hqsq : ‖close3Q (torusThickMap θ.1 φ.1 v.1)‖ ^ 2 = d2 := by rw [close3Q_norm_sq hcd, k1, k2]
        have hql : 3 / 8 < ‖close3Q (torusThickMap θ.1 φ.1 v.1)‖ := by
          nlinarith [norm_nonneg (close3Q (torusThickMap θ.1 φ.1 v.1))]
        have hqu : ‖close3Q (torusThickMap θ.1 φ.1 v.1)‖ ≤ 1 / 2 := by
          nlinarith [norm_nonneg (close3Q (torusThickMap θ.1 φ.1 v.1))]
        exact Or.inr (Or.inl ⟨⟨hcd, hql, hqu⟩, hmem_U2 _ hcd hql.le hqu (by rw [k3]; exact hvn), by rw [k3]; exact hvn⟩)
      · exact Or.inr (Or.inr ⟨⟨T_sgn.htor_dom ⟨((θ, φ), v), ⟨hθφ, mem_univ v⟩, rfl⟩,
          fun ⟨_, hle⟩ => by rw [k1, k2] at hle; nlinarith⟩,
          ⟨θ.1, φ.1, v.1, hθu, hφu, hvn, rfl⟩,
          fun hb => by have := close3Q_norm_sq hb.1; rw [k1, k2] at this; nlinarith [hb.2, norm_nonneg (close3Q (torusThickMap θ.1 φ.1 v.1))]⟩)
  -- Open domain with bijective `fderiv`:
  let Udom : Set Euc4 := {z ∈ Uraw | Function.Bijective (fderiv ℝ (chartAt Euc4 (fRaw z) ∘ fRaw) z)}
  have hModel_sub : modelPuncturedTorus4D ⊆ Udom := by
    intro z0 hz0
    rcases hpart z0 hz0 with ⟨h1R, hzU1, hv⟩ | ⟨h2R, hzU2, hv⟩ | ⟨hzU3, _, _⟩
    · refine ⟨Or.inl (Or.inl hzU1), ?_⟩
      have hev : chartAt Euc4 (fRaw z0) ∘ fRaw =ᶠ[𝓝 z0] chartAt Euc4 (map1 z0) ∘ map1 := by
        rw [hfRaw_U1 _ hzU1]
        exact Filter.Eventually.mono (hU1_open.mem_nhds hzU1) fun w hw => congrArg _ (hfRaw_U1 w hw)
      rw [hev.fderiv_eq]
      have hun := close3UOfQ_norm b_q (close3Q z0) (by linarith only [h1R.2.1]) (by linarith only [h1R.2.2])
      have hb_pre := close3NeckPre_bij b_q hlam0 h1R.1 h1R.2.1 h1R.2.2
      have hb_t := tubeNeck4D_bijective_fderiv zero_lt_one hL hw0 hw_max (z := close3NeckPre b_q lam z0)
        (by simp only [close3NeckPre, euc4ToEuc2Prod_euc2ProdToEuc4, hun]; linarith only [h1R.2.2])
        (by simp only [close3NeckPre, euc4ToEuc2Prod_euc2ProdToEuc4, hun]; linarith only [h1R.2.1])
        (by simp only [close3NeckPre, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hlam0.le]; nlinarith only [hlam1, hv, norm_nonneg (torusThickInvV z0)])
      have hd_pre := ((contDiffOn_close3NeckPre b_q lam).contDiffAt (hU1_open.mem_nhds hzU1)).differentiableAt (by simp)
      have hd_t := ((tubeNeck4D_contDiffOn 1 L wScale).contDiffAt
        ((isOpen_ne.preimage euc4FstCLM.continuous).mem_nhds
          (show (euc4ToEuc2Prod (close3NeckPre b_q lam z0)).1 ≠ 0 from
            norm_ne_zero_iff.mp (by rw [close3NeckPre, euc4ToEuc2Prod_euc2ProdToEuc4, hun]; linarith only [h1R.2.2])))).differentiableAt (by simp)
      have hd_φ := (hφ_cd.contDiffAt (hUtube_open.mem_nhds (hU1_tube z0 hzU1).1)).differentiableAt (by simp)
      have hd_E := close3_chart_comp_diffAt hUE_open hE_cd (hBox_sub (hU1_tube z0 hzU1).2)
      change Function.Bijective (fderiv ℝ ((chartAt Euc4 (map1 z0) ∘ E) ∘ (φ_euc ∘ (tubeNeck4D 1 L wScale ∘ close3NeckPre b_q lam))) z0)
      rw [fderiv_comp z0 hd_E (hd_φ.comp z0 (hd_t.comp z0 hd_pre)),
        fderiv_comp z0 hd_φ (hd_t.comp z0 hd_pre), fderiv_comp z0 hd_t hd_pre]
      exact (hE_bij _ (hBox_sub (hU1_tube z0 hzU1).2)).comp ((hφ_bij _ (hU1_tube z0 hzU1).1).comp (hb_t.comp hb_pre))
    · refine ⟨Or.inl (Or.inr hzU2), ?_⟩
      have hev : chartAt Euc4 (fRaw z0) ∘ fRaw =ᶠ[𝓝 z0] chartAt Euc4 (map2 z0) ∘ map2 := by
        rw [hfRaw_U2 _ hzU2]
        exact Filter.Eventually.mono (hU2_open.mem_nhds hzU2) fun w hw => congrArg _ (hfRaw_U2 w hw)
      rw [hev.fderiv_eq]
      have hp := close3RampChord_props hrp0 hrp_q hρ'0 hρ'1 h2R.1 h2R.2.1.le h2R.2.2 hv
      have hb1 := close3ChordInv_bijective_fderiv h2R.1 (by linarith [h2R.2.2])
      have hb2 := close3RadScale4D_bijective_fderiv (contDiff_close3RadRamp r_p) (contDiff_close3WidthRamp ρ')
        (z := close3ChordInv z0)
        (by rw [close3ChordInv_fst]; exact norm_ne_zero_iff.mp (by linarith [h2R.2.1]))
        (by rw [close3ChordInv_fst]; exact lt_of_lt_of_le hrp0 (close3RadRamp_bounds hrp0 hrp_q h2R.2.1.le h2R.2.2).1)
        (by rw [close3ChordInv_fst]; exact (deriv_close3RadRamp_pos hrp0 hrp_q (by linarith [h2R.2.1])).ne')
        (by rw [close3ChordInv_fst]; exact (lt_of_lt_of_le hρ'0 (close3WidthRamp_bounds hρ'1).1).ne')
      have hb3 : Function.Bijective (fderiv ℝ torusChordMap (ramp4D (close3ChordInv z0))) := by
        have := torusChordMap_bijective_fderiv
          (q := (euc4ToEuc2Prod (ramp4D (close3ChordInv z0))).1)
          (v := (euc4ToEuc2Prod (ramp4D (close3ChordInv z0))).2)
          (by linarith only [hp.2.1, h2R.2.2])
          ((euc2_abs_coord_le _ 0).trans_lt (by linarith only [hp.2.2.1]))
          ((euc2_abs_coord_le _ 1).trans_lt (by linarith only [hp.2.2.1]))
        simpa [euc2ProdToEuc4_euc4ToEuc2Prod] using this
      have hd1 := (contDiffOn_close3ChordInv.contDiffAt (isOpen_close3ChordDom.mem_nhds h2R.1)).differentiableAt (by simp)
      have hd2 := ((contDiffOn_close3RadScale4D (contDiff_close3RadRamp r_p) (contDiff_close3WidthRamp ρ')).contDiffAt
        ((isOpen_ne.preimage euc4FstCLM.continuous).mem_nhds
          (show (euc4ToEuc2Prod (close3ChordInv z0)).1 ≠ 0 by
            rw [close3ChordInv_fst]; exact norm_ne_zero_iff.mp (by linarith only [h2R.2.1])))).differentiableAt (by simp)
      have hd3 := (contDiffOn_torusChordMap_ball.contDiffAt
        ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds
          (show ‖(euc4ToEuc2Prod (ramp4D (close3ChordInv z0))).1‖ < 2 by linarith [hp.2.1, h2R.2.2]))).differentiableAt (by simp)
      have hd4 := close3_chart_comp_diffAt T_sgn.htor_open T_sgn.htor_cd hzU2.2
      have hd21 : DifferentiableAt ℝ (ramp4D ∘ close3ChordInv) z0 := hd2.comp z0 hd1
      have hd321 : DifferentiableAt ℝ (torusChordMap ∘ (ramp4D ∘ close3ChordInv)) z0 := hd3.comp z0 hd21
      have hc1 := fderiv_comp (f := torusChordMap ∘ (ramp4D ∘ close3ChordInv))
        (g := chartAt Euc4 (T_sgn.torusMap (pre2 z0)) ∘ T_sgn.torusMap) z0 hd4 hd321
      have hc2 := fderiv_comp (f := ramp4D ∘ close3ChordInv) (g := torusChordMap) z0 hd3 hd21
      have hc3 := fderiv_comp (f := close3ChordInv) (g := ramp4D) z0 hd2 hd1
      change Function.Bijective (fderiv ℝ ((chartAt Euc4 (T_sgn.torusMap (pre2 z0)) ∘ T_sgn.torusMap) ∘
        (torusChordMap ∘ (ramp4D ∘ close3ChordInv))) z0)
      rw [hc1, hc2, hc3]
      exact (T_sgn.htor_bij _ hzU2.2).comp (hb3.comp (hb2.comp hb1))
    · refine ⟨Or.inr hzU3, ?_⟩
      have hev : chartAt Euc4 (fRaw z0) ∘ fRaw =ᶠ[𝓝 z0] chartAt Euc4 (T_sgn.torusMap z0) ∘ T_sgn.torusMap := by
        rw [hfRaw_U3 _ hzU3]
        exact Filter.Eventually.mono (hU3_open.mem_nhds hzU3) fun w hw => congrArg _ (hfRaw_U3 w hw)
      rw [hev.fderiv_eq]; exact T_sgn.htor_bij z0 hzU3.1
  -- Disjointness `R1 (‖q‖ < 3/8)` vs `R2 ∪ R3`:
  have hR1_disj_T : ∀ z₁, inR1 z₁ → ‖close3Q z₁‖ < 3 / 8 → ‖torusThickInvV z₁‖ ≤ 1 →
      ∀ z₂ ∈ modelPuncturedTorus4D, ¬ inR1 z₂ → map1 z₁ ≠ fRaw z₂ := by
    intro z₁ hR1 hq1_lt hv1 z₂ hz₂ hnot1 heq
    have hz1U1 : z₁ ∈ U1 := ⟨hR1.1, by linarith only [hR1.2.1], by linarith only [hR1.2.2], by linarith only [hv1]⟩
    have hun1 := close3UOfQ_norm b_q (close3Q z₁) (by linarith only [hR1.2.1]) (by linarith only [hR1.2.2])
    rcases hpart z₂ hz₂ with ⟨h2R, _, _⟩ | ⟨h2R, hz2U2, hv2⟩ | ⟨hz2U3, hz2Full, hz2Not⟩
    · exact hnot1 h2R
    · rw [hfRaw_U2 z₂ hz2U2] at heq
      have hp2 := close3RampChord_props hrp0 hrp_q hρ'0 hρ'1 h2R.1 h2R.2.1.le h2R.2.2 hv2
      set w2 := (euc4ToEuc2Prod (ramp4D (close3ChordInv z₂))).1
      set v2' := (euc4ToEuc2Prod (ramp4D (close3ChordInv z₂))).2
      by_cases hnear : ‖w2‖ ≤ r_H / 2
      · have hq2_lt : ‖close3Q z₂‖ < 7 / 16 := by
          by_contra hge; push Not at hge
          have hhi := close3RadRamp_eq_hi (r := r_p) (by linarith only [hge] : 7 / 16 - 1 / 512 ≤ ‖close3Q z₂‖)
          linarith only [hhi, hp2.1, hrH_lt, hnear, hge]
        have hv2'_eq : v2' = ρ' • torusThickInvV z₂ := by
          simp [v2', ramp4D, close3RadScale4D, close3ChordInv_fst, close3ChordInv_snd,
            close3WidthRamp_eq_lo hq2_lt.le]
        set w_e := tgReflX2D false (tgReflY2D sgnV1 v2')
        have hwe_n : ‖w_e‖ ≤ ρ' := by
          rw [tgReflX2D_norm, tgReflY2D_norm, hv2'_eq, norm_smul, Real.norm_of_nonneg hρ'0.le]
          nlinarith only [hρ'0, hv2]
        have hball : euc2ProdToEuc4 (w2, w_e) ∈ Metric.ball (0 : Euc4) r_H :=
          mem_ball_zero_iff.mpr (by linarith only [euc2ProdToEuc4_norm_le w2 w_e, hnear, hwe_n, hρ'rH, hrH0])
        have hmap2_eq : map2 z₂ = E (axisL + H_end (euc2ProdToEuc4 (w2, w_e))) := by
          have := hTsgn_eq_He w2 v2' (by linarith only [hnear, hrH_lt])
            ((euc2_abs_coord_le v2' 0).trans_lt (by linarith only [hp2.2.2.1]))
            ((euc2_abs_coord_le v2' 1).trans_lt (by linarith only [hp2.2.2.1])) hball
          simpa [map2, pre2, w2, v2', euc2ProdToEuc4_euc4ToEuc2Prod] using this.symm
        rw [hmap2_eq] at heq
        exact hEnd_disj (close3UOfQ b_q (close3Q z₁)) (lam • torusThickInvV z₁) w2 w_e
          (by rw [hun1]; linarith only [hq1_lt]) (by rw [hun1]; linarith only [hR1.2.1])
          (by rw [norm_smul, Real.norm_of_nonneg hlam0.le]; nlinarith only [hlam0, hlam1, hv1, norm_nonneg (torusThickInvV z₁)])
          (hp2.1 ▸ (close3RadRamp_bounds hrp0 hrp_q h2R.2.1.le h2R.2.2).1) hnear (hwe_n.trans hρ'le)
          (hE_inj (hBox_sub (hU1_tube z₁ hz1U1).2) (hHe_sub _ hball) heq)
      · push Not at hnear
        have hnot : pre2 z₂ ∉ close3ChordBall (r_H / 2) := fun hb => by
          have : close3Q (pre2 z₂) = w2 := by rw [← close3ChordInv_fst, hp2.2.2.2.2.2]
          linarith only [hb.2, this ▸ hnear]
        exact Set.disjoint_left.mp hBox_disj_far_sgn
          ⟨φ_euc (tubeNeck4D 1 L wScale (close3NeckPre b_q lam z₁)), (hU1_tube z₁ hz1U1).2, rfl⟩
          ⟨pre2 z₂, ⟨hp2.2.2.2.1, hnot⟩, heq.symm⟩
    · rw [hfRaw_U3 z₂ hz2U3] at heq
      exact Set.disjoint_left.mp hBox_disj_far_sgn
        ⟨φ_euc (tubeNeck4D 1 L wScale (close3NeckPre b_q lam z₁)), (hU1_tube z₁ hz1U1).2, rfl⟩
        ⟨z₂, ⟨hz2Full, fun hb => hz2Not ⟨hb.1, hb.2.trans (by linarith only [hrH_lt])⟩⟩, heq.symm⟩
  -- Helper: `R2 (‖q‖ < 1/2)` cannot meet `R3`:
  have hR2_disj_R3 : ∀ z₁, z₁ ∈ close3ChordDom → 3 / 8 ≤ ‖close3Q z₁‖ → ‖close3Q z₁‖ < 1 / 2 →
      ‖torusThickInvV z₁‖ ≤ 1 → ∀ z₂ ∈ swarmFullThickTorus4D, z₂ ∉ close3ChordBall (1 / 2) →
      map2 z₁ ≠ T_sgn.torusMap z₂ := by
    intro z₁ hcd hlo hlt hv1 z₂ hz2Full hz2Not heq
    have hp1 := close3RampChord_props hrp0 hrp_q hρ'0 hρ'1 hcd hlo hlt.le hv1
    have htc := T_sgn.htor_inj_full hp1.2.2.2.1 hz2Full heq
    apply hz2Not; rw [← htc]
    exact ⟨hp1.2.2.2.2.1, by rw [← close3ChordInv_fst, hp1.2.2.2.2.2]; linarith [hp1.2.1]⟩
  -- Global injectivity on `modelPuncturedTorus4D`:
  have hInj : Set.InjOn fRaw modelPuncturedTorus4D := by
    intro z₁ hz₁ z₂ hz₂ heq
    rcases hpart z₁ hz₁ with ⟨h1R, hz1U1, hv1⟩ | ⟨h1R, hz1U2, hv1⟩ | ⟨hz1U3, hz1Full, hz1Not⟩
    · rw [hfRaw_U1 z₁ hz1U1] at heq
      rcases hpart z₂ hz₂ with ⟨h2R, hz2U1, hv2⟩ | ⟨h2R, hz2U2, hv2⟩ | ⟨hz2U3, hz2Full, hz2Not⟩
      · rw [hfRaw_U1 z₂ hz2U1] at heq
        have hp2 := hφ_inj (hU1_tube z₁ hz1U1).1 (hU1_tube z₂ hz2U1).1
          (hE_inj (hBox_sub (hU1_tube z₁ hz1U1).2) (hBox_sub (hU1_tube z₂ hz2U1).2) heq)
        have hun1 := close3UOfQ_norm b_q (close3Q z₁) (by linarith only [h1R.2.1]) (by linarith only [h1R.2.2])
        have hun2 := close3UOfQ_norm b_q (close3Q z₂) (by linarith only [h2R.2.1]) (by linarith only [h2R.2.2])
        have hp3 := tubeNeck4D_injOn zero_lt_one hL hw0 hw_max
          (x₁ := close3NeckPre b_q lam z₁) (x₂ := close3NeckPre b_q lam z₂)
          ⟨by simp only [close3NeckPre, euc4ToEuc2Prod_euc2ProdToEuc4, hun1]; linarith only [h1R.2.2],
           by simp only [close3NeckPre, euc4ToEuc2Prod_euc2ProdToEuc4, hun1]; linarith only [h1R.2.1],
           by simp only [close3NeckPre, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hlam0.le]; nlinarith only [hlam1, hv1, norm_nonneg (torusThickInvV z₁)]⟩
          ⟨by simp only [close3NeckPre, euc4ToEuc2Prod_euc2ProdToEuc4, hun2]; linarith only [h2R.2.2],
           by simp only [close3NeckPre, euc4ToEuc2Prod_euc2ProdToEuc4, hun2]; linarith only [h2R.2.1],
           by simp only [close3NeckPre, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hlam0.le]; nlinarith only [hlam1, hv2, norm_nonneg (torusThickInvV z₂)]⟩ hp2
        have hpair := congrArg euc4ToEuc2Prod hp3
        simp only [close3NeckPre, euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at hpair
        have hneq : ‖close3Q z₁‖ = ‖close3Q z₂‖ := by
          have := congrArg norm hpair.1; rw [hun1, hun2] at this; linarith only [this]
        have hueq : ((2 - 4 * ‖close3Q z₁‖) * ‖close3Q z₁‖⁻¹) • close3Q z₁ =
            ((2 - 4 * ‖close3Q z₂‖) * ‖close3Q z₂‖⁻¹) • close3Q z₂ := by
          simpa [close3UOfQ, tgReflX2D_invol] using congrArg (tgReflX2D b_q) hpair.1
        have hqeq : close3Q z₁ = close3Q z₂ :=
          smul_right_injective (Euc 2)
            (mul_ne_zero (show (0 : ℝ) < 2 - 4 * ‖close3Q z₂‖ by linarith only [h2R.2.2]).ne'
              (inv_ne_zero (show (0 : ℝ) < ‖close3Q z₂‖ by linarith only [h2R.2.1]).ne'))
            (by simpa [hneq] using hueq)
        have hveq : torusThickInvV z₁ = torusThickInvV z₂ := smul_right_injective (Euc 2) hlam0.ne' hpair.2
        have hcieq : close3ChordInv z₁ = close3ChordInv z₂ := by
          rw [← euc2ProdToEuc4_euc4ToEuc2Prod (close3ChordInv z₁),
            ← euc2ProdToEuc4_euc4ToEuc2Prod (close3ChordInv z₂)]
          exact congrArg euc2ProdToEuc4 (Prod.ext
            (by rw [close3ChordInv_fst, close3ChordInv_fst, hqeq])
            (by rw [close3ChordInv_snd, close3ChordInv_snd, hveq]))
        rw [← torusChordMap_close3ChordInv h1R.1, ← torusChordMap_close3ChordInv h2R.1, hcieq]
      · rcases lt_or_eq_of_le h1R.2.2 with hlt | h38
        · exact (hR1_disj_T z₁ h1R hlt hv1 z₂ hz₂ (fun h => by linarith only [h.2.2, h2R.2.1]) heq).elim
        · have hle12 : ‖close3Q z₁‖ ≤ 1 / 2 := by rw [h38]; norm_num
          have hz1U2 := hmem_U2 z₁ h1R.1 h38.ge hle12 hv1
          rw [h12 z₁ ⟨hz1U1, hz1U2⟩, hfRaw_U2 z₂ hz2U2] at heq
          exact close3RampChord_inj hrp0 hrp_q hρ'0 hρ'1 h1R.1 h2R.1 h38.ge hle12 hv1
            h2R.2.1.le h2R.2.2 hv2
            (T_sgn.htor_inj_full (close3RampChord_props hrp0 hrp_q hρ'0 hρ'1 h1R.1 h38.ge hle12 hv1).2.2.2.1
              (close3RampChord_props hrp0 hrp_q hρ'0 hρ'1 h2R.1 h2R.2.1.le h2R.2.2 hv2).2.2.2.1 heq)
      · rcases lt_or_eq_of_le h1R.2.2 with hlt | h38
        · exact (hR1_disj_T z₁ h1R hlt hv1 z₂ hz₂ (fun h => hz2Not ⟨h.1, h.2.2.trans_lt (by norm_num)⟩) heq).elim
        · have hlt12 : ‖close3Q z₁‖ < 1 / 2 := by rw [h38]; norm_num
          have hz1U2 := hmem_U2 z₁ h1R.1 h38.ge hlt12.le hv1
          rw [h12 z₁ ⟨hz1U1, hz1U2⟩, hfRaw_U3 z₂ hz2U3] at heq
          exact (hR2_disj_R3 z₁ h1R.1 h38.ge hlt12 hv1 z₂ hz2Full hz2Not heq).elim
    · rcases hpart z₂ hz₂ with ⟨h2R, hz2U1, hv2⟩ | ⟨h2R, hz2U2, hv2⟩ | ⟨hz2U3, hz2Full, hz2Not⟩
      · rcases lt_or_eq_of_le h2R.2.2 with hlt | h38
        · exact (hR1_disj_T z₂ h2R hlt hv2 z₁ hz₁ (fun h => by linarith only [h.2.2, h1R.2.1])
            (hfRaw_U1 z₂ hz2U1 ▸ heq.symm)).elim
        · have hle12 : ‖close3Q z₂‖ ≤ 1 / 2 := by rw [h38]; norm_num
          have hz2U2 := hmem_U2 z₂ h2R.1 h38.ge hle12 hv2
          rw [hfRaw_U2 z₁ hz1U2, hfRaw_U2 z₂ hz2U2] at heq
          exact close3RampChord_inj hrp0 hrp_q hρ'0 hρ'1 h1R.1 h2R.1 h1R.2.1.le h1R.2.2 hv1
            h38.ge hle12 hv2
            (T_sgn.htor_inj_full (close3RampChord_props hrp0 hrp_q hρ'0 hρ'1 h1R.1 h1R.2.1.le h1R.2.2 hv1).2.2.2.1
              (close3RampChord_props hrp0 hrp_q hρ'0 hρ'1 h2R.1 h38.ge hle12 hv2).2.2.2.1 heq)
      · rw [hfRaw_U2 z₁ hz1U2, hfRaw_U2 z₂ hz2U2] at heq
        exact close3RampChord_inj hrp0 hrp_q hρ'0 hρ'1 h1R.1 h2R.1 h1R.2.1.le h1R.2.2 hv1
          h2R.2.1.le h2R.2.2 hv2
          (T_sgn.htor_inj_full (close3RampChord_props hrp0 hrp_q hρ'0 hρ'1 h1R.1 h1R.2.1.le h1R.2.2 hv1).2.2.2.1
            (close3RampChord_props hrp0 hrp_q hρ'0 hρ'1 h2R.1 h2R.2.1.le h2R.2.2 hv2).2.2.2.1 heq)
      · rcases lt_or_eq_of_le h1R.2.2 with hlt | hhalf
        · rw [hfRaw_U2 z₁ hz1U2, hfRaw_U3 z₂ hz2U3] at heq
          exact (hR2_disj_R3 z₁ h1R.1 h1R.2.1.le hlt hv1 z₂ hz2Full hz2Not heq).elim
        · have hz1U3 : z₁ ∈ U3 := ⟨T_sgn.htor_dom hz₁, fun ⟨_, hle⟩ => by
            rw [← close3Q_norm_sq h1R.1, hhalf] at hle; norm_num at hle⟩
          rw [hfRaw_U3 z₁ hz1U3, hfRaw_U3 z₂ hz2U3] at heq
          exact T_sgn.htor_inj hz₁ hz₂ heq
    · rcases hpart z₂ hz₂ with ⟨h2R, hz2U1, hv2⟩ | ⟨h2R, hz2U2, hv2⟩ | ⟨hz2U3, _, _⟩
      · rcases lt_or_eq_of_le h2R.2.2 with hlt | h38
        · exact (hR1_disj_T z₂ h2R hlt hv2 z₁ hz₁ (fun h => hz1Not ⟨h.1, h.2.2.trans_lt (by norm_num)⟩)
            (hfRaw_U1 z₂ hz2U1 ▸ heq.symm)).elim
        · have hlt12 : ‖close3Q z₂‖ < 1 / 2 := by rw [h38]; norm_num
          have hz2U2 := hmem_U2 z₂ h2R.1 h38.ge hlt12.le hv2
          rw [hfRaw_U3 z₁ hz1U3, hfRaw_U2 z₂ hz2U2] at heq
          exact (hR2_disj_R3 z₂ h2R.1 h38.ge hlt12 hv2 z₁ hz1Full hz1Not heq.symm).elim
      · rcases lt_or_eq_of_le h2R.2.2 with hlt | hhalf
        · rw [hfRaw_U3 z₁ hz1U3, hfRaw_U2 z₂ hz2U2] at heq
          exact (hR2_disj_R3 z₂ h2R.1 h2R.2.1.le hlt hv2 z₁ hz1Full hz1Not heq.symm).elim
        · have hz2U3 : z₂ ∈ U3 := ⟨T_sgn.htor_dom hz₂, fun ⟨_, hle⟩ => by
            rw [← close3Q_norm_sq h2R.1, hhalf] at hle; norm_num at hle⟩
          rw [hfRaw_U3 z₁ hz1U3, hfRaw_U3 z₂ hz2U3] at heq
          exact T_sgn.htor_inj hz₁ hz₂ heq
      · rw [hfRaw_U3 z₁ hz1U3, hfRaw_U3 z₂ hz2U3] at heq
        exact T_sgn.htor_inj hz₁ hz₂ heq
  -- Outer collar evaluation:
  have hCollar : ∀ u v : Euc 2, 63 / 64 ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      let q : Euc 2 := (((2 - ‖u‖) / 4) * ‖u‖⁻¹) • tgReflX2D b_q u
      let z : Euc4 := torusChordMap (euc2ProdToEuc4 (q, v))
      z ∈ modelPuncturedTorus4D ∧ (‖u‖ < 1 → ‖v‖ < 1 → z ∈ modelPuncturedTorus4DInt) ∧
      fRaw z = F_start (euc2ProdToEuc4 (u_s + r_p • u, ρ' • v)) := by
    intro u v hu_lo hu_hi hv_le
    set q : Euc 2 := (((2 - ‖u‖) / 4) * ‖u‖⁻¹) • tgReflX2D b_q u
    set z : Euc4 := torusChordMap (euc2ProdToEuc4 (q, v))
    have hu_pos : 0 < ‖u‖ := by linarith only [hu_lo]
    have hqn : ‖q‖ = (2 - ‖u‖) / 4 := by
      dsimp only [q]
      rw [norm_smul, tgReflX2D_norm,
        Real.norm_of_nonneg (mul_nonneg (by linarith only [hu_hi]) (inv_nonneg.mpr hu_pos.le)),
        mul_assoc, inv_mul_cancel₀ hu_pos.ne', mul_one]
    have hq_lo : 1 / 4 ≤ ‖q‖ := by rw [hqn]; linarith only [hu_hi]
    have hq_hi : ‖q‖ ≤ 1 / 4 + 1 / 256 := by rw [hqn]; linarith only [hu_lo]
    obtain ⟨hcd, hcinv⟩ := close3ChordInv_torusChordMap (hq_hi.trans (by norm_num))
      ((euc2_abs_coord_le v 0).trans_lt (by linarith only [hv_le]))
      ((euc2_abs_coord_le v 1).trans_lt (by linarith only [hv_le]))
    have hqz : close3Q z = q := by rw [← close3ChordInv_fst, hcinv, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hvz : torusThickInvV z = v := by rw [← close3ChordInv_snd, hcinv, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hzU1 : z ∈ U1 := ⟨hcd, by rw [hqz]; linarith only [hq_lo], by rw [hqz]; linarith only [hq_hi], by rw [hvz]; linarith only [hv_le]⟩
    have huq : close3UOfQ b_q q = u := by
      unfold close3UOfQ; dsimp only [q]
      rw [map_smul, map_smul, tgReflX2D_invol, smul_smul, hqn]
      have : (2 - 4 * ((2 - ‖u‖) / 4)) * ((2 - ‖u‖) / 4)⁻¹ * ((2 - ‖u‖) / 4 * ‖u‖⁻¹) = 1 := by
        have h2u : (2 - ‖u‖ : ℝ) ≠ 0 := (show (0 : ℝ) < 2 - ‖u‖ by linarith only [hu_hi]).ne'
        field_simp [h2u, hu_pos.ne']
        ring
      rw [this, one_smul]
    have hball : euc2ProdToEuc4 (r_p • u, ρ' • v) ∈ Metric.ball (0 : Euc4) r_H := by
      rw [mem_ball_zero_iff]
      have h1 : ‖r_p • u‖ ≤ r_p := by rw [norm_smul, Real.norm_of_nonneg hrp0.le]; nlinarith only [hrp0, hu_hi]
      have h2 : ‖ρ' • v‖ ≤ ρ' := by rw [norm_smul, Real.norm_of_nonneg hρ'0.le]; nlinarith only [hρ'0, hv_le]
      linarith only [euc2ProdToEuc4_norm_le (r_p • u) (ρ' • v), h1, h2, hrp_rH, hρ'rH, hrH0]
    refine ⟨torusChordMap_mem_modelPuncturedTorus4D (by simpa using hq_lo)
        (by simpa using hq_hi.trans (by norm_num)) (by simpa using hv_le), ?_, ?_⟩
    · intro hult hvlt
      have hq0 : |q 0| ≤ 2 := (euc2_abs_coord_le q 0).trans (hq_hi.trans (by norm_num))
      have hq1 : |q 1| ≤ 2 := (euc2_abs_coord_le q 1).trans (hq_hi.trans (by norm_num))
      refine ⟨((⟨chordS1 (q 0), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hq0)⟩,
                ⟨chordS1 (q 1), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hq1)⟩),
               ⟨v, mem_closedBall_zero_iff.mpr hv_le⟩), ⟨?_, mem_ball_zero_iff.mpr hvlt⟩, rfl⟩
      change (1 / 16 : ℝ) < ‖chordS1 (q 0) - torusBaseE0‖ ^ 2 + ‖chordS1 (q 1) - torusBaseE0‖ ^ 2
      rw [norm_sq_chordS1_sub_e0 hq0, norm_sq_chordS1_sub_e0 hq1, ← euc2_norm_sq_expand, hqn]; nlinarith only [hu_lo, hult]
    · rw [hfRaw_U1 z hzU1]; dsimp only [map1, close3NeckPre]
      rw [hqz, hvz, huq, hOuter u (lam • v) hu_lo (by linarith only [hu_hi])
        (by rw [norm_smul, Real.norm_of_nonneg hlam0.le]; nlinarith only [hlam0, hlam1, hv_le, norm_nonneg v]), smul_smul, hlam_mul]
      exact hHs_eq _ _ hball
  -- Image dichotomy:
  have himage_cases : ∀ z ∈ modelPuncturedTorus4D,
      (z ∈ close3ChordDom ∧ 1 / 4 ≤ ‖close3Q z‖ ∧ ‖close3Q z‖ ≤ 3 / 8 ∧
        ∃ p ∈ close3GuideBox L R_cap ε_cap, y_min ≤ ‖(euc4ToEuc2Prod p).1‖ ∧ fRaw z = E p) ∨
      (∃ w ∈ swarmFullThickTorus4D \ close3ChordBall r_p,
        (w ∈ close3ChordBall (7 / 16 - 1 / 512) → ‖torusThickInvV w‖ ≤ ρ') ∧
        fRaw z = T_sgn.torusMap w) := by
    intro z hz
    rcases hpart z hz with ⟨h1R, hz1U1, hv1⟩ | ⟨h2R, hz2U2, hv2⟩ | ⟨hz3U3, hz3Full, hz3Not⟩
    · left
      have hun := close3UOfQ_norm b_q (close3Q z) (by linarith only [h1R.2.1]) (by linarith only [h1R.2.2])
      exact ⟨h1R.1, h1R.2.1, h1R.2.2, _, (hU1_tube z hz1U1).2,
        hzmin_le ⟨by simp only [close3NeckPre, euc4ToEuc2Prod_euc2ProdToEuc4, hun]; linarith only [h1R.2.2],
          by simp only [close3NeckPre, euc4ToEuc2Prod_euc2ProdToEuc4, hun]; linarith only [h1R.2.1],
          by simp only [close3NeckPre, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hlam0.le]; nlinarith only [hlam1, hv1, norm_nonneg (torusThickInvV z)]⟩,
        hfRaw_U1 z hz1U1⟩
    · right
      have hp := close3RampChord_props hrp0 hrp_q hρ'0 hρ'1 h2R.1 h2R.2.1.le h2R.2.2 hv2
      have hrb := close3RadRamp_bounds hrp0 hrp_q h2R.2.1.le h2R.2.2
      have hqeq : close3Q (pre2 z) = (euc4ToEuc2Prod (ramp4D (close3ChordInv z))).1 := by
        rw [← close3ChordInv_fst, hp.2.2.2.2.2]
      have hveq : torusThickInvV (pre2 z) = (euc4ToEuc2Prod (ramp4D (close3ChordInv z))).2 := by
        rw [← close3ChordInv_snd, hp.2.2.2.2.2]
      refine ⟨pre2 z, ⟨hp.2.2.2.1, fun hb => by linarith only [hb.2, hqeq ▸ hp.1, hrb.1]⟩, fun hbw => ?_,
        hfRaw_U2 z hz2U2⟩
      have hqz_le : ‖close3Q z‖ ≤ 7 / 16 := by
        by_contra hgt; push Not at hgt
        have hhi := close3RadRamp_eq_hi (r := r_p) (by linarith only [hgt] : 7 / 16 - 1 / 512 ≤ ‖close3Q z‖)
        linarith only [hbw.2, hqeq ▸ hp.1, hhi, hgt]
      rw [hveq]
      simp only [ramp4D, close3RadScale4D, euc4ToEuc2Prod_euc2ProdToEuc4, close3ChordInv_fst,
        close3ChordInv_snd, close3WidthRamp_eq_lo hqz_le, norm_smul, Real.norm_of_nonneg hρ'0.le]
      nlinarith only [hρ'0, hv2]
    · right
      exact ⟨z, ⟨hz3Full, fun hb => hz3Not ⟨hb.1, hb.2.trans (by linarith only [hrp_q])⟩⟩,
        fun hbw => (hz3Not ⟨hbw.1, hbw.2.trans (by norm_num)⟩).elim, hfRaw_U3 z hz3U3⟩
  refine ⟨{
    torusMap := fRaw
    torusOpenDom := Udom
    seamParam := close3SeamHomeo b_q
    htor_open := isOpen_bij_fderiv_contMDiffOn ((hU1_open.union hU2_open).union hU3_open) hfRaw_cd
    htor_dom := hModel_sub
    htor_cd := hfRaw_cd.mono (by exact fun _ h => h.1)
    htor_bij := fun _ h => h.2
    htor_inj := hInj
    hseam_glue := fun p => by
      have hu1 : ‖p.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
      have hc : fRaw (torusChordMap (euc2ProdToEuc4
            ((((2 - ‖p.1.1.1‖) / 4) * ‖p.1.1.1‖⁻¹) • tgReflX2D b_q p.1.1.1, p.1.2.1))) =
          F_start (euc2ProdToEuc4 (u_s + r_p • p.1.1.1, ρ' • p.1.2.1)) :=
        (hCollar p.1.1.1 p.1.2.1 (by linarith only [hu1]) hu1.le (mem_closedBall_zero_iff.mp p.1.2.2)).2.2
      have hqeq : (((2 - ‖p.1.1.1‖) / 4) * ‖p.1.1.1‖⁻¹) • tgReflX2D b_q p.1.1.1 =
          (1 / 4 : ℝ) • tgReflX2D b_q p.1.1.1 := by rw [hu1]; norm_num
      rw [hqeq] at hc
      have ht : torusThickMap (close3SeamHomeo b_q ⟨p.1.1.1, p.2⟩).1.1.1 (close3SeamHomeo b_q ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1 =
          torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D b_q p.1.1.1, p.1.2.1)) :=
        close3SeamHomeo_torusThickMap b_q ⟨p.1.1.1, p.2⟩ p.1.2.1
      exact hc.symm.trans (congrArg fRaw ht.symm)
    hseam_collar_eq := fun u v h1 h2 h3 =>
      let hc := hCollar u v h1 h2 h3; ⟨_, hc.1, hc.2.1, hc.2.2⟩
    hbasisA := fun p => by
      have hnot := torusBasisAMap_not_mem_close3ChordDom p
      have : fRaw (torusBasisAMap p) = T_sgn.torusMap (torusBasisAMap p) := by
        dsimp only [fRaw]; rw [ite_eq_right (fun h => hnot h.1), ite_eq_right (fun h => hnot h.1.1)]
      rw [this]; exact T_sgn.basisA_eq p
    hbasisB := fun p => by
      have hnot := torusBasisBMap_not_mem_close3ChordDom p
      have : fRaw (torusBasisBMap p) = T_sgn.torusMap (torusBasisBMap p) := by
        dsimp only [fRaw]; rw [ite_eq_right (fun h => hnot h.1), ite_eq_right (fun h => hnot h.1.1)]
      rw [this]; exact T_sgn.basisB_eq p
    himage_cases := himage_cases
    himage_subset := by
      rintro _ ⟨z, hz, rfl⟩
      rcases himage_cases z hz with ⟨_, _, _, p, hp, hpy, heq⟩ | ⟨w, hw, _, heq⟩
      · exact Or.inl ⟨p, ⟨hp, hpy⟩, heq.symm⟩
      · exact Or.inr ⟨w, hw, heq.symm⟩
    hneck_disj_start_near := fun z hz hcd hq_gt hq_le u_s' w_s hus1 hus2 hws heq => by
      have hv1 := close3_model_v_norm hz
      have hzU1 : z ∈ U1 := ⟨hcd, by linarith only [hq_gt], by linarith only [hq_le], by linarith only [hv1]⟩
      rw [hfRaw_U1 z hzU1] at heq
      have hun := close3UOfQ_norm b_q (close3Q z) (by linarith only [hq_gt]) (by linarith only [hq_le])
      have hball : euc2ProdToEuc4 (u_s', w_s) ∈ Metric.ball (0 : Euc4) r_H :=
        mem_ball_zero_iff.mpr (by linarith only [euc2ProdToEuc4_norm_le u_s' w_s, hus2, hws, hρ'rH, hrH0])
      rw [← hHs_eq u_s' w_s hball] at heq
      exact hStart_disj (close3UOfQ b_q (close3Q z)) (lam • torusThickInvV z) u_s' w_s
        (by rw [hun]; linarith only [hq_le]) (by rw [hun]; linarith only [hq_gt])
        (by rw [norm_smul, Real.norm_of_nonneg hlam0.le]; nlinarith only [hlam1, hv1, norm_nonneg (torusThickInvV z)])
        hus1 hus2 (hws.trans hρ'le) (hE_inj (hBox_sub (hU1_tube z hzU1).2) (hHs_sub _ hball) heq)
    hbdry_eq_start := fun z hz hcd hq14 => by
      have hvn := close3_model_v_norm hz
      set u := close3UOfQ b_q (close3Q z)
      have hun : ‖u‖ = 1 := by
        rw [close3UOfQ_norm b_q (close3Q z) (by linarith only [hq14]) (by linarith only [hq14]), hq14]; norm_num
      refine ⟨u, torusThickInvV z, hun, hvn, ?_⟩
      have hc := (hCollar u (torusThickInvV z) (by linarith only [hun]) hun.le hvn).2.2
      have hqeq : (((2 - ‖u‖) / 4) * ‖u‖⁻¹) • tgReflX2D b_q u = close3Q z := by
        rw [hun]
        dsimp only [u, close3UOfQ]
        rw [map_smul, map_smul, tgReflX2D_invol, smul_smul, hq14,
          show ((2 - 1) / 4 * (1 : ℝ)⁻¹) * ((2 - 4 * (1 / 4)) * (1 / 4)⁻¹) = 1 by norm_num,
          one_smul]
      rw [hqeq] at hc
      change fRaw (torusChordMap (close3ChordInv z)) = _ at hc
      rwa [torusChordMap_close3ChordInv hcd] at hc
  }⟩

end GluedParTorus


end SwarmV5

end Poincare4DModern.Core
