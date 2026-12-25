import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_A9_SeamAndTorusBridge4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Part (b) Module 1B — Outer Radial Stretch, Universal 4D Seam Gluing & Circle Diffeomorphism Collar Isotopy (`OAI_A9_SeamGluing4D`)

1. **1D Outer Radial Stretch (`outerRadialProf_A9`, `outerRadialMap4D_A9`)**:
   Smoothly transitions `collarLinMap Λ` (`1 + Λ * (r - 1)`) near `r = 1` back to `id` (`r`) for
   `r ≥ 1 + 3ε/4`, with `ContDiffOn ∞`, `InjOn`, and `Bijective (fderiv ...)`.
2. **Universal 4D `S¹ × D²` Seam Gluing (`exists_glued_4d_seam_A9`)**:
   Wraps `exists_smooth_collar_blend_4d` and `exists_open_diffeo_of_compact_injOn`
   (`SmoothGropeSurgeryAndKirby13_2`) to glue ANY two smooth 4D embeddings `F_in` (on `{‖u‖ ≤ 1, ‖v‖ ≤ 1}`)
   and `F_out` (on `{1 ≤ ‖u‖ ≤ r_hi, ‖v‖ ≤ 1}`) agreeing on `{‖u‖ = 1, ‖v‖ ≤ 1}` with disjoint
   open-inner vs closed-outer images.
3. **Circle Diffeomorphism Lift & Annulus Collar Isotopy (`exists_circle_diffeo_lift_A9`, `circleCollarIso_A9`)**:
   Given any `C^∞` bijective `f : unitCircle → unitCircle` with nowhere-vanishing angular derivative,
   proves its orientation sign, lifts `f` to `H : ℝ → ℝ` with `H(t + 1) = H(t) ± 1`, and for
   orientation-preserving `f` builds an explicit `C^∞` diffeomorphism of `{z : ℂ | z ≠ 0}` preserving
   `‖z‖`, equal to `id` for `7/4 ≤ ‖z‖` and `‖z‖ • f (radialDirection z)` for `‖z‖ ≤ 5/4`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Function Metric Topology Filter MeasureTheory intervalIntegral
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology Manifold ContDiff Real

/-! ## Section 1 — 1D Outer Radial Stretch & 4D Annulus Map -/

/-- Smooth radial stretch on `ℝ` equal to `1 + Λ * (r - 1)` for `r ≤ 1 + ε/4`
and equal to `r` for `r ≥ 1 + 3ε/4` (`0 < Λ ≤ 1`, `0 < ε`). -/
def outerRadialProf_A9 (Λ ε r : ℝ) : ℝ :=
  let φ := Real.smoothTransition (2 * ((r - 1) / ε) - 1 / 2)
  (1 - φ) * (1 + Λ * (r - 1)) + φ * r

lemma outerRadialProf_A9_contDiff (Λ ε : ℝ) : ContDiff ℝ ∞ (outerRadialProf_A9 Λ ε) := by
  unfold outerRadialProf_A9
  have hφ : ContDiff ℝ ∞ (fun r : ℝ => Real.smoothTransition (2 * ((r - 1) / ε) - 1 / 2)) :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul ((contDiff_id.sub contDiff_const).div_const ε)).sub contDiff_const)
  exact ((contDiff_const.sub hφ).mul
    (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))).add
    (hφ.mul contDiff_id)

lemma outerRadialProf_A9_eq_lin {Λ ε r : ℝ} (hε : 0 < ε) (hr : r ≤ 1 + ε / 4) :
    outerRadialProf_A9 Λ ε r = 1 + Λ * (r - 1) := by
  unfold outerRadialProf_A9
  have h : 2 * ((r - 1) / ε) - 1 / 2 ≤ 0 := by
    have : (r - 1) / ε ≤ 1 / 4 := (div_le_iff₀ hε).mpr (by linarith)
    linarith
  rw [Real.smoothTransition.zero_of_nonpos h]; ring

lemma outerRadialProf_A9_eq_id {Λ ε r : ℝ} (hε : 0 < ε) (hr : 1 + 3 * ε / 4 ≤ r) :
    outerRadialProf_A9 Λ ε r = r := by
  unfold outerRadialProf_A9
  have h : 1 ≤ 2 * ((r - 1) / ε) - 1 / 2 := by
    have : 3 / 4 ≤ (r - 1) / ε := (le_div_iff₀ hε).mpr (by linarith)
    linarith
  rw [Real.smoothTransition.one_of_one_le h]; ring

lemma outerRadialProf_A9_deriv_ge {Λ ε r : ℝ} (_hΛ0 : 0 < Λ) (hΛ1 : Λ ≤ 1) (hε : 0 < ε) (hr : 1 ≤ r) :
    ∃ d, HasDerivAt (outerRadialProf_A9 Λ ε) d r ∧ Λ ≤ d := by
  let u : ℝ → ℝ := fun t => 2 * ((t - 1) / ε) - 1 / 2
  have hu : HasDerivAt u (2 / ε) r := by
    have h1 := ((hasDerivAt_id' r).sub_const 1).div_const ε
    have h2 := (h1.const_mul 2).sub_const (1 / 2 : ℝ)
    exact h2.congr_deriv (by ring)
  have hst : HasDerivAt (fun t => Real.smoothTransition (u t))
      (deriv Real.smoothTransition (u r) * (2 / ε)) r :=
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) (u r)).hasDerivAt.comp r hu
  have h1m : HasDerivAt (fun t => 1 - Real.smoothTransition (u t))
      (-(deriv Real.smoothTransition (u r) * (2 / ε))) r := hst.const_sub (1 : ℝ)
  have hlin : HasDerivAt (fun t => 1 + Λ * (t - 1)) Λ r := by
    have h := ((hasDerivAt_id' r).sub_const 1).const_mul Λ
    exact ((hasDerivAt_const r (1 : ℝ)).add h).congr_deriv (by ring)
  have htot := (h1m.mul hlin).add (hst.mul (hasDerivAt_id' r))
  refine ⟨_, htot, ?_⟩
  have hst0 : 0 ≤ Real.smoothTransition (u r) := Real.smoothTransition.nonneg _
  have hst1 : Real.smoothTransition (u r) ≤ 1 := Real.smoothTransition.le_one _
  have hstd : 0 ≤ deriv Real.smoothTransition (u r) := Real.smoothTransition.monotone.deriv_nonneg
  have hterm : 0 ≤ deriv Real.smoothTransition (u r) * (2 / ε) * (r - (1 + Λ * (r - 1))) :=
    mul_nonneg (mul_nonneg hstd (div_pos (by norm_num) hε).le) (by nlinarith)
  nlinarith

lemma outerRadialProf_A9_deriv_pos_all {Λ ε r : ℝ} (hΛ0 : 0 < Λ) (hΛ1 : Λ ≤ 1) (hε : 0 < ε) :
    0 < deriv (outerRadialProf_A9 Λ ε) r := by
  by_cases h1 : 1 ≤ r
  · obtain ⟨d, hd, hge⟩ := outerRadialProf_A9_deriv_ge hΛ0 hΛ1 hε h1
    rw [hd.deriv]; linarith
  · push Not at h1
    have hev : outerRadialProf_A9 Λ ε =ᶠ[𝓝 r] fun t => 1 + Λ * (t - 1) := by
      filter_upwards [Iio_mem_nhds (show r < 1 + ε / 4 by linarith)] with t ht
      exact outerRadialProf_A9_eq_lin hε ht.le
    have hd : HasDerivAt (fun t => 1 + Λ * (t - 1)) Λ r := by
      have h := ((hasDerivAt_id' r).sub_const 1).const_mul Λ
      exact ((hasDerivAt_const r (1 : ℝ)).add h).congr_deriv (by ring)
    rw [hev.deriv_eq, hd.deriv]; exact hΛ0

lemma outerRadialProf_A9_deriv_one {Λ ε : ℝ} (hε : 0 < ε) :
    deriv (outerRadialProf_A9 Λ ε) 1 = Λ := by
  have hev : outerRadialProf_A9 Λ ε =ᶠ[𝓝 (1 : ℝ)] fun t => 1 + Λ * (t - 1) := by
    filter_upwards [Iio_mem_nhds (show (1 : ℝ) < 1 + ε / 4 by linarith)] with t ht
    exact outerRadialProf_A9_eq_lin hε ht.le
  have hd : HasDerivAt (fun t => 1 + Λ * (t - 1)) Λ 1 := by
    have h := ((hasDerivAt_id' (1 : ℝ)).sub_const 1).const_mul Λ
    exact ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).add h).congr_deriv (by ring)
  rw [hev.deriv_eq, hd.deriv]

lemma outerRadialProf_A9_strictMono {Λ ε : ℝ} (hΛ0 : 0 < Λ) (hΛ1 : Λ ≤ 1) (hε : 0 < ε) :
    StrictMono (outerRadialProf_A9 Λ ε) :=
  strictMono_of_deriv_pos fun _ => outerRadialProf_A9_deriv_pos_all hΛ0 hΛ1 hε

lemma outerRadialProf_A9_bounds {Λ ε r : ℝ} (hΛ0 : 0 < Λ) (hΛ1 : Λ ≤ 1) (_hε : 0 < ε) (hr : 1 ≤ r) :
    1 ≤ outerRadialProf_A9 Λ ε r ∧ outerRadialProf_A9 Λ ε r ≤ r := by
  have hst0 : 0 ≤ Real.smoothTransition (2 * ((r - 1) / ε) - 1 / 2) := Real.smoothTransition.nonneg _
  have hst1 : Real.smoothTransition (2 * ((r - 1) / ε) - 1 / 2) ≤ 1 := Real.smoothTransition.le_one _
  have h1 : 1 ≤ 1 + Λ * (r - 1) := by nlinarith
  have h2 : 1 + Λ * (r - 1) ≤ r := by nlinarith
  unfold outerRadialProf_A9; dsimp only
  constructor <;> nlinarith [hst0, hst1, h1, h2]

lemma outerRadialProf_A9_one {Λ ε : ℝ} (hε : 0 < ε) : outerRadialProf_A9 Λ ε 1 = 1 := by
  rw [outerRadialProf_A9_eq_lin hε (by linarith)]; ring

lemma outerRadialProf_A9_pos {Λ ε r : ℝ} (hΛ0 : 0 < Λ) (hΛ1 : Λ ≤ 1) (hε : 0 < ε) (hr : 1 / 2 ≤ r) :
    0 < outerRadialProf_A9 Λ ε r := by
  by_cases h1 : 1 ≤ r
  · linarith [(outerRadialProf_A9_bounds hΛ0 hΛ1 hε h1).1]
  · push Not at h1
    rw [outerRadialProf_A9_eq_lin hε (by linarith)]
    nlinarith

/-- 4D radial map `(u, v) ↦ ((outerRadialProf_A9 Λ ε ‖u‖ / ‖u‖) • u, v)`. -/
def outerRadialMap4D_A9 (Λ ε : ℝ) (z : Euc4) : Euc4 :=
  let u := (euc4ToEuc2Prod z).1
  euc2ProdToEuc4 ((outerRadialProf_A9 Λ ε ‖u‖ * ‖u‖⁻¹) • u, (euc4ToEuc2Prod z).2)

lemma outerRadialMap4D_A9_eq_collarLin {Λ ε : ℝ} (hε : 0 < ε) {z : Euc4}
    (hz : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε / 4) :
    outerRadialMap4D_A9 Λ ε z = collarLinMap Λ z := by
  unfold outerRadialMap4D_A9 collarLinMap; dsimp only
  rw [outerRadialProf_A9_eq_lin hε hz]
  congr 2; congr 1; ring

lemma outerRadialMap4D_A9_eq_id {Λ ε : ℝ} (hε : 0 < ε) {z : Euc4}
    (hz : 1 + 3 * ε / 4 ≤ ‖(euc4ToEuc2Prod z).1‖) :
    outerRadialMap4D_A9 Λ ε z = z := by
  have hpos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
  unfold outerRadialMap4D_A9; dsimp only
  rw [outerRadialProf_A9_eq_id hε hz, mul_inv_cancel₀ hpos.ne', one_smul,
    euc2ProdToEuc4_euc4ToEuc2Prod]

lemma outerRadialMap4D_A9_eq_self_on_unit {Λ ε : ℝ} (hε : 0 < ε) {z : Euc4}
    (hz : ‖(euc4ToEuc2Prod z).1‖ = 1) :
    outerRadialMap4D_A9 Λ ε z = z := by
  unfold outerRadialMap4D_A9; dsimp only
  rw [hz, outerRadialProf_A9_eq_lin hε (by linarith)]
  simp [euc2ProdToEuc4_euc4ToEuc2Prod]

lemma outerRadialMap4D_A9_norm_fst {Λ ε : ℝ} (hΛ0 : 0 < Λ) (hΛ1 : Λ ≤ 1) (hε : 0 < ε)
    {z : Euc4} (hz : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖) :
    ‖(euc4ToEuc2Prod (outerRadialMap4D_A9 Λ ε z)).1‖ = outerRadialProf_A9 Λ ε ‖(euc4ToEuc2Prod z).1‖ := by
  have hpos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
  have hpp : 0 < outerRadialProf_A9 Λ ε ‖(euc4ToEuc2Prod z).1‖ := outerRadialProf_A9_pos hΛ0 hΛ1 hε hz
  simp only [outerRadialMap4D_A9, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
    abs_mul, abs_inv, abs_of_pos hpp, abs_of_pos hpos, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]

lemma outerRadialMap4D_A9_snd (Λ ε : ℝ) (z : Euc4) :
    (euc4ToEuc2Prod (outerRadialMap4D_A9 Λ ε z)).2 = (euc4ToEuc2Prod z).2 := by
  simp [outerRadialMap4D_A9, euc4ToEuc2Prod_euc2ProdToEuc4]

lemma outerRadialMap4D_A9_contDiffOn (Λ ε : ℝ) :
    ContDiffOn ℝ ∞ (outerRadialMap4D_A9 Λ ε) {z : Euc4 | 0 < ‖(euc4ToEuc2Prod z).1‖} := by
  intro z hz
  have hne : (euc4ToEuc2Prod z).1 ≠ 0 := norm_ne_zero_iff.mp hz.ne'
  have hn : ContDiffAt ℝ ∞ (fun x : Euc4 => ‖(euc4ToEuc2Prod x).1‖) z :=
    (contDiffAt_norm ℝ hne).comp z euc4FstCLM.contDiff.contDiffAt
  have hp : ContDiffAt ℝ ∞ (fun x : Euc4 => outerRadialProf_A9 Λ ε ‖(euc4ToEuc2Prod x).1‖) z :=
    (outerRadialProf_A9_contDiff Λ ε).contDiffAt.comp z hn
  have hinv : ContDiffAt ℝ ∞ (fun x : Euc4 => ‖(euc4ToEuc2Prod x).1‖⁻¹) z := hn.inv hz.ne'
  exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z
    (((hp.mul hinv).smul euc4FstCLM.contDiff.contDiffAt).prodMk
      euc4SndCLM.contDiff.contDiffAt)).contDiffWithinAt

lemma outerRadialMap4D_A9_injOn {Λ ε : ℝ} (hΛ0 : 0 < Λ) (hΛ1 : Λ ≤ 1) (hε : 0 < ε) :
    InjOn (outerRadialMap4D_A9 Λ ε) {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖} := by
  intro x hx y hy hEq
  have hnr : outerRadialProf_A9 Λ ε ‖(euc4ToEuc2Prod x).1‖ =
      outerRadialProf_A9 Λ ε ‖(euc4ToEuc2Prod y).1‖ := by
    rw [← outerRadialMap4D_A9_norm_fst hΛ0 hΛ1 hε hx,
      ← outerRadialMap4D_A9_norm_fst hΛ0 hΛ1 hε hy, hEq]
  have hn : ‖(euc4ToEuc2Prod x).1‖ = ‖(euc4ToEuc2Prod y).1‖ :=
    (outerRadialProf_A9_strictMono hΛ0 hΛ1 hε).injective hnr
  have hprodeq := congrArg euc4ToEuc2Prod hEq
  simp only [outerRadialMap4D_A9, euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at hprodeq
  obtain ⟨h1, h2⟩ := hprodeq
  rw [← hn] at h1
  have hc_pos : 0 < outerRadialProf_A9 Λ ε ‖(euc4ToEuc2Prod x).1‖ * ‖(euc4ToEuc2Prod x).1‖⁻¹ :=
    mul_pos (outerRadialProf_A9_pos hΛ0 hΛ1 hε hx) (inv_pos.mpr (by linarith [show (1 / 2 : ℝ) ≤ ‖(euc4ToEuc2Prod x).1‖ from hx]))
  have hu : (euc4ToEuc2Prod x).1 = (euc4ToEuc2Prod y).1 := smul_right_injective Euc2 hc_pos.ne' h1
  exact euc4HomeoEuc2Prod.injective (Prod.ext hu h2)

lemma outerRadialMap4D_A9_fderiv_rad {Λ ε : ℝ} (_hΛ0 : 0 < Λ) (_hΛ1 : Λ ≤ 1) (_hε : 0 < ε)
    {z : Euc4} (hz : 1 / 2 < ‖(euc4ToEuc2Prod z).1‖) :
    fderiv ℝ (outerRadialMap4D_A9 Λ ε) z (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)) =
      euc2ProdToEuc4 ((deriv (outerRadialProf_A9 Λ ε) ‖(euc4ToEuc2Prod z).1‖) • (euc4ToEuc2Prod z).1, 0) := by
  let ρ := outerRadialProf_A9 Λ ε
  let u := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  have hu_pos : 0 < ‖u‖ := by linarith
  have hopen : IsOpen {x : Euc4 | 0 < ‖(euc4ToEuc2Prod x).1‖} :=
    isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
  have hF_diff : DifferentiableAt ℝ (outerRadialMap4D_A9 Λ ε) z :=
    ((outerRadialMap4D_A9_contDiffOn Λ ε).contDiffAt (hopen.mem_nhds hu_pos)).differentiableAt (by simp)
  let γ : ℝ → Euc4 := fun t => euc2ProdToEuc4 ((1 + t) • u, v)
  have hγ0 : γ 0 = z := by simp [γ, u, v, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hγd : HasDerivAt γ (euc2ProdToEuc4 (u, 0)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (1 + t) • u) u 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_add (1 : ℝ)).smul_const u
    exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0 (h1.prodMk (hasDerivAt_const (0 : ℝ) v))
  have hcomp_ev : (outerRadialMap4D_A9 Λ ε ∘ γ) =ᶠ[𝓝 (0 : ℝ)]
      fun t => euc2ProdToEuc4 ((ρ ((1 + t) * ‖u‖) * ‖u‖⁻¹) • u, v) := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
    have h1t : 0 < 1 + t := by linarith [show (-1 : ℝ) < t from ht]
    change outerRadialMap4D_A9 Λ ε (euc2ProdToEuc4 ((1 + t) • u, v)) = _
    unfold outerRadialMap4D_A9; dsimp only
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos h1t]
    congr 1; apply Prod.ext
    · change (ρ ((1 + t) * ‖u‖) * ((1 + t) * ‖u‖)⁻¹) • ((1 + t) • u) = _
      rw [smul_smul]; congr 1; field_simp [h1t.ne', hu_pos.ne']
    · rfl
  have hrhs : HasDerivAt (fun t : ℝ => euc2ProdToEuc4 ((ρ ((1 + t) * ‖u‖) * ‖u‖⁻¹) • u, v))
      (euc2ProdToEuc4 ((deriv ρ ‖u‖) • u, 0)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => (1 + t) * ‖u‖) ‖u‖ 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_add (1 : ℝ)).mul_const ‖u‖
    have hρd : HasDerivAt ρ (deriv ρ ‖u‖) ((1 + 0) * ‖u‖) := by
      rw [add_zero, one_mul]
      exact ((outerRadialProf_A9_contDiff Λ ε).differentiable (by decide) ‖u‖).hasDerivAt
    have h1 : HasDerivAt (fun t : ℝ => ρ ((1 + t) * ‖u‖) * ‖u‖⁻¹) (deriv ρ ‖u‖) 0 := by
      have hc := (hρd.comp 0 hlin).mul_const ‖u‖⁻¹
      exact hc.congr_deriv (by field_simp [hu_pos.ne'])
    exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0
      ((h1.smul_const u).prodMk (hasDerivAt_const (0 : ℝ) v))
  have hF0 : HasFDerivAt (outerRadialMap4D_A9 Λ ε) (fderiv ℝ (outerRadialMap4D_A9 Λ ε) z) (γ 0) := by
    rw [hγ0]; exact hF_diff.hasFDerivAt
  exact (hF0.comp_hasDerivAt 0 hγd).unique (hrhs.congr_of_eventuallyEq hcomp_ev)

lemma outerRadialMap4D_A9_bijective_fderiv {Λ ε : ℝ} (hΛ0 : 0 < Λ) (hΛ1 : Λ ≤ 1) (hε : 0 < ε)
    {z : Euc4} (hz : 1 / 2 < ‖(euc4ToEuc2Prod z).1‖) :
    Function.Bijective (fderiv ℝ (outerRadialMap4D_A9 Λ ε) z) := by
  let ρ := outerRadialProf_A9 Λ ε
  let u := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  have hu_pos : 0 < ‖u‖ := by linarith
  have hρ_pos : 0 < ρ ‖u‖ := outerRadialProf_A9_pos hΛ0 hΛ1 hε hz.le
  have hρ'_pos : 0 < deriv ρ ‖u‖ := outerRadialProf_A9_deriv_pos_all hΛ0 hΛ1 hε
  have hopen : IsOpen {x : Euc4 | 0 < ‖(euc4ToEuc2Prod x).1‖} :=
    isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
  have hF_diff : DifferentiableAt ℝ (outerRadialMap4D_A9 Λ ε) z :=
    ((outerRadialMap4D_A9_contDiffOn Λ ε).contDiffAt (hopen.mem_nhds hu_pos)).differentiableAt (by simp)
  have hrad := outerRadialMap4D_A9_fderiv_rad hΛ0 hΛ1 hε hz
  let Ju : Euc2 := WithLp.toLp 2 ![-u 1, u 0]
  have htang : fderiv ℝ (outerRadialMap4D_A9 Λ ε) z (euc2ProdToEuc4 (Ju, 0)) =
      euc2ProdToEuc4 ((ρ ‖u‖ * ‖u‖⁻¹) • Ju, 0) := by
    let γ : ℝ → Euc4 := fun t => euc2ProdToEuc4 (rotAngle2D t u, v)
    have hγ0 : γ 0 = z := by simp [γ, rotAngle2D_zero, u, v, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hrot : HasDerivAt (fun t : ℝ => rotAngle2D t u) Ju 0 := by
      have hpi : HasDerivAt (fun t : ℝ => ![Real.cos t * u 0 - Real.sin t * u 1,
          Real.sin t * u 0 + Real.cos t * u 1]) ![-u 1, u 0] 0 := by
        rw [hasDerivAt_pi]
        intro i; fin_cases i
        · exact (((Real.hasDerivAt_cos 0).mul_const (u 0)).sub ((Real.hasDerivAt_sin 0).mul_const (u 1))).congr_deriv (by simp)
        · exact (((Real.hasDerivAt_sin 0).mul_const (u 0)).add ((Real.hasDerivAt_cos 0).mul_const (u 1))).congr_deriv (by simp)
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt 0 hpi
    have hγd : HasDerivAt γ (euc2ProdToEuc4 (Ju, 0)) 0 :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0 (hrot.prodMk (hasDerivAt_const (0 : ℝ) v))
    have hcomp_eq : outerRadialMap4D_A9 Λ ε ∘ γ =
        fun t => euc2ProdToEuc4 ((ρ ‖u‖ * ‖u‖⁻¹) • rotAngle2D t u, v) := by
      funext t
      change outerRadialMap4D_A9 Λ ε (euc2ProdToEuc4 (rotAngle2D t u, v)) = _
      unfold outerRadialMap4D_A9; dsimp only
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_rotAngle2D]
    have hrhs : HasDerivAt (fun t : ℝ => euc2ProdToEuc4 ((ρ ‖u‖ * ‖u‖⁻¹) • rotAngle2D t u, v))
        (euc2ProdToEuc4 ((ρ ‖u‖ * ‖u‖⁻¹) • Ju, 0)) 0 :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0
        ((hrot.const_smul (ρ ‖u‖ * ‖u‖⁻¹)).prodMk (hasDerivAt_const (0 : ℝ) v))
    have hF0 : HasFDerivAt (outerRadialMap4D_A9 Λ ε) (fderiv ℝ (outerRadialMap4D_A9 Λ ε) z) (γ 0) := by
      rw [hγ0]; exact hF_diff.hasFDerivAt
    exact (hF0.comp_hasDerivAt 0 hγd).unique (hcomp_eq.symm ▸ hrhs)
  have hnorm : ∀ wv : Euc2, fderiv ℝ (outerRadialMap4D_A9 Λ ε) z (euc2ProdToEuc4 (0, wv)) =
      euc2ProdToEuc4 (0, wv) := fun wv => by
    let γ : ℝ → Euc4 := fun t => euc2ProdToEuc4 (u, v + t • wv)
    have hγ0 : γ 0 = z := by simp [γ, u, v, euc2ProdToEuc4_euc4ToEuc2Prod]
    have h2 : HasDerivAt (fun t : ℝ => v + t • wv) wv 0 := by
      have h := (hasDerivAt_id' (0 : ℝ)).smul_const wv
      simpa using h.const_add v
    have hγd : HasDerivAt γ (euc2ProdToEuc4 (0, wv)) 0 :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const (0 : ℝ) u).prodMk h2)
    have hcomp_eq : outerRadialMap4D_A9 Λ ε ∘ γ =
        fun t => euc2ProdToEuc4 ((ρ ‖u‖ * ‖u‖⁻¹) • u, v + t • wv) := by
      funext t; change outerRadialMap4D_A9 Λ ε (euc2ProdToEuc4 (u, v + t • wv)) = _
      unfold outerRadialMap4D_A9; dsimp only; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hrhs : HasDerivAt (fun t : ℝ => euc2ProdToEuc4 ((ρ ‖u‖ * ‖u‖⁻¹) • u, v + t • wv))
        (euc2ProdToEuc4 (0, wv)) 0 :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const (0 : ℝ) _).prodMk h2)
    have hF0 : HasFDerivAt (outerRadialMap4D_A9 Λ ε) (fderiv ℝ (outerRadialMap4D_A9 Λ ε) z) (γ 0) := by
      rw [hγ0]; exact hF_diff.hasFDerivAt
    exact (hF0.comp_hasDerivAt 0 hγd).unique (hcomp_eq.symm ▸ hrhs)
  have hinj : Function.Injective (fderiv ℝ (outerRadialMap4D_A9 Λ ε) z) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    let wu := (euc4ToEuc2Prod w).1
    let wv := (euc4ToEuc2Prod w).2
    have hu2 : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = ‖u‖ ^ 2 := by simpa using (euc2_norm_sq_expand u).symm
    let a : ℝ := (wu.ofLp 0 * u.ofLp 0 + wu.ofLp 1 * u.ofLp 1) / ‖u‖ ^ 2
    let b : ℝ := (wu.ofLp 1 * u.ofLp 0 - wu.ofLp 0 * u.ofLp 1) / ‖u‖ ^ 2
    have hwu : wu = a • u + b • Ju := by
      ext i; fin_cases i
      · change wu.ofLp 0 = a * u.ofLp 0 + b * (-u.ofLp 1)
        dsimp only [a, b]; field_simp [hu_pos.ne']; rw [← hu2]; ring
      · change wu.ofLp 1 = a * u.ofLp 1 + b * u.ofLp 0
        dsimp only [a, b]; field_simp [hu_pos.ne']; rw [← hu2]; ring
    have hw_split : w = a • euc2ProdToEuc4 (u, 0) + b • euc2ProdToEuc4 (Ju, 0) + euc2ProdToEuc4 (0, wv) := by
      apply euc4HomeoEuc2Prod.injective
      change euc4ToEuc2Prod w = euc4ToEuc2Prod (a • euc2ProdToEuc4 (u, 0) + b • euc2ProdToEuc4 (Ju, 0) + euc2ProdToEuc4 (0, wv))
      have hlin : euc4ToEuc2Prod (a • euc2ProdToEuc4 (u, 0) + b • euc2ProdToEuc4 (Ju, 0) + euc2ProdToEuc4 (0, wv)) =
          (a • u + b • Ju, wv) := by
        apply Prod.ext <;> (ext i; fin_cases i <;> simp [euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2, mkEuc4])
      rw [hlin]
      exact Prod.ext hwu rfl
    rw [hw_split, map_add, map_add, map_smul, map_smul, hrad, htang, hnorm] at hw
    have hp := congrArg euc4ToEuc2Prod hw
    have hlin2 : euc4ToEuc2Prod (a • euc2ProdToEuc4 (deriv ρ ‖u‖ • u, 0) +
        b • euc2ProdToEuc4 ((ρ ‖u‖ * ‖u‖⁻¹) • Ju, 0) + euc2ProdToEuc4 (0, wv)) =
        ((a * deriv ρ ‖u‖) • u + (b * (ρ ‖u‖ * ‖u‖⁻¹)) • Ju, wv) := by
      apply Prod.ext <;> (ext i; fin_cases i <;>
        (simp [euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2, mkEuc4]; try ring))
    have hzero : euc4ToEuc2Prod 0 = (0, 0) := by
      apply Prod.ext <;> (ext i; fin_cases i <;> rfl)
    rw [hlin2, hzero, Prod.mk.injEq] at hp
    obtain ⟨hp1, hvw0⟩ := hp
    have hdot_u : (a * deriv ρ ‖u‖) * ‖u‖ ^ 2 = 0 := by
      have h0 := congrArg (fun x : Euc2 => x.ofLp 0 * u.ofLp 0 + x.ofLp 1 * u.ofLp 1) hp1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, Ju,
        Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero] at h0
      rw [← hu2]; linarith
    have hdot_J : (b * (ρ ‖u‖ * ‖u‖⁻¹)) * ‖u‖ ^ 2 = 0 := by
      have h0 := congrArg (fun x : Euc2 => x.ofLp 1 * u.ofLp 0 - x.ofLp 0 * u.ofLp 1) hp1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, Ju,
        Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, sub_zero] at h0
      rw [← hu2]; linarith
    have ha0 : a = 0 := by
      have h1 := mul_eq_zero.mp hdot_u |>.resolve_right (pow_ne_zero 2 hu_pos.ne')
      exact (mul_eq_zero.mp h1).resolve_right hρ'_pos.ne'
    have hb0 : b = 0 := by
      have h1 := mul_eq_zero.mp hdot_J |>.resolve_right (pow_ne_zero 2 hu_pos.ne')
      exact (mul_eq_zero.mp h1).resolve_right (mul_pos hρ_pos (inv_pos.mpr hu_pos)).ne'
    rw [hw_split, ha0, hb0, hvw0]; ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-! ## Section 2 — Universal 4D `S¹ × D²` Seam-Gluing Theorem -/

/-- Second-order Taylor remainder estimate along a segment in `U ⊆ Euc4`. -/
private lemma taylor_remainder_bound_A9
    {U : Set Euc4} {G : Euc4 → Euc4} {z₀ z : Euc4} {M₂ : ℝ}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (hM2 : 0 ≤ M₂)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, z₀ + t • (z - z₀) ∈ U)
    (hH2 : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ (fderiv ℝ G) (z₀ + t • (z - z₀))‖ ≤ M₂) :
    ‖G z - (G z₀ + fderiv ℝ G z₀ (z - z₀))‖ ≤ M₂ * ‖z - z₀‖ ^ 2 := by
  let w := z - z₀
  let φ : ℝ → Euc4 := fun t => G (z₀ + t • w) - (G z₀ + t • fderiv ℝ G z₀ w)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = G z - (G z₀ + fderiv ℝ G z₀ w) := by simp [φ, w]
  have hcd1 : ContDiffOn ℝ (1 : WithTop ℕ∞) (fderiv ℝ G) U := hG.fderiv_of_isOpen hU (by simp)
  have hfd_diff : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ G (z₀ + t • w) - fderiv ℝ G z₀‖ ≤ M₂ * ‖w‖ := fun t ht => by
    let ψ : ℝ → (Euc4 →L[ℝ] Euc4) := fun s => fderiv ℝ G (z₀ + s • w)
    have hψd : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt ψ (fderiv ℝ (fderiv ℝ G) (z₀ + s • w) w) s := fun s hs => by
      have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
      have hd1 : HasDerivAt (fun r : ℝ => z₀ + r • w) w s := by
        simpa using ((hasDerivAt_id' s).smul_const w).const_add z₀
      have hd2 := ((hcd1.contDiffAt (hU.mem_nhds (hseg s hs1))).differentiableAt (by simp)).hasFDerivAt
      exact hd2.comp_hasDerivAt s hd1
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := ψ) (f' := fun s => fderiv ℝ (fderiv ℝ G) (z₀ + s • w) w)
      (s := Icc 0 t) (C := M₂ * ‖w‖)
      (fun s hs => (hψd s hs).hasDerivWithinAt)
      (fun s hs => (ContinuousLinearMap.le_opNorm _ w).trans
        (mul_le_mul_of_nonneg_right (hH2 s ⟨hs.1, hs.2.trans ht.2⟩) (norm_nonneg w)))
      (convex_Icc 0 t) (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
    simp only [ψ, zero_smul, add_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] at hm
    exact hm.trans (mul_le_of_le_one_right (mul_nonneg hM2 (norm_nonneg w)) ht.2)
  have hφd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ ((fderiv ℝ G (z₀ + t • w) - fderiv ℝ G z₀) w) t := fun t ht => by
    have hd1 : HasDerivAt (fun r : ℝ => z₀ + r • w) w t := by
      simpa using ((hasDerivAt_id' t).smul_const w).const_add z₀
    have hd2 : HasDerivAt (fun r : ℝ => G (z₀ + r • w)) (fderiv ℝ G (z₀ + t • w) w) t :=
      ((hG.contDiffAt (hU.mem_nhds (hseg t ht))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hd1
    have hd3 : HasDerivAt (fun r : ℝ => G z₀ + r • fderiv ℝ G z₀ w) (fderiv ℝ G z₀ w) t := by
      simpa using ((hasDerivAt_id' t).smul_const (fderiv ℝ G z₀ w)).const_add (G z₀)
    exact hd2.sub hd3
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := φ) (f' := fun t => (fderiv ℝ G (z₀ + t • w) - fderiv ℝ G z₀) w)
    (s := Icc 0 1) (C := M₂ * ‖w‖ ^ 2)
    (fun t ht => (hφd t ht).hasDerivWithinAt)
    (fun t ht => (ContinuousLinearMap.le_opNorm _ w).trans
      ((mul_le_mul_of_nonneg_right (hfd_diff t ht) (norm_nonneg w)).trans (le_of_eq (by ring))))
    (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [hφ1, hφ0, sub_zero, sub_zero, norm_one, mul_one] at hm
  exact hm

/-- First-order Lipschitz estimate along a segment in `U ⊆ Euc4`. -/
private lemma lipschitz_segment_bound_A9
    {U : Set Euc4} {G : Euc4 → Euc4} {z₀ z : Euc4} {M₁ : ℝ}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, z₀ + t • (z - z₀) ∈ U)
    (hH1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ G (z₀ + t • (z - z₀))‖ ≤ M₁) :
    ‖G z - G z₀‖ ≤ M₁ * ‖z - z₀‖ := by
  let w := z - z₀
  let φ : ℝ → Euc4 := fun t => G (z₀ + t • w)
  have hφd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (fderiv ℝ G (z₀ + t • w) w) t := fun t ht => by
    have hd1 : HasDerivAt (fun r : ℝ => z₀ + r • w) w t := by
      simpa using ((hasDerivAt_id' t).smul_const w).const_add z₀
    exact ((hG.contDiffAt (hU.mem_nhds (hseg t ht))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hd1
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := φ) (f' := fun t => fderiv ℝ G (z₀ + t • w) w)
    (s := Icc 0 1) (C := M₁ * ‖w‖)
    (fun t ht => (hφd t ht).hasDerivWithinAt)
    (fun t ht => (ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right (hH1 t ht) (norm_nonneg w)))
    (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [φ, w] using hm

/-- Inner product of `x : Euc4` with `(u, 0)` reduces to the 2D inner product with `x.1`. -/
private lemma inner_euc4_er_A9 (x : Euc4) (u : Euc2) :
    inner ℝ x (euc2ProdToEuc4 (u, 0)) = inner ℝ (euc4ToEuc2Prod x).1 u := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_four, Fin.sum_univ_two, euc2ProdToEuc4, euc4ToEuc2Prod,
    mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3,
    mkEuc2_apply_0, mkEuc2_apply_1, PiLp.zero_apply]
  ring

set_option maxHeartbeats 800000 in
/-- Isolated Taylor/radial estimate for `S (collarBlendMap Λ δ T y)` on `A = {1 - δ ≤ ‖y.1‖ ≤ 1, ‖y.2‖ ≤ 1}`
(kept in a compact local context to avoid `nlinarith` heartbeat overhead). -/
private lemma seam_blend_S_est_A9
    {U_T U_S B_r : Set Euc4} {T S : Euc4 → Euc4}
    {r₀ M1T M2T M1S M2S C_tot δ Λ : ℝ}
    (hUT_open : IsOpen U_T) (hUS_open : IsOpen U_S)
    (hBr_sub : B_r ⊆ U_T ∩ U_S)
    (hBr_def : B_r = {z : Euc4 | Metric.infDist z {q | ‖(euc4ToEuc2Prod q).1‖ = 1 ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1} ≤ r₀})
    (hT_cd : ContDiffOn ℝ ∞ T U_T) (hS_cd : ContDiffOn ℝ ∞ S U_S)
    (hT_id : ∀ z, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → T z = z)
    (hS_id : ∀ z, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → S z = z)
    (hS_rad_bounds : ∀ z, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      let er := euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)
      fderiv ℝ S z (fderiv ℝ T z er) = er ∧
      1 / M1T ≤ inner ℝ (fderiv ℝ S z er) er ∧
      inner ℝ (fderiv ℝ S z er) er ≤ 1 / 2)
    (hM1T : 1 ≤ M1T) (hM2T : 1 ≤ M2T) (hM1S : 1 ≤ M1S) (hM2S : 1 ≤ M2S)
    (hCtot : C_tot = M2S * (M1T + 2) ^ 2 + M1S * M2T + 1)
    (hM1T_bd : ∀ z ∈ B_r, ‖fderiv ℝ T z‖ ≤ M1T)
    (hM2T_bd : ∀ z ∈ B_r, ‖fderiv ℝ (fderiv ℝ T) z‖ ≤ M2T)
    (hM1S_bd : ∀ z ∈ B_r, ‖fderiv ℝ S z‖ ≤ M1S)
    (hM2S_bd : ∀ z ∈ B_r, ‖fderiv ℝ (fderiv ℝ S) z‖ ≤ M2S)
    (hr₀_pos : 0 < r₀) (hδ_pos : 0 < δ) (hδ_le8 : δ ≤ 1 / 8)
    (hΛ_pos : 0 < Λ) (hΛ_le : Λ ≤ 1 / 2)
    (hδ_r0 : (M1T + 2) * δ ≤ r₀ / 4)
    (hδ_Ctot : C_tot * δ ≤ 1 / 8)
    (hδ_S : M1S * (M1T + 2) * δ ≤ 1 / 8)
    (hδ_quad : M1T * (2 * M2S + M1S ^ 2 + 1) * (M1T + 2) * δ ≤ 1 / 16)
    {y : Euc4} (hy1 : 1 - δ ≤ ‖(euc4ToEuc2Prod y).1‖) (hy2 : ‖(euc4ToEuc2Prod y).1‖ ≤ 1)
    (hyv : ‖(euc4ToEuc2Prod y).2‖ ≤ 1)
    (hTb_lt1 : ‖(euc4ToEuc2Prod y).1‖ < 1 → ‖(euc4ToEuc2Prod (collarBlendMap Λ δ T y)).1‖ < 1) :
    (1 - 3 * δ / 4 ≤ ‖(euc4ToEuc2Prod y).1‖ → 1 - δ < ‖(euc4ToEuc2Prod (S (collarBlendMap Λ δ T y))).1‖) ∧
    (‖(euc4ToEuc2Prod y).1‖ < 1 → (euc4ToEuc2Prod y).2 = 0 →
      ‖(euc4ToEuc2Prod (S (collarBlendMap Λ δ T y))).1‖ < 1 ∧
      ‖(euc4ToEuc2Prod (S (collarBlendMap Λ δ T y))).2‖ ≤ 1) := by
  let K_seam : Set Euc4 := {q | ‖(euc4ToEuc2Prod q).1‖ = 1 ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1}
  have hnorm4_sq : ∀ z : Euc4, ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := fun z => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, euc2_norm_sq_expand, euc2_norm_sq_expand]
    simp [euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs]; ring
  have hyu_pos : 0 < ‖(euc4ToEuc2Prod y).1‖ := by linarith
  let u₀ : Euc2 := ‖(euc4ToEuc2Prod y).1‖⁻¹ • (euc4ToEuc2Prod y).1
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hyu_pos, inv_mul_cancel₀ hyu_pos.ne']
  let v₀ : Euc2 := (euc4ToEuc2Prod y).2
  let z₀ : Euc4 := euc2ProdToEuc4 (u₀, v₀)
  have hz₀_seam : z₀ ∈ K_seam := ⟨by simp [z₀, euc4ToEuc2Prod_euc2ProdToEuc4, hu₀],
    by simpa [z₀, euc4ToEuc2Prod_euc2ProdToEuc4] using hyv⟩
  have hz₀_Br : z₀ ∈ B_r := by
    rw [hBr_def]; show Metric.infDist z₀ K_seam ≤ r₀
    rw [Metric.infDist_zero_of_mem hz₀_seam]; exact hr₀_pos.le
  let er : Euc4 := euc2ProdToEuc4 (u₀, 0)
  have her_norm : ‖er‖ = 1 := by
    have : ‖er‖ ^ 2 = 1 := by rw [hnorm4_sq]; simp [er, euc4ToEuc2Prod_euc2ProdToEuc4, hu₀]
    nlinarith [norm_nonneg er]
  let t : ℝ := 1 - ‖(euc4ToEuc2Prod y).1‖
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have htδ : t ≤ δ := by dsimp [t]; linarith
  have hy_sub : y - z₀ = (-t) • er := by
    apply euc4HomeoEuc2Prod.injective
    have h1 : euc4ToEuc2Prod (y - z₀) = ((euc4ToEuc2Prod y).1 - u₀, 0) := by
      apply Prod.ext <;> (ext i; fin_cases i <;> simp [z₀, v₀, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2, mkEuc4])
    have h2 : euc4ToEuc2Prod ((-t) • er) = ((-t) • u₀, 0) := by
      apply Prod.ext <;> (ext i; fin_cases i <;> simp [er, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2, mkEuc4])
    change euc4ToEuc2Prod (y - z₀) = euc4ToEuc2Prod ((-t) • er)
    rw [h1, h2]; apply Prod.ext
    · dsimp only [u₀, t]; rw [neg_sub, sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hyu_pos.ne', one_smul]
    · rfl
  have hy_dist : ‖y - z₀‖ = t := by
    rw [hy_sub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht0, her_norm, mul_one]
  have hseg_y : ∀ s ∈ Icc (0 : ℝ) 1, z₀ + s • (y - z₀) ∈ B_r := fun s hs => by
    rw [hBr_def]; show Metric.infDist (z₀ + s • (y - z₀)) K_seam ≤ r₀
    have hinf := Metric.infDist_le_dist_of_mem (x := z₀ + s • (y - z₀)) hz₀_seam
    have hd : dist (z₀ + s • (y - z₀)) z₀ ≤ r₀ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, hy_dist]
      nlinarith [hδ_r0, hM1T, hs.2, htδ, hr₀_pos]
    exact hinf.trans hd
  have hT_lip : ‖T y - z₀‖ ≤ M1T * t := by
    have h := lipschitz_segment_bound_A9 hUT_open hT_cd
      (fun s hs => (hBr_sub (hseg_y s hs)).1) (fun s hs => hM1T_bd _ (hseg_y s hs))
    rwa [hT_id z₀ hz₀_seam.1 hz₀_seam.2, hy_dist] at h
  have hT_tay : ‖T y - (z₀ + fderiv ℝ T z₀ (y - z₀))‖ ≤ M2T * t ^ 2 := by
    have h := taylor_remainder_bound_A9 hUT_open hT_cd (by linarith)
      (fun s hs => (hBr_sub (hseg_y s hs)).1) (fun s hs => hM2T_bd _ (hseg_y s hs))
    rwa [hT_id z₀ hz₀_seam.1 hz₀_seam.2, hy_dist] at h
  have hL_eq : collarLinMap Λ y = z₀ - (Λ * t) • er := by
    apply euc4HomeoEuc2Prod.injective
    change euc4ToEuc2Prod (collarLinMap Λ y) = euc4ToEuc2Prod (z₀ - (Λ * t) • er)
    have h2 : euc4ToEuc2Prod (z₀ - (Λ * t) • er) = ((1 - Λ * t) • u₀, v₀) := by
      apply Prod.ext <;> (ext i; fin_cases i <;>
        (simp [z₀, er, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2, mkEuc4]; try ring))
    rw [h2]; unfold collarLinMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    apply Prod.ext
    · dsimp only [u₀, t]; rw [smul_smul]
    · rfl
  let w := collarBlendMap Λ δ T y
  let φ := collarCut δ y
  have hφ0 : 0 ≤ φ := Real.smoothTransition.nonneg _
  have hφ1 : φ ≤ 1 := Real.smoothTransition.le_one _
  have hw_sub : w - z₀ = φ • (T y - z₀) + (1 - φ) • (collarLinMap Λ y - z₀) := by
    dsimp only [w, φ, collarBlendMap]; rw [smul_sub, smul_sub]; module
  have hw_dist : ‖w - z₀‖ ≤ (M1T + 2) * t := by
    rw [hw_sub]
    have hL_d : ‖collarLinMap Λ y - z₀‖ ≤ t := by
      rw [hL_eq, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hΛ_pos.le ht0), her_norm, mul_one]; nlinarith [hΛ_le]
    calc ‖φ • (T y - z₀) + (1 - φ) • (collarLinMap Λ y - z₀)‖
        ≤ ‖φ • (T y - z₀)‖ + ‖(1 - φ) • (collarLinMap Λ y - z₀)‖ := norm_add_le _ _
      _ = φ * ‖T y - z₀‖ + (1 - φ) * ‖collarLinMap Λ y - z₀‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg hφ0, abs_of_nonneg (by linarith)]
      _ ≤ φ * (M1T * t) + (1 - φ) * t :=
          add_le_add (mul_le_mul_of_nonneg_left hT_lip hφ0) (mul_le_mul_of_nonneg_left hL_d (by linarith))
      _ ≤ (M1T + 2) * t := by
          have h1 : φ * (M1T * t) ≤ M1T * t := mul_le_of_le_one_left (by positivity) hφ1
          have h2 : (1 - φ) * t ≤ t := mul_le_of_le_one_left ht0 (by linarith)
          linarith
  have hseg_w : ∀ s ∈ Icc (0 : ℝ) 1, z₀ + s • (w - z₀) ∈ B_r := fun s hs => by
    rw [hBr_def]; show Metric.infDist (z₀ + s • (w - z₀)) K_seam ≤ r₀
    have hinf := Metric.infDist_le_dist_of_mem (x := z₀ + s • (w - z₀)) hz₀_seam
    have hd : dist (z₀ + s • (w - z₀)) z₀ ≤ r₀ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      have := (mul_le_mul_of_nonneg_left hw_dist hs.1).trans
        (mul_le_of_le_one_left (mul_nonneg (by linarith) ht0) hs.2)
      nlinarith [hδ_r0, htδ, hr₀_pos, hM1T]
    exact hinf.trans hd
  have hS_tay : ‖S w - (z₀ + fderiv ℝ S z₀ (w - z₀))‖ ≤ M2S * ((M1T + 2) * t) ^ 2 := by
    have h := taylor_remainder_bound_A9 hUS_open hS_cd (by linarith)
      (fun s hs => (hBr_sub (hseg_w s hs)).2) (fun s hs => hM2S_bd _ (hseg_w s hs))
    rw [hS_id z₀ hz₀_seam.1 hz₀_seam.2] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) ht0)).mpr hw_dist) (by linarith))
  have hS_lip : ‖S w - z₀‖ ≤ M1S * (M1T + 2) * t := by
    have h := lipschitz_segment_bound_A9 hUS_open hS_cd
      (fun s hs => (hBr_sub (hseg_w s hs)).2) (fun s hs => hM1S_bd _ (hseg_w s hs))
    rw [hS_id z₀ hz₀_seam.1 hz₀_seam.2] at h
    exact h.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hw_dist (by linarith))
  let E₁ : Euc4 := T y - (z₀ - t • fderiv ℝ T z₀ er)
  have hE1_bd : ‖E₁‖ ≤ M2T * t ^ 2 := by
    have hEq : E₁ = T y - (z₀ + fderiv ℝ T z₀ (y - z₀)) := by
      dsimp [E₁]; rw [hy_sub, map_smul, neg_smul, sub_eq_add_neg]; simp only [sub_eq_add_neg]
    rw [hEq]; exact hT_tay
  have hw_decomp : w - z₀ = (-t) • (φ • fderiv ℝ T z₀ er + ((1 - φ) * Λ) • er) + φ • E₁ := by
    rw [hw_sub, hL_eq]
    have hTy : T y - z₀ = (-t) • fderiv ℝ T z₀ er + E₁ := by
      dsimp [E₁]; simp only [neg_smul, sub_eq_add_neg]; abel
    have hLy : z₀ - (Λ * t) • er - z₀ = (-t) • (Λ • er) := by
      rw [sub_sub_cancel_left, ← neg_smul, smul_smul]; congr 1; ring
    rw [hTy, hLy, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]; module
  obtain ⟨hST_er, hS_lo, hS_half⟩ := hS_rad_bounds z₀ hz₀_seam.1 hz₀_seam.2
  have hS_er_eq : euc2ProdToEuc4 ((euc4ToEuc2Prod z₀).1, 0) = er := by simp [z₀, er, euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [hS_er_eq] at hST_er hS_lo hS_half
  have hS_pos : 0 < inner ℝ (fderiv ℝ S z₀ er) er := lt_of_lt_of_le (by positivity) hS_lo
  have hz₀_er_eq : inner ℝ z₀ er = 1 := by
    rw [inner_euc4_er_A9]; simp [z₀, euc4ToEuc2Prod_euc2ProdToEuc4, hu₀]
  have hlin_in : inner ℝ (z₀ + fderiv ℝ S z₀ (w - z₀)) er =
      1 - t * (φ + (1 - φ) * Λ * inner ℝ (fderiv ℝ S z₀ er) er) + φ * inner ℝ (fderiv ℝ S z₀ E₁) er := by
    rw [hw_decomp, map_add, map_smul, map_add, map_smul, map_smul, hST_er, map_smul,
      inner_add_left, inner_add_left, inner_smul_left, inner_add_left, inner_smul_left,
      inner_smul_left, inner_smul_left, hz₀_er_eq, real_inner_self_eq_norm_sq, her_norm]
    simp only [RCLike.conj_to_real, one_pow, mul_one]; ring
  have hE1_in : |φ * inner ℝ (fderiv ℝ S z₀ E₁) er| ≤ M1S * M2T * t ^ 2 := by
    rw [abs_mul, abs_of_nonneg hφ0]
    have h1 : |inner ℝ (fderiv ℝ S z₀ E₁) er| ≤ M1S * M2T * t ^ 2 :=
      (abs_real_inner_le_norm _ _).trans (by
        rw [her_norm, mul_one]
        exact (ContinuousLinearMap.le_opNorm _ E₁).trans
          ((mul_le_mul (hM1S_bd z₀ hz₀_Br) hE1_bd (norm_nonneg _) (by linarith)).trans
            (le_of_eq (by ring))))
    exact (mul_le_of_le_one_left (abs_nonneg _) hφ1).trans h1
  have htay_in : |inner ℝ (S w - (z₀ + fderiv ℝ S z₀ (w - z₀))) er| ≤ M2S * (M1T + 2) ^ 2 * t ^ 2 :=
    (abs_real_inner_le_norm _ _).trans (by rw [her_norm, mul_one]; exact hS_tay.trans (le_of_eq (by ring)))
  have hSw_in_split : inner ℝ (S w) er = inner ℝ (z₀ + fderiv ℝ S z₀ (w - z₀)) er +
      inner ℝ (S w - (z₀ + fderiv ℝ S z₀ (w - z₀))) er := by rw [inner_sub_left]; ring
  have hSw_fst_ge : inner ℝ (S w) er ≤ ‖(euc4ToEuc2Prod (S w)).1‖ := by
    rw [inner_euc4_er_A9]; exact (real_inner_le_norm _ _).trans (by rw [hu₀, mul_one])
  constructor
  · intro hy34
    have ht34 : t ≤ 3 * δ / 4 := by dsimp [t]; linarith
    have hΛS : Λ * inner ℝ (fderiv ℝ S z₀ er) er ≤ 1 := by nlinarith [hΛ_pos, hΛ_le, hS_pos, hS_half]
    have hcoef_le1 : φ + (1 - φ) * (Λ * inner ℝ (fderiv ℝ S z₀ er) er) ≤ 1 := by nlinarith [hφ0, hφ1, hΛS]
    have h1 : t * (φ + (1 - φ) * Λ * inner ℝ (fderiv ℝ S z₀ er) er) ≤ t := by
      have : φ + (1 - φ) * Λ * inner ℝ (fderiv ℝ S z₀ er) er ≤ 1 := by linarith [hcoef_le1]
      exact mul_le_of_le_one_right ht0 this
    have h2 : -(M1S * M2T * t ^ 2) ≤ φ * inner ℝ (fderiv ℝ S z₀ E₁) er := (abs_le.mp hE1_in).1
    have h3 : -(M2S * (M1T + 2) ^ 2 * t ^ 2) ≤ inner ℝ (S w - (z₀ + fderiv ℝ S z₀ (w - z₀))) er := (abs_le.mp htay_in).1
    have h4 : (M2S * (M1T + 2) ^ 2 + M1S * M2T) * t ^ 2 ≤ C_tot * t ^ 2 := by
      rw [hCtot]; nlinarith [sq_nonneg t]
    have hge : 1 - t - C_tot * t ^ 2 ≤ inner ℝ (S w) er := by linarith [hSw_in_split, hlin_in, h1, h2, h3, h4]
    have hCtot_ge1 : 1 ≤ C_tot := by
      rw [hCtot]
      have hnn : 0 ≤ M2S * (M1T + 2) ^ 2 + M1S * M2T := by positivity
      linarith
    have hC_t2 : C_tot * t ^ 2 < δ / 4 := by
      have ht2 : t ^ 2 ≤ δ * t := by rw [sq]; exact mul_le_mul_of_nonneg_right htδ ht0
      have h5 : C_tot * t ^ 2 ≤ (C_tot * δ) * t := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ht2 (by linarith)
      have h6 : (C_tot * δ) * t ≤ (1 / 8) * (3 * δ / 4) :=
        mul_le_mul hδ_Ctot ht34 ht0 (by norm_num)
      linarith [h5, h6, hδ_pos]
    linarith [hSw_fst_ge, hge, hC_t2, ht34]
  · intro hlt hv0
    have hSw_v : ‖(euc4ToEuc2Prod (S w)).2‖ ≤ 1 := by
      have h2le : ‖(euc4ToEuc2Prod (S w)).2‖ ≤ ‖S w - z₀‖ := by
        have hsq : ‖(euc4ToEuc2Prod (S w)).2‖ ^ 2 ≤ ‖S w - z₀‖ ^ 2 := by
          rw [euc2_norm_sq_expand, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp only [PiLp.sub_apply, z₀, v₀, hv0, euc4ToEuc2Prod, euc2ProdToEuc4,
            mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3, mkEuc2_apply_0, mkEuc2_apply_1,
            PiLp.zero_apply, sub_zero, Real.norm_eq_abs, sq_abs]
          linarith [sq_nonneg ((S w).ofLp 0 - u₀.ofLp 0), sq_nonneg ((S w).ofLp 1 - u₀.ofLp 1)]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      have ht_bd : M1S * (M1T + 2) * t ≤ 1 / 8 := by
        have := mul_le_mul_of_nonneg_left htδ (show 0 ≤ M1S * (M1T + 2) by positivity)
        linarith
      linarith [h2le, hS_lip, ht_bd]
    refine ⟨?_, hSw_v⟩
    have hw_lt1 : ‖(euc4ToEuc2Prod w).1‖ < 1 := hTb_lt1 hlt
    have hw_fst_diff : ‖(euc4ToEuc2Prod w).1 - (euc4ToEuc2Prod z₀).1‖ ≤ ‖w - z₀‖ := by
      have hsq : ‖(euc4ToEuc2Prod w).1 - (euc4ToEuc2Prod z₀).1‖ ^ 2 ≤ ‖w - z₀‖ ^ 2 := by
        rw [euc2_norm_sq_expand, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [PiLp.sub_apply, euc4ToEuc2Prod, mkEuc2_apply_0, mkEuc2_apply_1, Real.norm_eq_abs, sq_abs]
        linarith [sq_nonneg (w 2 - z₀ 2), sq_nonneg (w 3 - z₀ 3)]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hwd : ‖w - z₀‖ ≤ 1 / 8 := by
      have h1 : (M1T + 2) * t ≤ (M1T + 2) * δ := mul_le_mul_of_nonneg_left htδ (by linarith)
      have h2 : (M1T + 2) * δ ≤ M1S * (M1T + 2) * δ := by
        have := mul_le_mul_of_nonneg_right hM1S (show 0 ≤ (M1T + 2) * δ by positivity)
        linarith
      linarith [hw_dist, h1, h2, hδ_S]
    have hwu_pos : 0 < ‖(euc4ToEuc2Prod w).1‖ := by
      have h2 := abs_norm_sub_norm_le (euc4ToEuc2Prod w).1 (euc4ToEuc2Prod z₀).1
      have hz0u : ‖(euc4ToEuc2Prod z₀).1‖ = 1 := hz₀_seam.1
      linarith [(abs_le.mp (h2.trans (hw_fst_diff.trans hwd))).1]
    have hwv_le : ‖(euc4ToEuc2Prod w).2‖ ≤ 1 := by
      have h2le : ‖(euc4ToEuc2Prod w).2‖ ≤ ‖w - z₀‖ := by
        have hsq : ‖(euc4ToEuc2Prod w).2‖ ^ 2 ≤ ‖w - z₀‖ ^ 2 := by
          rw [euc2_norm_sq_expand, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp only [PiLp.sub_apply, z₀, v₀, hv0, euc4ToEuc2Prod, euc2ProdToEuc4,
            mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3, mkEuc2_apply_0, mkEuc2_apply_1,
            PiLp.zero_apply, sub_zero, Real.norm_eq_abs, sq_abs]
          linarith [sq_nonneg (w.ofLp 0 - u₀.ofLp 0), sq_nonneg (w.ofLp 1 - u₀.ofLp 1)]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      linarith [h2le, hwd]
    let uw : Euc2 := ‖(euc4ToEuc2Prod w).1‖⁻¹ • (euc4ToEuc2Prod w).1
    have huw : ‖uw‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hwu_pos, inv_mul_cancel₀ hwu_pos.ne']
    let w₀ : Euc4 := euc2ProdToEuc4 (uw, (euc4ToEuc2Prod w).2)
    have hw₀_seam : w₀ ∈ K_seam := ⟨by simp [w₀, euc4ToEuc2Prod_euc2ProdToEuc4, huw],
      by simpa [w₀, euc4ToEuc2Prod_euc2ProdToEuc4] using hwv_le⟩
    let erw : Euc4 := euc2ProdToEuc4 (uw, 0)
    have herw_norm : ‖erw‖ = 1 := by
      have : ‖erw‖ ^ 2 = 1 := by rw [hnorm4_sq]; simp [erw, euc4ToEuc2Prod_euc2ProdToEuc4, huw]
      exact (sq_eq_one_iff.mp this).resolve_right (by linarith [norm_nonneg erw])
    let tw : ℝ := 1 - ‖(euc4ToEuc2Prod w).1‖
    have htw_pos : 0 < tw := by dsimp [tw]; linarith
    have htw_le : tw ≤ (M1T + 2) * t := by
      have h2 := (abs_le.mp ((abs_norm_sub_norm_le (euc4ToEuc2Prod w).1 (euc4ToEuc2Prod z₀).1).trans (hw_fst_diff.trans hw_dist))).1
      have hz0u : ‖(euc4ToEuc2Prod z₀).1‖ = 1 := hz₀_seam.1
      dsimp [tw]; linarith
    have hw_sub_w0 : w - w₀ = (-tw) • erw := by
      apply euc4HomeoEuc2Prod.injective
      change euc4ToEuc2Prod (w - w₀) = euc4ToEuc2Prod ((-tw) • erw)
      have h1 : euc4ToEuc2Prod (w - w₀) = ((euc4ToEuc2Prod w).1 - uw, 0) := by
        apply Prod.ext <;> (ext i; fin_cases i <;> simp [w₀, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2, mkEuc4])
      have h2 : euc4ToEuc2Prod ((-tw) • erw) = ((-tw) • uw, 0) := by
        apply Prod.ext <;> (ext i; fin_cases i <;> simp [erw, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2, mkEuc4])
      rw [h1, h2]; apply Prod.ext
      · dsimp only [uw, tw]; rw [neg_sub, sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hwu_pos.ne', one_smul]
      · rfl
    have hww0_dist : ‖w - w₀‖ = tw := by
      rw [hw_sub_w0, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg htw_pos.le, herw_norm, mul_one]
    have hseg_w0 : ∀ s ∈ Icc (0 : ℝ) 1, w₀ + s • (w - w₀) ∈ B_r := fun s hs => by
      rw [hBr_def]; show Metric.infDist (w₀ + s • (w - w₀)) K_seam ≤ r₀
      have hinf := Metric.infDist_le_dist_of_mem (x := w₀ + s • (w - w₀)) hw₀_seam
      have hd : dist (w₀ + s • (w - w₀)) w₀ ≤ r₀ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, hww0_dist]
        have htw_r0 : tw ≤ r₀ / 4 := htw_le.trans ((mul_le_mul_of_nonneg_left htδ (by linarith)).trans hδ_r0)
        have hs_tw : s * tw ≤ tw := by simpa [one_mul] using mul_le_mul_of_nonneg_right hs.2 htw_pos.le
        linarith [hs_tw, htw_r0, hr₀_pos]
      exact hinf.trans hd
    have hSw0_tay : ‖S w - (w₀ + fderiv ℝ S w₀ (w - w₀))‖ ≤ M2S * tw ^ 2 := by
      have h := taylor_remainder_bound_A9 hUS_open hS_cd (by linarith)
        (fun s hs => (hBr_sub (hseg_w0 s hs)).2) (fun s hs => hM2S_bd _ (hseg_w0 s hs))
      rwa [hS_id w₀ hw₀_seam.1 hw₀_seam.2, hww0_dist] at h
    have hSw0_lip : ‖S w - w₀‖ ≤ M1S * tw := by
      have h := lipschitz_segment_bound_A9 hUS_open hS_cd
        (fun s hs => (hBr_sub (hseg_w0 s hs)).2) (fun s hs => hM1S_bd _ (hseg_w0 s hs))
      rwa [hS_id w₀ hw₀_seam.1 hw₀_seam.2, hww0_dist] at h
    have hS_rad_lo : 1 / M1T ≤ inner ℝ (fderiv ℝ S w₀ erw) erw := by
      have h := (hS_rad_bounds w₀ hw₀_seam.1 hw₀_seam.2).2.1
      have heq : euc2ProdToEuc4 ((euc4ToEuc2Prod w₀).1, 0) = erw := by simp [w₀, erw, euc4ToEuc2Prod_euc2ProdToEuc4]
      rwa [heq] at h
    let uSw := (euc4ToEuc2Prod (S w)).1
    let aw : ℝ := inner ℝ uSw uw
    have haw_eq : aw = inner ℝ (S w) erw := (inner_euc4_er_A9 (S w) uw).symm
    have hw0_erw : inner ℝ w₀ erw = 1 := by
      rw [inner_euc4_er_A9]; simp [w₀, euc4ToEuc2Prod_euc2ProdToEuc4, huw]
    have haw_hi : aw ≤ 1 - tw / M1T + M2S * tw ^ 2 := by
      rw [haw_eq, show S w = (w₀ + fderiv ℝ S w₀ (w - w₀)) + (S w - (w₀ + fderiv ℝ S w₀ (w - w₀))) by abel,
        inner_add_left, inner_add_left, hw_sub_w0, map_smul, inner_smul_left, hw0_erw]
      simp only [RCLike.conj_to_real]
      have hrem : inner ℝ (S w - (w₀ + (-tw) • fderiv ℝ S w₀ erw)) erw ≤ M2S * tw ^ 2 :=
        (real_inner_le_norm _ _).trans (by rw [herw_norm, mul_one, ← map_smul, ← hw_sub_w0]; exact hSw0_tay)
      have h1 : tw / M1T ≤ tw * inner ℝ (fderiv ℝ S w₀ erw) erw := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hS_rad_lo) htw_pos.le
      linarith
    have haw_lo : 0 ≤ aw := by
      have hdiff : |aw - 1| ≤ M1S * tw := by
        rw [haw_eq, show inner ℝ (S w) erw - 1 = inner ℝ (S w - w₀) erw by rw [inner_sub_left, hw0_erw]]
        exact (abs_real_inner_le_norm _ _).trans (by rw [herw_norm, mul_one]; exact hSw0_lip)
      have hsmall : M1S * tw ≤ 1 / 8 := by
        have h1 := mul_le_mul_of_nonneg_left htw_le (by linarith : 0 ≤ M1S)
        have h2 := mul_le_mul_of_nonneg_left htδ (show 0 ≤ M1S * (M1T + 2) by positivity)
        linarith [h1, h2, hδ_S]
      linarith [(abs_le.mp hdiff).1]
    let pw : Euc2 := uSw - aw • uw
    have hpw_orth : inner ℝ pw uw = 0 := by
      dsimp only [pw, aw]; rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, huw]; simp
    have hpw_le : ‖pw‖ ≤ M1S * tw := by
      have h1 : ‖uSw - uw‖ ^ 2 = ‖pw‖ ^ 2 + (aw - 1) ^ 2 := by
        conv_lhs => rw [show uSw - uw = pw + (aw - 1) • uw by dsimp [pw]; rw [sub_smul, one_smul]; abel]
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, huw, mul_one, sq_abs, inner_smul_right, hpw_orth]; ring
      have h2 : ‖pw‖ ≤ ‖uSw - uw‖ :=
        (sq_le_sq₀ (norm_nonneg pw) (norm_nonneg (uSw - uw))).mp (by linarith [h1, sq_nonneg (aw - 1)])
      have h3 : ‖uSw - uw‖ ≤ ‖S w - w₀‖ := by
        have hsq : ‖uSw - uw‖ ^ 2 ≤ ‖S w - w₀‖ ^ 2 := by
          rw [euc2_norm_sq_expand, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp only [PiLp.sub_apply, uSw, w₀, euc4ToEuc2Prod, euc2ProdToEuc4,
            mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3,
            mkEuc2_apply_0, mkEuc2_apply_1, Real.norm_eq_abs, sq_abs]
          linarith [sq_nonneg ((S w).ofLp 2 - w.ofLp 2), sq_nonneg ((S w).ofLp 3 - w.ofLp 3)]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      exact h2.trans (h3.trans hSw0_lip)
    have htw_quad : M1T * (2 * M2S + M1S ^ 2 + 1) * tw ≤ 1 / 16 := by
      have htw_δ : tw ≤ (M1T + 2) * δ := htw_le.trans (mul_le_mul_of_nonneg_left htδ (by linarith))
      exact (mul_le_mul_of_nonneg_left htw_δ (by positivity)).trans (by linarith [hδ_quad])
    have hM2S_tw : M2S * tw ^ 2 ≤ tw / (2 * M1T) := by
      have h1 : M1T * M2S * tw ≤ 1 / 16 := by
        have hge : M1T * M2S * tw ≤ M1T * (2 * M2S + M1S ^ 2 + 1) * tw :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg M1S, hM2S]) (by linarith)) htw_pos.le
        linarith
      have h2 : M2S * tw ≤ 1 / (2 * M1T) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      have h3 := mul_le_mul_of_nonneg_right h2 htw_pos.le
      simpa [sq, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h3
    have haw_le2 : aw ≤ 1 - tw / (2 * M1T) := by
      have hdiv2 : tw / (2 * M1T) = (tw / M1T) / 2 := by ring
      linarith [haw_hi, hM2S_tw, hdiv2]
    have hpw_sq : ‖pw‖ ^ 2 ≤ tw / (8 * M1T) := by
      have h1 : M1T * M1S ^ 2 * tw ≤ 1 / 16 := by
        have hge : M1T * M1S ^ 2 * tw ≤ M1T * (2 * M2S + M1S ^ 2 + 1) * tw :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith [hM2S]) (by linarith)) htw_pos.le
        linarith
      have h2 : M1S ^ 2 * tw ≤ 1 / (8 * M1T) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      have h3 : (M1S * tw) ^ 2 ≤ tw / (8 * M1T) := by
        have := mul_le_mul_of_nonneg_right h2 htw_pos.le
        have heq : (M1S * tw) ^ 2 = M1S ^ 2 * tw * tw := by ring
        have heq2 : 1 / (8 * M1T) * tw = tw / (8 * M1T) := by ring
        linarith
      exact ((sq_le_sq₀ (norm_nonneg pw) (by positivity)).mpr hpw_le).trans h3
    have htw_small : tw / (2 * M1T) ≤ 1 / 2 := by
      have h1 : tw ≤ M1T := by
        have hge : 1 * tw ≤ M1T * (2 * M2S + M1S ^ 2 + 1) * tw :=
          mul_le_mul_of_nonneg_right
            (one_le_mul_of_one_le_of_one_le hM1T (by linarith [hM2S, sq_nonneg M1S])) htw_pos.le
        linarith
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have huSw_sq : ‖uSw‖ ^ 2 = aw ^ 2 + ‖pw‖ ^ 2 := by
      conv_lhs => rw [show uSw = aw • uw + pw by dsimp [pw]; abel]
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, huw, mul_one, sq_abs,
        inner_smul_left, real_inner_comm, hpw_orth]; ring
    have hsq_lt : ‖uSw‖ ^ 2 < 1 := by
      have haw_sq : aw ^ 2 ≤ (1 - tw / (2 * M1T)) ^ 2 := (sq_le_sq₀ haw_lo (by linarith)).mpr haw_le2
      have hpos_q : 0 < tw / (2 * M1T) := div_pos htw_pos (by positivity)
      have hq2 : (tw / (2 * M1T)) ^ 2 ≤ (tw / (2 * M1T)) * (1 / 2) := by
        rw [sq]; exact mul_le_mul_of_nonneg_left htw_small hpos_q.le
      have hquad_eq : (1 - tw / (2 * M1T)) ^ 2 + tw / (8 * M1T) =
          1 - (7 / 4) * (tw / (2 * M1T)) + (tw / (2 * M1T)) ^ 2 := by ring
      linarith
    by_contra hnotlt
    push Not at hnotlt
    have := (sq_le_sq₀ zero_le_one (norm_nonneg uSw)).mpr hnotlt
    linarith

/-- Bijectivity of `fderiv ℝ (inv_out ∘ F_in) z` when `F_in z = F_out z` and `inv_out` is a
smooth local inverse of `F_out` on `W_out`. -/
private lemma bijective_fderiv_inv_comp_A9
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U_in U_out W_out : Set Euc4} {F_in F_out : Euc4 → M} {inv_out : M → Euc4} {z : Euc4}
    (hU_in : IsOpen U_in) (hU_out : IsOpen U_out) (hWout_o : IsOpen W_out)
    (hWout_sub : W_out ⊆ U_out) (hFout_open : IsOpen (F_out '' W_out))
    (hF_in_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_in U_in)
    (hF_in_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (F_in z) ∘ F_in) z))
    (hF_out_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out U_out)
    (hinv_out_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_out (F_out '' W_out))
    (hinv_out_l : ∀ q ∈ W_out, inv_out (F_out q) = q)
    (hz_in : z ∈ U_in) (hz_W : z ∈ W_out) (hFz : F_in z = F_out z) :
    Function.Bijective (fderiv ℝ (inv_out ∘ F_in) z) := by
  let p : M := F_out z
  have hW_mem : p ∈ F_out '' W_out := ⟨z, hz_W, rfl⟩
  have hev_l : (inv_out ∘ (chartAt Euc4 p).symm) ∘ (chartAt Euc4 p ∘ F_in) =ᶠ[𝓝 z] (inv_out ∘ F_in) := by
    have hnh : (U_in ∩ F_in ⁻¹' (chartAt Euc4 p).source) ∈ 𝓝 z :=
      (hF_in_cd.continuousOn.isOpen_inter_preimage hU_in (chartAt Euc4 p).open_source).mem_nhds
        ⟨hz_in, by rw [mem_preimage, hFz]; exact mem_chart_source _ _⟩
    filter_upwards [hnh] with q hq
    change inv_out ((chartAt Euc4 p).symm (chartAt Euc4 p (F_in q))) = inv_out (F_in q)
    rw [(chartAt Euc4 p).left_inv hq.2]
  have hev_r : (inv_out ∘ (chartAt Euc4 p).symm) ∘ (chartAt Euc4 p ∘ F_out) =ᶠ[𝓝 z] id := by
    have hnh : (W_out ∩ F_out ⁻¹' (chartAt Euc4 p).source) ∈ 𝓝 z :=
      ((hF_out_cd.continuousOn.mono hWout_sub).isOpen_inter_preimage hWout_o (chartAt Euc4 p).open_source).mem_nhds
        ⟨hz_W, mem_chart_source _ _⟩
    filter_upwards [hnh] with q hq
    change inv_out ((chartAt Euc4 p).symm (chartAt Euc4 p (F_out q))) = q
    rw [(chartAt Euc4 p).left_inv hq.2, hinv_out_l q hq.1]
  have hinv_ch_diff : DifferentiableAt ℝ (inv_out ∘ (chartAt Euc4 p).symm) (chartAt Euc4 p p) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 p).symm (chartAt Euc4 p p) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := p)).contMDiffAt
        ((chartAt Euc4 p).open_target.mem_nhds (mem_chart_target _ _))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_out p :=
      hinv_out_cd.contMDiffAt (hFout_open.mem_nhds hW_mem)
    rw [← (chartAt Euc4 p).left_inv (mem_chart_source _ p)] at h2
    exact ((h2.comp _ h1).mdifferentiableAt (by simp)).differentiableAt
  have hFout_ch_diff : DifferentiableAt ℝ (chartAt Euc4 p ∘ F_out) z :=
    ((((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := p)).contMDiffAt
      ((chartAt Euc4 p).open_source.mem_nhds (mem_chart_source _ p))).comp z
      (hF_out_cd.contMDiffAt (hU_out.mem_nhds (hWout_sub hz_W)))).mdifferentiableAt (by simp)).differentiableAt
  have hFin_ch_diff : DifferentiableAt ℝ (chartAt Euc4 p ∘ F_in) z :=
    ((((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := p)).contMDiffAt
      ((chartAt Euc4 p).open_source.mem_nhds (by rw [hFz]; exact mem_chart_source _ p))).comp z
      (hF_in_cd.contMDiffAt (hU_in.mem_nhds hz_in))).mdifferentiableAt (by simp)).differentiableAt
  have hfd_r := hev_r.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z hinv_ch_diff hFout_ch_diff, fderiv_id] at hfd_r
  have hbij_inv : Function.Bijective (fderiv ℝ (inv_out ∘ (chartAt Euc4 p).symm) (chartAt Euc4 p p)) := by
    have hsurj : Function.Surjective (fderiv ℝ (inv_out ∘ (chartAt Euc4 p).symm) (chartAt Euc4 p p)) := by
      intro v; refine ⟨fderiv ℝ (chartAt Euc4 p ∘ F_out) z v, ?_⟩
      have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hfd_r; simpa using this
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩
  have hfd_l := hev_l.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z (by rwa [show (chartAt Euc4 p ∘ F_in) z = chartAt Euc4 p p from congrArg _ hFz]) hFin_ch_diff] at hfd_l
  rw [← hfd_l]
  change Function.Bijective (⇑(fderiv ℝ (inv_out ∘ (chartAt Euc4 p).symm) (chartAt Euc4 p (F_in z))) ∘
    ⇑(fderiv ℝ (chartAt Euc4 p ∘ F_in) z))
  have hFin_bij' : Function.Bijective (fderiv ℝ (chartAt Euc4 p ∘ F_in) z) := by
    dsimp only [p]; rwa [← hFz]
  rw [hFz]
  exact hbij_inv.comp (by simpa [hFz] using hFin_bij')

set_option maxHeartbeats 800000 in
/-- Scaled core of 4D seam gluing: assumes `2 ≤ ⟪fderiv (inv_out ∘ F_in) z (u, 0), (u, 0)⟫` on
`K_seam`, ensuring `Λ ≤ 1/2` gives `1 - Λ • ⟪dS er, er⟫ ≥ 3/4` so the inner and blended regions
never overlap! -/
private theorem exists_glued_4d_seam_scaled_A9
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U_in U_out : Set Euc4} {F_in F_out : Euc4 → M} {r_lo r_hi : ℝ}
    (_hr_lo0 : 0 ≤ r_lo) (hr_lo1 : r_lo < 1) (hr_hi : 1 < r_hi)
    (hU_in : IsOpen U_in) (hU_out : IsOpen U_out)
    (hSub_in : {z : Euc4 | r_lo ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_in)
    (hSub_out : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ r_hi ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_out)
    (hF_in_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_in U_in)
    (hF_in_bij : ∀ z ∈ U_in, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_in z) ∘ F_in) z))
    (hF_in_inj : InjOn F_in {z : Euc4 | r_lo ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
    (hF_out_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out U_out)
    (hF_out_bij : ∀ z ∈ U_out, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z))
    (hF_out_inj : InjOn F_out {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ r_hi ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
    (hSeam : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → F_in z = F_out z)
    (hDisj : ∀ z₁ z₂ : Euc4, r_lo ≤ ‖(euc4ToEuc2Prod z₁).1‖ → ‖(euc4ToEuc2Prod z₁).1‖ < 1 → ‖(euc4ToEuc2Prod z₁).2‖ ≤ 1 →
      1 ≤ ‖(euc4ToEuc2Prod z₂).1‖ → ‖(euc4ToEuc2Prod z₂).1‖ ≤ r_hi → ‖(euc4ToEuc2Prod z₂).2‖ ≤ 1 →
      F_in z₁ ≠ F_out z₂)
    (hRadGe2 : ∀ (W_out : Set Euc4) (inv_out : M → Euc4),
      IsOpen W_out → {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ r_hi ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ W_out →
      (∀ z ∈ W_out, inv_out (F_out z) = z) →
      ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      2 ≤ inner ℝ (fderiv ℝ (inv_out ∘ F_in) z (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)))
        (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0))) :
    ∃ (δ Λ ε_out : ℝ) (W_glued : Set Euc4) (F_glued : Euc4 → M) (F_inv : M → Euc4),
      0 < δ ∧ δ ≤ 1 / 8 ∧ r_lo < 1 - 2 * δ ∧ 0 < Λ ∧ Λ ≤ 1 / 2 ∧ 0 < ε_out ∧ 1 + ε_out < r_hi ∧
      IsOpen W_glued ∧
      {z : Euc4 | r_lo ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ r_hi ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ W_glued ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_glued W_glued ∧
      (∀ z ∈ W_glued, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_glued z) ∘ F_glued) z)) ∧
      InjOn F_glued W_glued ∧
      IsOpen (F_glued '' W_glued) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_inv (F_glued '' W_glued) ∧
      (∀ z ∈ W_glued, F_inv (F_glued z) = z) ∧
      (∀ y ∈ F_glued '' W_glued, F_glued (F_inv y) = y) ∧
      (∀ z ∈ W_glued, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - 2 * δ → F_glued z = F_in z) ∧
      (∀ z ∈ W_glued, 1 + ε_out ≤ ‖(euc4ToEuc2Prod z).1‖ → F_glued z = F_out z) ∧
      (∀ z : Euc4, r_lo ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < 1 → (euc4ToEuc2Prod z).2 = 0 →
        F_glued z ∈ F_in '' {w : Euc4 | r_lo ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ < 1 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1}) ∧
      (∀ z : Euc4, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ r_hi →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        F_glued z = F_out (outerRadialMap4D_A9 Λ ε_out z)) := by
  classical
  let K_in : Set Euc4 := {z | r_lo ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  let K_out : Set Euc4 := {z | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ r_hi ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  let K_seam : Set Euc4 := {z | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  let K_all : Set Euc4 := {z | r_lo ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ r_hi ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hnorm4_sq : ∀ z : Euc4, ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := fun z => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, euc2_norm_sq_expand, euc2_norm_sq_expand]
    simp [euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs]; ring
  have hK_all_cpt : IsCompact K_all :=
    Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
        ((isClosed_le (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
          (isClosed_le (continuous_norm.comp euc4SndCLM.continuous) continuous_const)))
      ((Metric.isBounded_closedBall (x := (0 : Euc4)) (r := r_hi + 2)).subset fun z hz => by
        rw [mem_closedBall_zero_iff]
        nlinarith [hnorm4_sq z, norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1,
          norm_nonneg (euc4ToEuc2Prod z).2, hz.2.1, hz.2.2, hr_hi])
  have hK_in_cpt : IsCompact K_in :=
    hK_all_cpt.of_isClosed_subset
      ((isClosed_le continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
        ((isClosed_le (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
          (isClosed_le (continuous_norm.comp euc4SndCLM.continuous) continuous_const)))
      (fun z hz => ⟨hz.1, hz.2.1.trans hr_hi.le, hz.2.2⟩)
  have hK_out_cpt : IsCompact K_out :=
    hK_all_cpt.of_isClosed_subset
      ((isClosed_le continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
        ((isClosed_le (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
          (isClosed_le (continuous_norm.comp euc4SndCLM.continuous) continuous_const)))
      (fun z hz => ⟨hr_lo1.le.trans hz.1, hz.2.1, hz.2.2⟩)
  have hK_seam_cpt : IsCompact K_seam :=
    hK_in_cpt.of_isClosed_subset
      ((isClosed_eq (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
        (isClosed_le (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
      (fun z hz => ⟨by linarith [hz.1], hz.1.le, hz.2⟩)
  have hK_seam_ne : K_seam.Nonempty := ⟨euc2ProdToEuc4 (torusBaseE0, 0),
    by simp [K_seam, euc4ToEuc2Prod_euc2ProdToEuc4, norm_torusBaseE0]⟩
  obtain ⟨W_in, inv_in, hWin_o, hKin_Win, hWin_sub, hFin_injW, hFin_open, hinv_in_cd, hinv_in_l, hinv_in_r⟩ :=
    exists_open_diffeo_of_compact_injOn hU_in hK_in_cpt hSub_in hF_in_cd hF_in_bij hF_in_inj
  obtain ⟨W_out, inv_out, hWout_o, hKout_Wout, hWout_sub, hFout_injW, hFout_open, hinv_out_cd, hinv_out_l, hinv_out_r⟩ :=
    exists_open_diffeo_of_compact_injOn hU_out hK_out_cpt hSub_out hF_out_cd hF_out_bij hF_out_inj
  let U_T : Set Euc4 := W_in ∩ F_in ⁻¹' (F_out '' W_out)
  have hUT_open : IsOpen U_T :=
    (hF_in_cd.continuousOn.mono hWin_sub).isOpen_inter_preimage hWin_o hFout_open
  let U_S : Set Euc4 := W_out ∩ F_out ⁻¹' (F_in '' W_in)
  have hUS_open : IsOpen U_S :=
    (hF_out_cd.continuousOn.mono hWout_sub).isOpen_inter_preimage hWout_o hFin_open
  let U_TS : Set Euc4 := U_T ∩ U_S
  have hUTS_open : IsOpen U_TS := hUT_open.inter hUS_open
  have hKseam_UTS : K_seam ⊆ U_TS := fun z hz =>
    ⟨⟨hKin_Win ⟨by linarith [hz.1], hz.1.le, hz.2⟩, by rw [mem_preimage, hSeam z hz.1 hz.2]; exact ⟨z, hKout_Wout ⟨hz.1.ge, hz.1.le.trans hr_hi.le, hz.2⟩, rfl⟩⟩,
     ⟨hKout_Wout ⟨hz.1.ge, hz.1.le.trans hr_hi.le, hz.2⟩, by rw [mem_preimage, ← hSeam z hz.1 hz.2]; exact ⟨z, hKin_Win ⟨by linarith [hz.1], hz.1.le, hz.2⟩, rfl⟩⟩⟩
  let T : Euc4 → Euc4 := inv_out ∘ F_in
  let S : Euc4 → Euc4 := inv_in ∘ F_out
  have hT_cd : ContDiffOn ℝ ∞ T U_T := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact hinv_out_cd.comp (hF_in_cd.mono (inter_subset_left.trans hWin_sub)) (fun z hz => hz.2)
  have hS_cd : ContDiffOn ℝ ∞ S U_S := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact hinv_in_cd.comp (hF_out_cd.mono (inter_subset_left.trans hWout_sub)) (fun z hz => hz.2)
  have hT_id : ∀ z, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → T z = z := fun z h1 h2 => by
    change inv_out (F_in z) = z; rw [hSeam z h1 h2]; exact hinv_out_l z (hKout_Wout ⟨h1.ge, h1.le.trans hr_hi.le, h2⟩)
  have hS_id : ∀ z, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → S z = z := fun z h1 h2 => by
    change inv_in (F_out z) = z; rw [← hSeam z h1 h2]; exact hinv_in_l z (hKin_Win ⟨by linarith, h1.le, h2⟩)
  have hT_rad2 : ∀ z ∈ K_seam,
      2 ≤ inner ℝ (fderiv ℝ T z (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)))
        (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)) := fun z hz =>
    hRadGe2 W_out inv_out hWout_o hKout_Wout hinv_out_l z hz.1 hz.2
  have hT_rad_pos : ∀ z, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      0 < inner ℝ (fderiv ℝ T z (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)))
        (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)) := fun z h1 h2 => by
    linarith [hT_rad2 z ⟨h1, h2⟩]
  -- At every `z ∈ K_seam`, `dS z (dT z er) = er` and `0 < ⟪dS z er, er⟫ ≤ 1/2`!
  have hS_rad_bounds : ∀ z ∈ K_seam,
      let er := euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)
      fderiv ℝ S z (fderiv ℝ T z er) = er ∧
      0 < inner ℝ (fderiv ℝ S z er) er ∧ inner ℝ (fderiv ℝ S z er) er ≤ 1 / 2 := by
    intro z hz
    dsimp only
    let er := euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)
    have her_eq : collarRadUnit z = er := by simp [collarRadUnit, er, hz.1]
    have her_norm : ‖er‖ = 1 := by
      rw [← her_eq]; exact norm_collarRadUnit (norm_ne_zero_iff.mp (by rw [hz.1]; norm_num))
    have hST_ev : (S ∘ T) =ᶠ[𝓝 z] id := by
      filter_upwards [hUTS_open.mem_nhds (hKseam_UTS hz)] with q hq
      change inv_in (F_out (inv_out (F_in q))) = q
      rw [hinv_out_r (F_in q) hq.1.2, hinv_in_l q hq.1.1]
    have hST_fd := hST_ev.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp z
      ((hS_cd.contDiffAt (hUS_open.mem_nhds (by rw [hT_id z hz.1 hz.2]; exact (hKseam_UTS hz).2))).differentiableAt (by simp))
      ((hT_cd.contDiffAt (hUT_open.mem_nhds (hKseam_UTS hz).1)).differentiableAt (by simp)),
      hT_id z hz.1 hz.2, fderiv_id] at hST_fd
    have hcomp_er : fderiv ℝ S z (fderiv ℝ T z er) = er := by
      have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L er) hST_fd; simpa using this
    let a := inner ℝ (fderiv ℝ T z er) er
    have ha2 : 2 ≤ a := hT_rad2 z hz
    let wT := fderiv ℝ T z er - a • er
    have hwT_orth : inner ℝ wT (collarRadUnit z) = 0 := by
      rw [her_eq]; dsimp only [wT, a]
      rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, her_norm]; simp
    have hSwT : fderiv ℝ S z wT = wT :=
      fderiv_eq_id_on_tangent_of_eq_id_on_S1xD2 hUS_open zero_lt_one
        (fun q hq => (hKseam_UTS hq).2) hS_cd hS_id hz hwT_orth
    have hsplit : fderiv ℝ T z er = a • er + wT := by dsimp [wT]; abel
    have hmul : a * inner ℝ (fderiv ℝ S z er) er = 1 := by
      have h1 := congrArg (fun x : Euc4 => inner ℝ x er) hcomp_er
      rw [hsplit, map_add, map_smul, hSwT, inner_add_left, inner_smul_left,
        show inner ℝ wT er = 0 from her_eq ▸ hwT_orth, add_zero,
        real_inner_self_eq_norm_sq, her_norm, one_pow] at h1
      simpa using h1
    refine ⟨hcomp_er, ?_, ?_⟩
    · nlinarith
    · nlinarith
  -- Uniform `C¹`/`C²` bounds for `T` and `S` on the closed `r₀`-neighborhood `B_r := {z | infDist z K_seam ≤ r₀} ⊆ U_TS`:
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ : ∃ r > 0, Metric.thickening (2 * r) K_seam ⊆ U_TS := by
    by_cases hUc : U_TSᶜ.Nonempty
    · obtain ⟨x₀, hx₀, hmin⟩ := hK_seam_cpt.exists_isMinOn hK_seam_ne (Metric.continuous_infDist_pt U_TSᶜ).continuousOn
      have hpos : 0 < Metric.infDist x₀ U_TSᶜ :=
        (hUTS_open.isClosed_compl.notMem_iff_infDist_pos hUc).mp (fun h => h (hKseam_UTS hx₀))
      refine ⟨Metric.infDist x₀ U_TSᶜ / 2, half_pos hpos, fun y hy => ?_⟩
      rcases Metric.mem_thickening_iff.mp hy with ⟨x, hxK, hxy⟩
      have hle : Metric.infDist x₀ U_TSᶜ ≤ Metric.infDist x U_TSᶜ := hmin hxK
      by_contra hyU
      have hinf := Metric.infDist_le_dist_of_mem (x := x) (show y ∈ U_TSᶜ from hyU)
      rw [dist_comm] at hxy; linarith
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hUc
      exact ⟨1 / 4, by norm_num, by simp [hUc]⟩
  let B_r : Set Euc4 := {z : Euc4 | Metric.infDist z K_seam ≤ r₀}
  have hBr_sub : B_r ⊆ U_TS := fun z hz => by
    obtain ⟨x, hxK, hdist⟩ := hK_seam_cpt.exists_infDist_eq_dist hK_seam_ne z
    exact hr₀_sub (Metric.mem_thickening_iff.mpr ⟨x, hxK, by linarith [show Metric.infDist z K_seam ≤ r₀ from hz]⟩)
  have hBr_cpt : IsCompact B_r :=
    Metric.isCompact_of_isClosed_isBounded
      (isClosed_le (Metric.continuous_infDist_pt K_seam) continuous_const)
      ((Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 2 + r₀)).subset fun z hz => by
        obtain ⟨x, hxK, hdist⟩ := hK_seam_cpt.exists_infDist_eq_dist hK_seam_ne z
        have hx2 : ‖x‖ ≤ 2 := by nlinarith [hnorm4_sq x, norm_nonneg x, hxK.1, hxK.2, norm_nonneg (euc4ToEuc2Prod x).2]
        rw [mem_closedBall_zero_iff]
        calc ‖z‖ ≤ ‖x‖ + ‖z - x‖ := norm_le_insert' z x
          _ = ‖x‖ + dist z x := by rw [dist_eq_norm]
          _ ≤ 2 + r₀ := by linarith [show Metric.infDist z K_seam ≤ r₀ from hz])
  have hBr_ne : B_r.Nonempty := ⟨euc2ProdToEuc4 (torusBaseE0, 0), by
    show Metric.infDist (euc2ProdToEuc4 (torusBaseE0, 0)) K_seam ≤ r₀
    rw [Metric.infDist_zero_of_mem (show euc2ProdToEuc4 (torusBaseE0, 0) ∈ K_seam by
      simp [K_seam, euc4ToEuc2Prod_euc2ProdToEuc4, norm_torusBaseE0])]
    exact hr₀_pos.le⟩
  have hfdT_cd : ContDiffOn ℝ (1 : WithTop ℕ∞) (fderiv ℝ T) U_T := hT_cd.fderiv_of_isOpen hUT_open (by simp)
  have hfdS_cd : ContDiffOn ℝ (1 : WithTop ℕ∞) (fderiv ℝ S) U_S := hS_cd.fderiv_of_isOpen hUS_open (by simp)
  obtain ⟨zT1, _, hzT1⟩ := hBr_cpt.exists_isMaxOn hBr_ne
    ((hT_cd.continuousOn_fderiv_of_isOpen hUT_open (by simp)).norm.mono (hBr_sub.trans inter_subset_left))
  obtain ⟨zT2, _, hzT2⟩ := hBr_cpt.exists_isMaxOn hBr_ne
    ((hfdT_cd.continuousOn_fderiv_of_isOpen hUT_open (by simp)).norm.mono (hBr_sub.trans inter_subset_left))
  obtain ⟨zS1, _, hzS1⟩ := hBr_cpt.exists_isMaxOn hBr_ne
    ((hS_cd.continuousOn_fderiv_of_isOpen hUS_open (by simp)).norm.mono (hBr_sub.trans inter_subset_right))
  obtain ⟨zS2, _, hzS2⟩ := hBr_cpt.exists_isMaxOn hBr_ne
    ((hfdS_cd.continuousOn_fderiv_of_isOpen hUS_open (by simp)).norm.mono (hBr_sub.trans inter_subset_right))
  let M1T : ℝ := max ‖fderiv ℝ T zT1‖ 1
  let M2T : ℝ := max ‖fderiv ℝ (fderiv ℝ T) zT2‖ 1
  let M1S : ℝ := max ‖fderiv ℝ S zS1‖ 1
  let M2S : ℝ := max ‖fderiv ℝ (fderiv ℝ S) zS2‖ 1
  have hM1T : 1 ≤ M1T := le_max_right _ _
  have hM2T : 1 ≤ M2T := le_max_right _ _
  have hM1S : 1 ≤ M1S := le_max_right _ _
  have hM2S : 1 ≤ M2S := le_max_right _ _
  have hM1T_bd : ∀ z ∈ B_r, ‖fderiv ℝ T z‖ ≤ M1T := fun z hz => (hzT1 hz).trans (le_max_left _ _)
  have hM2T_bd : ∀ z ∈ B_r, ‖fderiv ℝ (fderiv ℝ T) z‖ ≤ M2T := fun z hz => (hzT2 hz).trans (le_max_left _ _)
  have hM1S_bd : ∀ z ∈ B_r, ‖fderiv ℝ S z‖ ≤ M1S := fun z hz => (hzS1 hz).trans (le_max_left _ _)
  have hM2S_bd : ∀ z ∈ B_r, ‖fderiv ℝ (fderiv ℝ S) z‖ ≤ M2S := fun z hz => (hzS2 hz).trans (le_max_left _ _)
  -- Upgrade `hS_rad_bounds` with explicit `1 / M1T ≤ ⟪dS er, er⟫`:
  have hS_rad_lo_all : ∀ z, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      let er := euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)
      fderiv ℝ S z (fderiv ℝ T z er) = er ∧
      1 / M1T ≤ inner ℝ (fderiv ℝ S z er) er ∧
      inner ℝ (fderiv ℝ S z er) er ≤ 1 / 2 := by
    intro z h1 h2
    have hz : z ∈ K_seam := ⟨h1, h2⟩
    obtain ⟨hcomp, hpos, hhalf⟩ := hS_rad_bounds z hz
    dsimp only
    let er := euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)
    have her_eq : collarRadUnit z = er := by simp [collarRadUnit, er, h1]
    have her_norm : ‖er‖ = 1 := by
      rw [← her_eq]; exact norm_collarRadUnit (norm_ne_zero_iff.mp (by rw [h1]; norm_num))
    let a := inner ℝ (fderiv ℝ T z er) er
    have ha_le : a ≤ M1T := (real_inner_le_norm _ _).trans (by
      rw [her_norm, mul_one]
      exact (ContinuousLinearMap.le_opNorm _ er).trans (by
        rw [her_norm, mul_one]
        exact hM1T_bd z (by show Metric.infDist z K_seam ≤ r₀; rw [Metric.infDist_zero_of_mem hz]; exact hr₀_pos.le)))
    let wT := fderiv ℝ T z er - a • er
    have hwT_orth : inner ℝ wT (collarRadUnit z) = 0 := by
      rw [her_eq]; dsimp only [wT, a]; rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, her_norm]; simp
    have hSwT : fderiv ℝ S z wT = wT :=
      fderiv_eq_id_on_tangent_of_eq_id_on_S1xD2 hUS_open zero_lt_one (fun q hq => (hKseam_UTS hq).2) hS_cd hS_id hz hwT_orth
    have hmul : a * inner ℝ (fderiv ℝ S z er) er = 1 := by
      have h1' := congrArg (fun x : Euc4 => inner ℝ x er) hcomp
      rw [show fderiv ℝ T z er = a • er + wT by dsimp [wT]; abel, map_add, map_smul, hSwT,
        inner_add_left, inner_smul_left, show inner ℝ wT er = 0 from her_eq ▸ hwT_orth, add_zero,
        real_inner_self_eq_norm_sq, her_norm, one_pow] at h1'
      simpa using h1'
    refine ⟨hcomp, ?_, hhalf⟩
    rw [div_le_iff₀ (by linarith)]
    nlinarith [ha_le, hpos, hmul]
  let C_tot : ℝ := M2S * (M1T + 2) ^ 2 + M1S * M2T + 1
  have hCtot_ge1 : 1 ≤ C_tot := by dsimp [C_tot]; nlinarith [hM2S, hM1T, hM1S, hM2T, sq_nonneg (M1T + 2)]
  let δ_lim : ℝ := min (min (r₀ / (4 * (M1T + 2))) (1 / (8 * C_tot)))
    (min (min (1 / (8 * M1S * (M1T + 2))) (1 / (16 * M1T * (2 * M2S + M1S ^ 2 + 1) * (M1T + 2)))) ((1 - r_lo) / 4))
  have hδlim_pos : 0 < δ_lim := by
    dsimp [δ_lim]
    exact lt_min (lt_min (by positivity) (by positivity))
      (lt_min (lt_min (by positivity) (by positivity)) (by linarith))
  let U_blend : Set Euc4 := U_TS ∩ {z | 1 - δ_lim < ‖(euc4ToEuc2Prod z).1‖}
  have hUblend_open : IsOpen U_blend :=
    hUTS_open.inter (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous))
  have hKseam_Ub : K_seam ⊆ U_blend := fun z hz => ⟨hKseam_UTS hz, by show 1 - δ_lim < ‖(euc4ToEuc2Prod z).1‖; rw [hz.1]; linarith⟩
  -- Apply `exists_smooth_collar_blend_4d` on `U_blend`!
  obtain ⟨δ, Λ, hδ_pos, hδ_le8, hΛ_pos, hΛ_le, hTb_in, hTb_lin, ⟨V_blend, hVb_open, hA_Vb, hVb_sub, hTb_cd, hTb_bij⟩,
      hTb_inj, hTb_maps, hTb_lt1⟩ :=
    exists_smooth_collar_blend_4d hUblend_open zero_lt_one le_rfl hKseam_Ub
      (hT_cd.mono (by exact fun z hz => hz.1.1)) hT_id hT_rad_pos
  have hδ_lt_lim : δ < δ_lim := by
    let z_test : Euc4 := euc2ProdToEuc4 ((1 - δ) • torusBaseE0, 0)
    have hzt_A : z_test ∈ {z : Euc4 | 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
      simp only [z_test, Set.mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
        abs_of_pos (show 0 < 1 - δ by linarith), norm_torusBaseE0, mul_one, norm_zero]
      exact ⟨le_rfl, by linarith, zero_le_one⟩
    have hmem := (hVb_sub (hA_Vb hzt_A)).2
    simp only [z_test, Set.mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos (show 0 < 1 - δ by linarith), norm_torusBaseE0, mul_one] at hmem
    linarith
  have hδ_r0 : (M1T + 2) * δ ≤ r₀ / 4 := by
    have h1 : δ ≤ r₀ / (4 * (M1T + 2)) := hδ_lt_lim.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have h2 := (le_div_iff₀ (show 0 < 4 * (M1T + 2) by positivity)).mp h1; linarith
  have hδ_Ctot : C_tot * δ ≤ 1 / 8 := by
    have h1 : δ ≤ 1 / (8 * C_tot) := hδ_lt_lim.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have h2 := (le_div_iff₀ (show 0 < 8 * C_tot by positivity)).mp h1; linarith
  have hδ_S : M1S * (M1T + 2) * δ ≤ 1 / 8 := by
    have h1 : δ ≤ 1 / (8 * M1S * (M1T + 2)) :=
      hδ_lt_lim.le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have h2 := (le_div_iff₀ (show 0 < 8 * M1S * (M1T + 2) by positivity)).mp h1; linarith
  have hδ_quad : M1T * (2 * M2S + M1S ^ 2 + 1) * (M1T + 2) * δ ≤ 1 / 16 := by
    have h1 : δ ≤ 1 / (16 * M1T * (2 * M2S + M1S ^ 2 + 1) * (M1T + 2)) :=
      hδ_lt_lim.le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have h2 := (le_div_iff₀ (show 0 < 16 * M1T * (2 * M2S + M1S ^ 2 + 1) * (M1T + 2) by positivity)).mp h1
    linarith
  have hδ_rlo : r_lo < 1 - 2 * δ := by
    have h1 : δ < (1 - r_lo) / 4 := hδ_lt_lim.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  let A : Set Euc4 := {z | 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hS_Tblend_est : ∀ y ∈ A,
      (1 - 3 * δ / 4 ≤ ‖(euc4ToEuc2Prod y).1‖ → 1 - δ < ‖(euc4ToEuc2Prod (S (collarBlendMap Λ δ T y))).1‖) ∧
      (‖(euc4ToEuc2Prod y).1‖ < 1 → (euc4ToEuc2Prod y).2 = 0 →
        ‖(euc4ToEuc2Prod (S (collarBlendMap Λ δ T y))).1‖ < 1 ∧
        ‖(euc4ToEuc2Prod (S (collarBlendMap Λ δ T y))).2‖ ≤ 1) := fun y hy =>
    seam_blend_S_est_A9 hUT_open hUS_open hBr_sub rfl hT_cd hS_cd hT_id hS_id hS_rad_lo_all
      hM1T hM2T hM1S hM2S rfl hM1T_bd hM2T_bd hM1S_bd hM2S_bd hr₀_pos hδ_pos hδ_le8 hΛ_pos hΛ_le
      hδ_r0 hδ_Ctot hδ_S hδ_quad hy.1 hy.2.1 hy.2.2 (hTb_lt1 y hy)
  -- Step 4: Define `ε_out := min δ ((r_hi - 1) / 2)` and the piecewise glued map `F_raw`:
  let ε_out : ℝ := min δ ((r_hi - 1) / 2)
  have hε_pos : 0 < ε_out := lt_min hδ_pos (by linarith)
  have hε_leδ : ε_out ≤ δ := min_le_left _ _
  have hε_lt : 1 + ε_out < r_hi := by linarith [min_le_right δ ((r_hi - 1) / 2)]
  let F_raw : Euc4 → M := fun z =>
    if ‖(euc4ToEuc2Prod z).1‖ < 1 - δ then F_in z
    else if ‖(euc4ToEuc2Prod z).1‖ < 1 then F_out (collarBlendMap Λ δ T z)
    else F_out (outerRadialMap4D_A9 Λ ε_out z)
  let O₁ : Set Euc4 :=
    (W_in ∩ {z | ‖(euc4ToEuc2Prod z).1‖ < 1 - δ}) ∪
    (U_T ∩ {z | 1 - 3 * δ / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1 - 3 * δ / 4})
  let O₂ : Set Euc4 := V_blend ∩ (collarBlendMap Λ δ T) ⁻¹' W_out ∩
    {z | 1 - 7 * δ / 8 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1 + ε_out / 4}
  let O₃ : Set Euc4 := {z | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖} ∩
    (outerRadialMap4D_A9 Λ ε_out) ⁻¹' W_out ∩ {z | 1 - ε_out / 4 < ‖(euc4ToEuc2Prod z).1‖}
  have hO₁_open : IsOpen O₁ :=
    (hWin_o.inter (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const)).union
      (hUT_open.inter ((isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
        (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const)))
  have hO₂_open : IsOpen O₂ :=
    (hTb_cd.continuousOn.isOpen_inter_preimage hVb_open hWout_o).inter
      ((isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
        (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const))
  have hO₃_open : IsOpen O₃ := by
    have hhalf : IsOpen {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖} :=
      isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
    exact (((outerRadialMap4D_A9_contDiffOn Λ ε_out).continuousOn.mono (t := {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖})
      (fun z (hz : 1 / 2 < ‖(euc4ToEuc2Prod z).1‖) => show (0 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ by linarith)).isOpen_inter_preimage hhalf hWout_o).inter
      (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous))
  have hFraw_O₁ : ∀ z ∈ O₁, F_raw z = F_in z := fun z hz => by
    rcases hz with ⟨_, hlt⟩ | ⟨hUT, hlo, hhi⟩
    · have hlt' : ‖(euc4ToEuc2Prod z).1‖ < 1 - δ := hlt
      simp only [F_raw, hlt', ↓reduceIte]
    · dsimp only [F_raw]
      split_ifs with h1 h2
      · rfl
      · rw [hTb_in z (by linarith) hhi.le]; exact hinv_out_r (F_in z) hUT.2
      · linarith
  have hFraw_O₂ : ∀ z ∈ O₂, F_raw z = F_out (collarBlendMap Λ δ T z) := fun z ⟨_, hlo, hhi⟩ => by
    dsimp only [F_raw]
    split_ifs with h1 hlt
    · linarith
    · rfl
    · rw [hTb_lin z (by linarith) (by linarith), outerRadialMap4D_A9_eq_collarLin hε_pos hhi.le]
  have hFraw_O₃ : ∀ z ∈ O₃, F_raw z = F_out (outerRadialMap4D_A9 Λ ε_out z) := fun z ⟨_, hlo⟩ => by
    have hlo' : 1 - ε_out / 4 < ‖(euc4ToEuc2Prod z).1‖ := hlo
    dsimp only [F_raw]
    split_ifs with h1 hlt
    · linarith
    · rw [hTb_lin z (by linarith) (by linarith), outerRadialMap4D_A9_eq_collarLin hε_pos (by linarith)]
    · rfl
  let W_raw : Set Euc4 := O₁ ∪ O₂ ∪ O₃
  have hWraw_open : IsOpen W_raw := (hO₁_open.union hO₂_open).union hO₃_open
  have hKall_Wraw : K_all ⊆ W_raw := fun z ⟨hlo, hhi, hv⟩ => by
    by_cases h1 : ‖(euc4ToEuc2Prod z).1‖ < 1 - δ
    · exact Or.inl (Or.inl (Or.inl ⟨hKin_Win ⟨hlo, by linarith, hv⟩, h1⟩))
    · by_cases h2 : ‖(euc4ToEuc2Prod z).1‖ < 1 - 3 * δ / 4
      · have hzA : z ∈ A := ⟨by linarith, by linarith, hv⟩
        exact Or.inl (Or.inl (Or.inr ⟨(hVb_sub (hA_Vb hzA)).1.1, by linarith, h2⟩))
      · by_cases h3 : ‖(euc4ToEuc2Prod z).1‖ ≤ 1
        · have hzA : z ∈ A := ⟨by linarith, h3, hv⟩
          exact Or.inl (Or.inr ⟨⟨hA_Vb hzA, (hTb_maps z hzA).1.2.1⟩, by linarith, by linarith⟩)
        · push Not at h3
          have hrad_bd := outerRadialProf_A9_bounds hΛ_pos (by linarith) hε_pos h3.le
          have hor_Kout : outerRadialMap4D_A9 Λ ε_out z ∈ K_out :=
            ⟨by rw [outerRadialMap4D_A9_norm_fst hΛ_pos (by linarith) hε_pos (by linarith)]; exact hrad_bd.1,
             by rw [outerRadialMap4D_A9_norm_fst hΛ_pos (by linarith) hε_pos (by linarith)]; exact hrad_bd.2.trans hhi,
             by rw [outerRadialMap4D_A9_snd]; exact hv⟩
          exact Or.inr ⟨⟨show (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ by linarith, hKout_Wout hor_Kout⟩,
            show 1 - ε_out / 4 < ‖(euc4ToEuc2Prod z).1‖ by linarith⟩
  have hFraw_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_raw W_raw := by
    intro z hz
    rcases hz with (hz₁ | hz₂) | hz₃
    · have hWin_z : z ∈ W_in := by rcases hz₁ with ⟨h, _⟩ | ⟨h, _, _⟩; exact h; exact h.1
      exact ((hF_in_cd.contMDiffAt (hU_in.mem_nhds (hWin_sub hWin_z))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hO₁_open.mem_nhds hz₁) hFraw_O₁)).contMDiffWithinAt
    · have hcd2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F_out ∘ collarBlendMap Λ δ T) z :=
        (hF_out_cd.contMDiffAt (hU_out.mem_nhds (hWout_sub hz₂.1.2))).comp z
          ((hTb_cd.contDiffAt (hVb_open.mem_nhds hz₂.1.1)).contMDiffAt)
      exact (hcd2.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hO₂_open.mem_nhds hz₂) hFraw_O₂)).contMDiffWithinAt
    · have hopen_pos : IsOpen {x : Euc4 | 0 < ‖(euc4ToEuc2Prod x).1‖} :=
        isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
      have hhz3 : (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ := hz₃.1.1
      have hcd3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F_out ∘ outerRadialMap4D_A9 Λ ε_out) z :=
        (hF_out_cd.contMDiffAt (hU_out.mem_nhds (hWout_sub hz₃.1.2))).comp z
          (((outerRadialMap4D_A9_contDiffOn Λ ε_out).contDiffAt
            (hopen_pos.mem_nhds (show (0 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ by linarith))).contMDiffAt)
      exact (hcd3.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hO₃_open.mem_nhds hz₃) hFraw_O₃)).contMDiffWithinAt
  have hFraw_bij : ∀ z ∈ W_raw, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_raw z) ∘ F_raw) z) := by
    intro z hz
    rcases hz with (hz₁ | hz₂) | hz₃
    · have hWin_z : z ∈ W_in := by rcases hz₁ with ⟨h, _⟩ | ⟨h, _, _⟩; exact h; exact h.1
      have hev : (chartAt Euc4 (F_raw z) ∘ F_raw) =ᶠ[𝓝 z] (chartAt Euc4 (F_in z) ∘ F_in) := by
        rw [hFraw_O₁ z hz₁]
        filter_upwards [hO₁_open.mem_nhds hz₁] with q hq
        exact congrArg _ (hFraw_O₁ q hq)
      rw [hev.fderiv_eq]; exact hF_in_bij z (hWin_sub hWin_z)
    · have hev : (chartAt Euc4 (F_raw z) ∘ F_raw) =ᶠ[𝓝 z]
          (chartAt Euc4 (F_out (collarBlendMap Λ δ T z)) ∘ F_out) ∘ collarBlendMap Λ δ T := by
        rw [hFraw_O₂ z hz₂]
        filter_upwards [hO₂_open.mem_nhds hz₂] with q hq
        exact congrArg _ (hFraw_O₂ q hq)
      rw [hev.fderiv_eq, fderiv_comp z
        (((((mdifferentiable_chart (F_out (collarBlendMap Λ δ T z))).mdifferentiableAt
          (mem_chart_source _ _)).comp (collarBlendMap Λ δ T z)
          ((hF_out_cd.contMDiffAt (hU_out.mem_nhds (hWout_sub hz₂.1.2))).mdifferentiableAt (by simp)))).differentiableAt)
        ((hTb_cd.contDiffAt (hVb_open.mem_nhds hz₂.1.1)).differentiableAt (by simp))]
      exact (hF_out_bij _ (hWout_sub hz₂.1.2)).comp (hTb_bij z hz₂.1.1)
    · have hopen_pos : IsOpen {x : Euc4 | 0 < ‖(euc4ToEuc2Prod x).1‖} :=
        isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
      have hhz3 : (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ := hz₃.1.1
      have hev : (chartAt Euc4 (F_raw z) ∘ F_raw) =ᶠ[𝓝 z]
          (chartAt Euc4 (F_out (outerRadialMap4D_A9 Λ ε_out z)) ∘ F_out) ∘ outerRadialMap4D_A9 Λ ε_out := by
        rw [hFraw_O₃ z hz₃]
        filter_upwards [hO₃_open.mem_nhds hz₃] with q hq
        exact congrArg _ (hFraw_O₃ q hq)
      rw [hev.fderiv_eq, fderiv_comp z
        (((((mdifferentiable_chart (F_out (outerRadialMap4D_A9 Λ ε_out z))).mdifferentiableAt
          (mem_chart_source _ _)).comp (outerRadialMap4D_A9 Λ ε_out z)
          ((hF_out_cd.contMDiffAt (hU_out.mem_nhds (hWout_sub hz₃.1.2))).mdifferentiableAt (by simp)))).differentiableAt)
        (((outerRadialMap4D_A9_contDiffOn Λ ε_out).contDiffAt
          (hopen_pos.mem_nhds (show (0 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ by linarith))).differentiableAt (by simp))]
      exact (hF_out_bij _ (hWout_sub hz₃.1.2)).comp
        (outerRadialMap4D_A9_bijective_fderiv hΛ_pos (by linarith) hε_pos hhz3)
  -- Global injectivity of `F_raw` on `K_all`!
  have hFraw_inj : InjOn F_raw K_all := by
    have hno12 : ∀ x y : Euc4, x ∈ K_all → y ∈ K_all →
        ‖(euc4ToEuc2Prod x).1‖ < 1 - δ → 1 - δ ≤ ‖(euc4ToEuc2Prod y).1‖ →
        ‖(euc4ToEuc2Prod y).1‖ < 1 → F_in x ≠ F_out (collarBlendMap Λ δ T y) := by
      intro x y hx hy hx1 hy1 hy2 hEq
      have hyA : y ∈ A := ⟨hy1, hy2.le, hy.2.2⟩
      have hSx : S (collarBlendMap Λ δ T y) = x := by
        change inv_in (F_out (collarBlendMap Λ δ T y)) = x
        rw [← hEq]; exact hinv_in_l x (hKin_Win ⟨hx.1, by linarith, hx.2.2⟩)
      by_cases hy34 : 1 - 3 * δ / 4 ≤ ‖(euc4ToEuc2Prod y).1‖
      · have hgt := (hS_Tblend_est y hyA).1 hy34
        rw [hSx] at hgt; linarith
      · push Not at hy34
        rw [hTb_in y (by linarith) hy34.le] at hEq
        have hyU : y ∈ U_T := (hVb_sub (hA_Vb hyA)).1.1
        change F_in x = F_out (inv_out (F_in y)) at hEq
        rw [hinv_out_r (F_in y) hyU.2] at hEq
        have hxy := hF_in_inj ⟨hx.1, by linarith, hx.2.2⟩ ⟨hy.1, hy2.le, hy.2.2⟩ hEq
        subst hxy; linarith
    intro x hx y hy hEq
    by_cases hx1 : ‖(euc4ToEuc2Prod x).1‖ < 1 - δ
    · have hFx : F_raw x = F_in x := by simp only [F_raw, hx1, ↓reduceIte]
      by_cases hy1 : ‖(euc4ToEuc2Prod y).1‖ < 1 - δ
      · have hFy : F_raw y = F_in y := by simp only [F_raw, hy1, ↓reduceIte]
        rw [hFx, hFy] at hEq
        exact hF_in_inj ⟨hx.1, by linarith, hx.2.2⟩ ⟨hy.1, by linarith, hy.2.2⟩ hEq
      · by_cases hy2 : ‖(euc4ToEuc2Prod y).1‖ < 1
        · have hFy : F_raw y = F_out (collarBlendMap Λ δ T y) := by simp only [F_raw, hy1, hy2, ↓reduceIte]
          rw [hFx, hFy] at hEq
          exact (hno12 x y hx hy hx1 (not_lt.mp hy1) hy2 hEq).elim
        · have hFy : F_raw y = F_out (outerRadialMap4D_A9 Λ ε_out y) := by simp only [F_raw, hy1, hy2, ↓reduceIte]
          rw [hFx, hFy] at hEq
          have hyge : 1 ≤ ‖(euc4ToEuc2Prod y).1‖ := not_lt.mp hy2
          have hbd := outerRadialProf_A9_bounds hΛ_pos (by linarith) hε_pos hyge
          exact (hDisj x (outerRadialMap4D_A9 Λ ε_out y) hx.1 (by linarith) hx.2.2
            (by rw [outerRadialMap4D_A9_norm_fst hΛ_pos (by linarith) hε_pos (by linarith)]; exact hbd.1)
            (by rw [outerRadialMap4D_A9_norm_fst hΛ_pos (by linarith) hε_pos (by linarith)]; exact hbd.2.trans hy.2.1)
            (by rw [outerRadialMap4D_A9_snd]; exact hy.2.2) hEq).elim
    · by_cases hx2 : ‖(euc4ToEuc2Prod x).1‖ < 1
      · have hFx : F_raw x = F_out (collarBlendMap Λ δ T x) := by simp only [F_raw, hx1, hx2, ↓reduceIte]
        have hxA : x ∈ A := ⟨not_lt.mp hx1, hx2.le, hx.2.2⟩
        by_cases hy1 : ‖(euc4ToEuc2Prod y).1‖ < 1 - δ
        · have hFy : F_raw y = F_in y := by simp only [F_raw, hy1, ↓reduceIte]
          rw [hFx, hFy] at hEq
          exact (hno12 y x hy hx hy1 (not_lt.mp hx1) hx2 hEq.symm).elim
        · by_cases hy2 : ‖(euc4ToEuc2Prod y).1‖ < 1
          · have hFy : F_raw y = F_out (collarBlendMap Λ δ T y) := by simp only [F_raw, hy1, hy2, ↓reduceIte]
            have hyA : y ∈ A := ⟨not_lt.mp hy1, hy2.le, hy.2.2⟩
            rw [hFx, hFy] at hEq
            exact hTb_inj hxA hyA (hFout_injW (hTb_maps x hxA).1.2.1 (hTb_maps y hyA).1.2.1 hEq)
          · have hFy : F_raw y = F_out (outerRadialMap4D_A9 Λ ε_out y) := by simp only [F_raw, hy1, hy2, ↓reduceIte]
            rw [hFx, hFy] at hEq
            have hyge : 1 ≤ ‖(euc4ToEuc2Prod y).1‖ := not_lt.mp hy2
            have hbd := outerRadialProf_A9_bounds hΛ_pos (by linarith) hε_pos hyge
            have hor_Kout : outerRadialMap4D_A9 Λ ε_out y ∈ K_out :=
              ⟨by rw [outerRadialMap4D_A9_norm_fst hΛ_pos (by linarith) hε_pos (by linarith)]; exact hbd.1,
               by rw [outerRadialMap4D_A9_norm_fst hΛ_pos (by linarith) hε_pos (by linarith)]; exact hbd.2.trans hy.2.1,
               by rw [outerRadialMap4D_A9_snd]; exact hy.2.2⟩
            have hEqW := hFout_injW (hTb_maps x hxA).1.2.1 (hKout_Wout hor_Kout) hEq
            have hlt := hTb_lt1 x hxA hx2
            rw [hEqW, outerRadialMap4D_A9_norm_fst hΛ_pos (by linarith) hε_pos (by linarith)] at hlt
            linarith [hbd.1]
      · have hFx : F_raw x = F_out (outerRadialMap4D_A9 Λ ε_out x) := by simp only [F_raw, hx1, hx2, ↓reduceIte]
        have hxge : 1 ≤ ‖(euc4ToEuc2Prod x).1‖ := not_lt.mp hx2
        have hbdx := outerRadialProf_A9_bounds hΛ_pos (by linarith) hε_pos hxge
        have horx_Kout : outerRadialMap4D_A9 Λ ε_out x ∈ K_out :=
          ⟨by rw [outerRadialMap4D_A9_norm_fst hΛ_pos (by linarith) hε_pos (by linarith)]; exact hbdx.1,
           by rw [outerRadialMap4D_A9_norm_fst hΛ_pos (by linarith) hε_pos (by linarith)]; exact hbdx.2.trans hx.2.1,
           by rw [outerRadialMap4D_A9_snd]; exact hx.2.2⟩
        by_cases hy1 : ‖(euc4ToEuc2Prod y).1‖ < 1 - δ
        · have hFy : F_raw y = F_in y := by simp only [F_raw, hy1, ↓reduceIte]
          rw [hFx, hFy] at hEq
          exact (hDisj y (outerRadialMap4D_A9 Λ ε_out x) hy.1 (by linarith) hy.2.2 horx_Kout.1 horx_Kout.2.1 horx_Kout.2.2 hEq.symm).elim
        · by_cases hy2 : ‖(euc4ToEuc2Prod y).1‖ < 1
          · have hFy : F_raw y = F_out (collarBlendMap Λ δ T y) := by simp only [F_raw, hy1, hy2, ↓reduceIte]
            have hyA : y ∈ A := ⟨not_lt.mp hy1, hy2.le, hy.2.2⟩
            rw [hFx, hFy] at hEq
            have hEqW := hFout_injW (hKout_Wout horx_Kout) (hTb_maps y hyA).1.2.1 hEq
            have hlt := hTb_lt1 y hyA hy2
            rw [← hEqW, outerRadialMap4D_A9_norm_fst hΛ_pos (by linarith) hε_pos (by linarith)] at hlt
            linarith [hbdx.1]
          · have hFy : F_raw y = F_out (outerRadialMap4D_A9 Λ ε_out y) := by simp only [F_raw, hy1, hy2, ↓reduceIte]
            rw [hFx, hFy] at hEq
            have hyge : 1 ≤ ‖(euc4ToEuc2Prod y).1‖ := not_lt.mp hy2
            have hbdy := outerRadialProf_A9_bounds hΛ_pos (by linarith) hε_pos hyge
            have hory_Kout : outerRadialMap4D_A9 Λ ε_out y ∈ K_out :=
              ⟨by rw [outerRadialMap4D_A9_norm_fst hΛ_pos (by linarith) hε_pos (by linarith)]; exact hbdy.1,
               by rw [outerRadialMap4D_A9_norm_fst hΛ_pos (by linarith) hε_pos (by linarith)]; exact hbdy.2.trans hy.2.1,
               by rw [outerRadialMap4D_A9_snd]; exact hy.2.2⟩
            exact outerRadialMap4D_A9_injOn hΛ_pos (by linarith) hε_pos
              (show (1 / 2 : ℝ) ≤ ‖(euc4ToEuc2Prod x).1‖ by linarith)
              (show (1 / 2 : ℝ) ≤ ‖(euc4ToEuc2Prod y).1‖ by linarith)
              (hFout_injW (hKout_Wout horx_Kout) (hKout_Wout hory_Kout) hEq)
  -- Step 5: Upgrade to an open neighborhood `W_glued` via `exists_open_diffeo_of_compact_injOn`!
  obtain ⟨W_glued, F_inv, hWg_o, hKall_Wg, hWg_sub, hFg_inj, hFg_open, hFinv_cd, hFinv_l, hFinv_r⟩ :=
    exists_open_diffeo_of_compact_injOn hWraw_open hK_all_cpt hKall_Wraw hFraw_cd hFraw_bij hFraw_inj
  refine ⟨δ, Λ, ε_out, W_glued, F_raw, F_inv, hδ_pos, hδ_le8, hδ_rlo, hΛ_pos, hΛ_le, hε_pos, hε_lt,
    hWg_o, hKall_Wg, hFraw_cd.mono hWg_sub, fun z hz => hFraw_bij z (hWg_sub hz), hFg_inj,
    hFg_open, hFinv_cd, hFinv_l, hFinv_r, ?_, ?_, ?_, ?_⟩
  · intro z _ hzle
    have hlt : ‖(euc4ToEuc2Prod z).1‖ < 1 - δ := by linarith
    simp only [F_raw, hlt, ↓reduceIte]
  · intro z _ hzge
    have h1 : ¬ ‖(euc4ToEuc2Prod z).1‖ < 1 - δ := by linarith
    have h2 : ¬ ‖(euc4ToEuc2Prod z).1‖ < 1 := by linarith
    simp only [F_raw, h1, h2, ↓reduceIte]
    rw [outerRadialMap4D_A9_eq_id hε_pos (by linarith)]
  · intro z hzlo hzlt hv0
    by_cases h1 : ‖(euc4ToEuc2Prod z).1‖ < 1 - δ
    · refine ⟨z, ⟨hzlo, hzlt, by rw [hv0, norm_zero]; exact zero_le_one⟩, ?_⟩
      simp only [F_raw, h1, ↓reduceIte]
    · have hzA : z ∈ A := ⟨not_lt.mp h1, hzlt.le, by rw [hv0, norm_zero]; exact zero_le_one⟩
      have hwUS : collarBlendMap Λ δ T z ∈ U_S := (hTb_maps z hzA).1.2
      have hS_ge_rlo : r_lo ≤ ‖(euc4ToEuc2Prod (S (collarBlendMap Λ δ T z))).1‖ := by
        by_cases h34 : 1 - 3 * δ / 4 ≤ ‖(euc4ToEuc2Prod z).1‖
        · linarith [(hS_Tblend_est z hzA).1 h34, hδ_rlo]
        · push Not at h34
          rw [hTb_in z (by linarith [hzA.1]) h34.le]
          have hzUT : z ∈ U_T := (hVb_sub (hA_Vb hzA)).1.1
          change r_lo ≤ ‖(euc4ToEuc2Prod (inv_in (F_out (inv_out (F_in z))))).1‖
          rw [hinv_out_r (F_in z) hzUT.2, hinv_in_l z hzUT.1]
          exact hzlo
      refine ⟨S (collarBlendMap Λ δ T z), ⟨hS_ge_rlo, (hS_Tblend_est z hzA).2 hzlt hv0⟩, ?_⟩
      simp only [F_raw, h1, hzlt, ↓reduceIte]
      exact hinv_in_r (F_out (collarBlendMap Λ δ T z)) hwUS.2
  · intro z h1 _ _
    have h1' : ¬ ‖(euc4ToEuc2Prod z).1‖ < 1 - δ := by linarith
    have h2' : ¬ ‖(euc4ToEuc2Prod z).1‖ < 1 := by linarith
    simp only [F_raw, h1', h2', ↓reduceIte]

/-- Pointwise radial-derivative positivity: if `T` is a local diffeo fixing `K_seam` and sending
points of `{‖y.1‖ < 1, ‖y.2‖ ≤ 1}` near `z ∈ K_seam` into `{‖w.1‖ < 1}`, then
`0 < ⟪fderiv T z (z.1, 0), (z.1, 0)⟫`. -/
private lemma radial_deriv_pos_of_seam_inward_A9
    {U_T : Set Euc4} {T : Euc4 → Euc4} {z : Euc4}
    (hUT : IsOpen U_T)
    (hSub : {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ = 1 ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1} ⊆ U_T)
    (hT_cd : ContDiffOn ℝ ∞ T U_T)
    (hT_bij : Function.Bijective (fderiv ℝ T z))
    (hT_id : ∀ q : Euc4, ‖(euc4ToEuc2Prod q).1‖ = 1 → ‖(euc4ToEuc2Prod q).2‖ ≤ 1 → T q = q)
    (hz : ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1)
    (hInward : ∀ᶠ y in 𝓝 z, ‖(euc4ToEuc2Prod y).1‖ < 1 → ‖(euc4ToEuc2Prod y).2‖ ≤ 1 →
      ‖(euc4ToEuc2Prod (T y)).1‖ < 1) :
    0 < inner ℝ (fderiv ℝ T z (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)))
      (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)) := by
  let er : Euc4 := euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)
  have her_eq : collarRadUnit z = er := by simp [collarRadUnit, er, hz.1]
  have her_norm : ‖er‖ = 1 := by
    rw [← her_eq]; exact norm_collarRadUnit (norm_ne_zero_iff.mp (by rw [hz.1]; norm_num))
  let a : ℝ := inner ℝ (fderiv ℝ T z er) er
  have ha_ne : a ≠ 0 := by
    intro ha0
    have hw_orth : inner ℝ (fderiv ℝ T z er) (collarRadUnit z) = 0 := by rwa [her_eq]
    have hfix : fderiv ℝ T z (fderiv ℝ T z er) = fderiv ℝ T z er :=
      fderiv_eq_id_on_tangent_of_eq_id_on_S1xD2 hUT zero_lt_one hSub hT_cd hT_id hz hw_orth
    have heq : fderiv ℝ T z er = er := hT_bij.1 hfix
    have h1 : inner ℝ er er = 0 := by dsimp only [a] at ha0; rw [heq] at ha0; exact ha0
    rw [real_inner_self_eq_norm_sq, her_norm, one_pow] at h1
    norm_num at h1
  by_contra hnotpos
  have ha_neg : a < 0 := lt_of_le_of_ne (not_lt.mp hnotpos) ha_ne
  let γ : ℝ → Euc4 := fun s => z - s • er
  have hγ0 : γ 0 = z := by simp [γ]
  have hγ_cont : Continuous γ := continuous_const.sub (continuous_id.smul continuous_const)
  have hγd : HasDerivAt γ (-er) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) z).sub ((hasDerivAt_id' (0 : ℝ)).smul_const er)
    exact h.congr_deriv (by simp)
  have hT_diff : DifferentiableAt ℝ T z :=
    (hT_cd.contDiffAt (hUT.mem_nhds (hSub hz))).differentiableAt (by simp)
  have hcomp : HasDerivAt (fun s => inner ℝ (T (γ s)) er) (-a) 0 := by
    have hT0 : HasFDerivAt T (fderiv ℝ T z) (γ 0) := by rw [hγ0]; exact hT_diff.hasFDerivAt
    have h1 : HasDerivAt (fun s => T (γ s)) (fderiv ℝ T z (-er)) 0 := hT0.comp_hasDerivAt 0 hγd
    have h2 : HasDerivAt (fun s => inner ℝ er (T (γ s))) (inner ℝ er (fderiv ℝ T z (-er))) 0 :=
      (innerSL ℝ er).hasFDerivAt.comp_hasDerivAt 0 h1
    have h3 : HasDerivAt (fun s => inner ℝ (T (γ s)) er) (inner ℝ (fderiv ℝ T z (-er)) er) 0 := by
      simpa only [real_inner_comm] using h2
    exact h3.congr_deriv (by simp [a, map_neg])
  have hslope := hcomp.tendsto_slope_zero_right
  have hev_gt : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < (inner ℝ (T (γ s)) er - inner ℝ (T (γ 0)) er) / s := by
    have h := hslope.eventually (Ioi_mem_nhds (show (0 : ℝ) < -a by linarith))
    filter_upwards [h] with s hs
    simpa [slope_def_field, div_eq_inv_mul] using hs
  have hev_in : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ‖(euc4ToEuc2Prod (γ s)).1‖ < 1 → ‖(euc4ToEuc2Prod (γ s)).2‖ ≤ 1 →
      ‖(euc4ToEuc2Prod (T (γ s))).1‖ < 1 := by
    have hten : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 z) :=
      (hγ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mono_right (by rw [hγ0])
    exact hten.eventually hInward
  have hev_small : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ s < 1 :=
    eventually_nhdsWithin_of_forall (fun s (hs : 0 < s) => hs) |>.and
      (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
  obtain ⟨s, hgt, hin, hs0, hs1⟩ := (hev_gt.and (hev_in.and hev_small)).exists
  have hγs_1 : ‖(euc4ToEuc2Prod (γ s)).1‖ < 1 := by
    have h1 : (euc4ToEuc2Prod (γ s)).1 = (1 - s) • (euc4ToEuc2Prod z).1 := by
      ext i; fin_cases i <;> (simp [γ, er, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2, mkEuc4]; ring)
    rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hz.1, mul_one]; linarith
  have hγs_2 : ‖(euc4ToEuc2Prod (γ s)).2‖ ≤ 1 := by
    have h2 : (euc4ToEuc2Prod (γ s)).2 = (euc4ToEuc2Prod z).2 := by
      ext i; fin_cases i <;> simp [γ, er, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2, mkEuc4]
    rw [h2]; exact hz.2
  have hT_lt1 : ‖(euc4ToEuc2Prod (T (γ s))).1‖ < 1 := hin hγs_1 hγs_2
  have hT0 : inner ℝ (T (γ 0)) er = 1 := by
    rw [hγ0, hT_id z hz.1 hz.2, inner_euc4_er_A9, real_inner_self_eq_norm_sq, hz.1, one_pow]
  have hinner_gt1 : 1 < inner ℝ (T (γ s)) er := by
    rw [hT0] at hgt
    have := (div_pos_iff_of_pos_right hs0).mp hgt; linarith
  have hinner_le : inner ℝ (T (γ s)) er ≤ ‖(euc4ToEuc2Prod (T (γ s))).1‖ := by
    rw [inner_euc4_er_A9]; exact (real_inner_le_norm _ _).trans (by rw [hz.1, mul_one])
  linarith

set_option maxHeartbeats 800000 in
/-- **Universal 4D Annular Seam Gluing (`exists_glued_4d_annulus_seam_A9`)**:
Glues two smooth 4D manifold embeddings `F_in` (on `{r_lo ≤ ‖u‖ ≤ 1, ‖v‖ ≤ 1}`) and `F_out`
(on `{1 ≤ ‖u‖ ≤ r_hi, ‖v‖ ≤ 1}`) that agree identically on `{‖u‖ = 1, ‖v‖ ≤ 1}` and have disjoint
open interior/outer sides into a single `C^∞` diffeomorphism `F_glued` agreeing identically with
`F_in` for `‖u‖ ≤ 1 - 2δ` (`r_lo < 1 - 2δ`) and with `F_out` for `1 + ε_hi ≤ ‖u‖`. -/
theorem exists_glued_4d_annulus_seam_A9
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U_in U_out : Set Euc4} {F_in F_out : Euc4 → M} {r_lo r_hi : ℝ}
    (_hr_lo0 : 0 ≤ r_lo) (hr_lo1 : r_lo < 1) (hr_hi : 1 < r_hi)
    (hU_in : IsOpen U_in) (hU_out : IsOpen U_out)
    (hSub_in : {z : Euc4 | r_lo ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_in)
    (hSub_out : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ r_hi ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_out)
    (hF_in_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_in U_in)
    (hF_in_bij : ∀ z ∈ U_in, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_in z) ∘ F_in) z))
    (hF_in_inj : InjOn F_in {z : Euc4 | r_lo ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
    (hF_out_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out U_out)
    (hF_out_bij : ∀ z ∈ U_out, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z))
    (hF_out_inj : InjOn F_out {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ r_hi ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
    (hSeam : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → F_in z = F_out z)
    (hDisj : ∀ z₁ z₂ : Euc4, r_lo ≤ ‖(euc4ToEuc2Prod z₁).1‖ → ‖(euc4ToEuc2Prod z₁).1‖ < 1 → ‖(euc4ToEuc2Prod z₁).2‖ ≤ 1 →
      1 ≤ ‖(euc4ToEuc2Prod z₂).1‖ → ‖(euc4ToEuc2Prod z₂).1‖ ≤ r_hi → ‖(euc4ToEuc2Prod z₂).2‖ ≤ 1 →
      F_in z₁ ≠ F_out z₂) :
    ∃ (δ ε_hi : ℝ) (W_glued : Set Euc4) (F_glued : Euc4 → M) (F_inv : M → Euc4),
      0 < δ ∧ δ ≤ 1 / 8 ∧ r_lo < 1 - 2 * δ ∧ 0 < ε_hi ∧ 1 + ε_hi < r_hi ∧
      IsOpen W_glued ∧
      {z : Euc4 | r_lo ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ r_hi ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ W_glued ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_glued W_glued ∧
      (∀ z ∈ W_glued, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_glued z) ∘ F_glued) z)) ∧
      InjOn F_glued W_glued ∧
      IsOpen (F_glued '' W_glued) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_inv (F_glued '' W_glued) ∧
      (∀ z ∈ W_glued, F_inv (F_glued z) = z) ∧
      (∀ y ∈ F_glued '' W_glued, F_glued (F_inv y) = y) ∧
      (∀ z ∈ W_glued, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - 2 * δ → F_glued z = F_in z) ∧
      (∀ z ∈ W_glued, 1 + ε_hi ≤ ‖(euc4ToEuc2Prod z).1‖ → F_glued z = F_out z) ∧
      (∀ z : Euc4, r_lo ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < 1 → (euc4ToEuc2Prod z).2 = 0 →
        F_glued z ∈ F_in '' {w : Euc4 | r_lo ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ < 1 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1}) ∧
      (∀ z : Euc4, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ r_hi →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        F_glued z ∈ F_out '' {w : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ r_hi ∧
          ‖(euc4ToEuc2Prod w).2‖ ≤ 1}) := by
  classical
  let K_in : Set Euc4 := {z | r_lo ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  let K_out : Set Euc4 := {z | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ r_hi ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  let K_seam : Set Euc4 := {z | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hnorm4_sq : ∀ z : Euc4, ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := fun z => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, euc2_norm_sq_expand, euc2_norm_sq_expand]
    simp [euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs]; ring
  have hK_out_cpt : IsCompact K_out :=
    Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
        ((isClosed_le (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
          (isClosed_le (continuous_norm.comp euc4SndCLM.continuous) continuous_const)))
      ((Metric.isBounded_closedBall (x := (0 : Euc4)) (r := r_hi + 2)).subset fun z hz => by
        rw [mem_closedBall_zero_iff]
        nlinarith [hnorm4_sq z, norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1,
          norm_nonneg (euc4ToEuc2Prod z).2, hz.2.1, hz.2.2, hr_hi])
  have hK_seam_cpt : IsCompact K_seam :=
    hK_out_cpt.of_isClosed_subset
      ((isClosed_eq (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
        (isClosed_le (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
      (fun z hz => ⟨hz.1.ge, hz.1.le.trans hr_hi.le, hz.2⟩)
  have hK_seam_ne : K_seam.Nonempty := ⟨euc2ProdToEuc4 (torusBaseE0, 0),
    by simp [K_seam, euc4ToEuc2Prod_euc2ProdToEuc4, norm_torusBaseE0]⟩
  obtain ⟨W_out, inv_out, hWout_o, hKout_Wout, hWout_sub, hFout_injW, hFout_open, hinv_out_cd, hinv_out_l, hinv_out_r⟩ :=
    exists_open_diffeo_of_compact_injOn hU_out hK_out_cpt hSub_out hF_out_cd hF_out_bij hF_out_inj
  let U_T : Set Euc4 := U_in ∩ F_in ⁻¹' (F_out '' W_out)
  have hUT_open : IsOpen U_T := hF_in_cd.continuousOn.isOpen_inter_preimage hU_in hFout_open
  have hKseam_UT : K_seam ⊆ U_T := fun z hz =>
    ⟨hSub_in ⟨by linarith [hz.1], hz.1.le, hz.2⟩, by rw [mem_preimage, hSeam z hz.1 hz.2]; exact ⟨z, hKout_Wout ⟨hz.1.ge, hz.1.le.trans hr_hi.le, hz.2⟩, rfl⟩⟩
  let T : Euc4 → Euc4 := inv_out ∘ F_in
  have hT_cd : ContDiffOn ℝ ∞ T U_T := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact hinv_out_cd.comp (hF_in_cd.mono inter_subset_left) (fun z hz => hz.2)
  have hT_id : ∀ z, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → T z = z := fun z h1 h2 => by
    change inv_out (F_in z) = z; rw [hSeam z h1 h2]; exact hinv_out_l z (hKout_Wout ⟨h1.ge, h1.le.trans hr_hi.le, h2⟩)
  have hT_rad_pos : ∀ z ∈ K_seam,
      0 < inner ℝ (fderiv ℝ T z (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)))
        (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)) := fun z hz => by
    have hT_bij : Function.Bijective (fderiv ℝ T z) :=
      bijective_fderiv_inv_comp_A9 hU_in hU_out hWout_o hWout_sub hFout_open hF_in_cd
        (hF_in_bij z (hSub_in ⟨by linarith [hz.1], hz.1.le, hz.2⟩)) hF_out_cd hinv_out_cd hinv_out_l
        (hSub_in ⟨by linarith [hz.1], hz.1.le, hz.2⟩) (hKout_Wout ⟨hz.1.ge, hz.1.le.trans hr_hi.le, hz.2⟩) (hSeam z hz.1 hz.2)
    by_cases hvlt : ‖(euc4ToEuc2Prod z).2‖ < 1
    · refine radial_deriv_pos_of_seam_inward_A9 hUT_open hKseam_UT hT_cd hT_bij hT_id hz ?_
      have hO : IsOpen (U_T ∩ {y : Euc4 | r_lo < ‖(euc4ToEuc2Prod y).1‖} ∩
          T ⁻¹' ({w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < r_hi ∧ ‖(euc4ToEuc2Prod w).2‖ < 1})) :=
        (hT_cd.continuousOn.mono inter_subset_left).isOpen_inter_preimage
          (hUT_open.inter (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)))
          ((isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
            (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
      have hzO : z ∈ U_T ∩ {y : Euc4 | r_lo < ‖(euc4ToEuc2Prod y).1‖} ∩
          T ⁻¹' ({w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < r_hi ∧ ‖(euc4ToEuc2Prod w).2‖ < 1}) :=
        ⟨⟨hKseam_UT hz, by show r_lo < ‖(euc4ToEuc2Prod z).1‖; linarith [hz.1]⟩,
         by rw [mem_preimage, hT_id z hz.1 hz.2]; exact ⟨by linarith [hz.1], hvlt⟩⟩
      filter_upwards [hO.mem_nhds hzO] with y ⟨⟨hyUT, hylo⟩, hyTr, hyTv⟩ hy1 hy2
      by_contra hge
      push Not at hge
      have hEq : F_in y = F_out (T y) := (hinv_out_r (F_in y) hyUT.2).symm
      exact hDisj y (T y) (le_of_lt hylo) hy1 hy2 hge hyTr.le hyTv.le hEq
    · let er : Euc4 := euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)
      have her_eq : collarRadUnit z = er := by simp [collarRadUnit, er, hz.1]
      have her_norm : ‖er‖ = 1 := by
        rw [← her_eq]; exact norm_collarRadUnit (norm_ne_zero_iff.mp (by rw [hz.1]; norm_num))
      have ha_ne : inner ℝ (fderiv ℝ T z er) er ≠ 0 := by
        intro ha0
        have hw_orth : inner ℝ (fderiv ℝ T z er) (collarRadUnit z) = 0 := by rwa [her_eq]
        have hfix : fderiv ℝ T z (fderiv ℝ T z er) = fderiv ℝ T z er :=
          fderiv_eq_id_on_tangent_of_eq_id_on_S1xD2 hUT_open zero_lt_one hKseam_UT hT_cd hT_id hz hw_orth
        have heq : fderiv ℝ T z er = er := hT_bij.1 hfix
        have h1 : inner ℝ er er = 0 := by rw [heq] at ha0; exact ha0
        rw [real_inner_self_eq_norm_sq, her_norm, one_pow] at h1; norm_num at h1
      let γ : ℝ → Euc4 := fun s => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, s • (euc4ToEuc2Prod z).2)
      have hγ1 : γ 1 = z := by simp [γ, euc2ProdToEuc4_euc4ToEuc2Prod]
      have hγ_mem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ K_seam := fun s hs =>
        ⟨by simp [γ, euc4ToEuc2Prod_euc2ProdToEuc4, hz.1],
         by simp [γ, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
            nlinarith [hs.2, hz.2, norm_nonneg (euc4ToEuc2Prod z).2]⟩
      have hγ_pos : ∀ s ∈ Ico (0 : ℝ) 1, 0 < inner ℝ (fderiv ℝ T (γ s) er) er := fun s hs => by
        have hzs : γ s ∈ K_seam := hγ_mem s ⟨hs.1, hs.2.le⟩
        have hvlt_s : ‖(euc4ToEuc2Prod (γ s)).2‖ < 1 := by
          simp [γ, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
          nlinarith [hs.2, hz.2, norm_nonneg (euc4ToEuc2Prod z).2]
        have hT_bij_s : Function.Bijective (fderiv ℝ T (γ s)) :=
          bijective_fderiv_inv_comp_A9 hU_in hU_out hWout_o hWout_sub hFout_open hF_in_cd
            (hF_in_bij (γ s) (hSub_in ⟨by linarith [hzs.1], hzs.1.le, hzs.2⟩)) hF_out_cd hinv_out_cd hinv_out_l
            (hSub_in ⟨by linarith [hzs.1], hzs.1.le, hzs.2⟩) (hKout_Wout ⟨hzs.1.ge, hzs.1.le.trans hr_hi.le, hzs.2⟩) (hSeam (γ s) hzs.1 hzs.2)
        have hres := radial_deriv_pos_of_seam_inward_A9 hUT_open hKseam_UT hT_cd hT_bij_s hT_id hzs (by
          have hO : IsOpen (U_T ∩ {y : Euc4 | r_lo < ‖(euc4ToEuc2Prod y).1‖} ∩
              T ⁻¹' ({w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < r_hi ∧ ‖(euc4ToEuc2Prod w).2‖ < 1})) :=
            (hT_cd.continuousOn.mono inter_subset_left).isOpen_inter_preimage
              (hUT_open.inter (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)))
              ((isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
                (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
          have hzO : γ s ∈ U_T ∩ {y : Euc4 | r_lo < ‖(euc4ToEuc2Prod y).1‖} ∩
              T ⁻¹' ({w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < r_hi ∧ ‖(euc4ToEuc2Prod w).2‖ < 1}) :=
            ⟨⟨hKseam_UT hzs, by show r_lo < ‖(euc4ToEuc2Prod (γ s)).1‖; linarith [hzs.1]⟩,
             by rw [mem_preimage, hT_id (γ s) hzs.1 hzs.2]; exact ⟨by linarith [hzs.1], hvlt_s⟩⟩
          filter_upwards [hO.mem_nhds hzO] with y ⟨⟨hyUT, hylo⟩, hyTr, hyTv⟩ hy1 hy2
          by_contra hge; push Not at hge
          exact hDisj y (T y) (le_of_lt hylo) hy1 hy2 hge hyTr.le hyTv.le (hinv_out_r (F_in y) hyUT.2).symm)
        simpa [γ, er, euc4ToEuc2Prod_euc2ProdToEuc4] using hres
      have hcont_g : ContinuousAt (fun s : ℝ => inner ℝ (fderiv ℝ T (γ s) er) er) 1 := by
        have hγc : Continuous γ := euc2ProdToEuc4CLM.continuous.comp
          (continuous_const.prodMk (continuous_id.smul continuous_const))
        have hfd_c : ContinuousAt (fderiv ℝ T) z :=
          (hT_cd.continuousOn_fderiv_of_isOpen hUT_open (by simp)).continuousAt (hUT_open.mem_nhds (hKseam_UT hz))
        have hfd_c' : ContinuousAt (fderiv ℝ T) (γ 1) := by rw [hγ1]; exact hfd_c
        have hfd_γ : ContinuousAt (fun s : ℝ => fderiv ℝ T (γ s)) 1 := hfd_c'.comp hγc.continuousAt
        exact ((ContinuousLinearMap.apply ℝ Euc4 er).continuous.continuousAt.comp hfd_γ).inner continuousAt_const
      have hge0 : 0 ≤ inner ℝ (fderiv ℝ T z er) er := by
        have hseq : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
          have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
            have := (tendsto_add_atTop_iff_nat 1).mpr h0
            refine this.congr fun n => ?_
            push_cast; ring
          simpa using tendsto_const_nhds.sub h2
        have htend : Tendsto (fun n : ℕ => inner ℝ (fderiv ℝ T (γ (1 - 1 / ((n : ℝ) + 2))) er) er)
            atTop (𝓝 (inner ℝ (fderiv ℝ T z er) er)) := by
          have h := hcont_g.tendsto.comp hseq
          rw [hγ1] at h
          exact h
        exact ge_of_tendsto' htend fun n => (hγ_pos (1 - 1 / ((n : ℝ) + 2)) ⟨by
          have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hle1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one hpos2]; linarith
          linarith, by
          have hpos2 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          linarith⟩).le
      exact lt_of_le_of_ne hge0 ha_ne.symm
  -- Compact minimum `c_min > 0` of radial derivative on `K_seam`:
  let radFn : Euc4 → ℝ := fun z =>
    inner ℝ (fderiv ℝ T z (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)))
      (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0))
  have hrad_cont : ContinuousOn radFn K_seam := by
    have hfd_c : ContinuousOn (fderiv ℝ T) K_seam :=
      (hT_cd.continuousOn_fderiv_of_isOpen hUT_open (by simp)).mono hKseam_UT
    have her_c : Continuous (fun z : Euc4 => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)) :=
      euc2ProdToEuc4CLM.continuous.comp (euc4FstCLM.continuous.prodMk continuous_const)
    exact (hfd_c.clm_apply her_c.continuousOn).inner her_c.continuousOn
  obtain ⟨z_min, hz_min, hmin⟩ := hK_seam_cpt.exists_isMinOn hK_seam_ne hrad_cont
  let c_min : ℝ := radFn z_min
  have hcmin_pos : 0 < c_min := hT_rad_pos z_min hz_min
  let α : ℝ := min (c_min / 2) (1 / 2)
  have hα_pos : 0 < α := lt_min (half_pos hcmin_pos) (by norm_num)
  have hα_le1 : α ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let ε₀ : ℝ := min ((r_hi - 1) / 2) (1 / 4)
  have hε₀_pos : 0 < ε₀ := lt_min (by linarith) (by norm_num)
  have hε₀_lt : 1 + ε₀ < r_hi := by linarith [min_le_left ((r_hi - 1) / 2) (1 / 4)]
  -- Precompose `F_out` with `outerRadialMap4D_A9 α ε₀` so radial derivative becomes `≥ 2`!
  let Φ₀ : Euc4 → Euc4 := outerRadialMap4D_A9 α ε₀
  let U_out' : Set Euc4 := {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖} ∩ Φ₀ ⁻¹' U_out
  have hUout'_open : IsOpen U_out' :=
    ((outerRadialMap4D_A9_contDiffOn α ε₀).continuousOn.mono (t := {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖})
      (fun z (hz : 1 / 2 < ‖(euc4ToEuc2Prod z).1‖) => show (0 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ by linarith)).isOpen_inter_preimage
      (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)) hU_out
  have hΦ₀_Kout : MapsTo Φ₀ K_out K_out := fun z hz => by
    have hbd := outerRadialProf_A9_bounds hα_pos hα_le1 hε₀_pos hz.1
    exact ⟨by rw [outerRadialMap4D_A9_norm_fst hα_pos hα_le1 hε₀_pos (by linarith [hz.1])]; exact hbd.1,
           by rw [outerRadialMap4D_A9_norm_fst hα_pos hα_le1 hε₀_pos (by linarith [hz.1])]; exact hbd.2.trans hz.2.1,
           by rw [outerRadialMap4D_A9_snd]; exact hz.2.2⟩
  have hSub_out' : K_out ⊆ U_out' := fun z hz => ⟨show (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ by linarith [hz.1], hSub_out (hΦ₀_Kout hz)⟩
  let F_out' : Euc4 → M := F_out ∘ Φ₀
  have hFout'_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out' U_out' :=
    hF_out_cd.comp ((outerRadialMap4D_A9_contDiffOn α ε₀).mono
      (fun z hz => show (0 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ by linarith [show (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ from hz.1])).contMDiffOn
      (fun z hz => hz.2)
  have hFout'_bij : ∀ z ∈ U_out', Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out' z) ∘ F_out') z) := fun z hz => by
    have hopen_pos : IsOpen {x : Euc4 | 0 < ‖(euc4ToEuc2Prod x).1‖} :=
      isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
    have hhz1 : (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ := hz.1
    have hΦ₀_diff : DifferentiableAt ℝ Φ₀ z :=
      ((outerRadialMap4D_A9_contDiffOn α ε₀).contDiffAt
        (hopen_pos.mem_nhds (show (0 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ by linarith))).differentiableAt (by simp)
    have hFo_diff : DifferentiableAt ℝ (chartAt Euc4 (F_out (Φ₀ z)) ∘ F_out) (Φ₀ z) :=
      ((((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := F_out (Φ₀ z))).contMDiffAt
        ((chartAt Euc4 (F_out (Φ₀ z))).open_source.mem_nhds (mem_chart_source _ (F_out (Φ₀ z))))).comp (Φ₀ z)
        (hF_out_cd.contMDiffAt (hU_out.mem_nhds hz.2))).mdifferentiableAt (by simp)).differentiableAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F_out (Φ₀ z)) ∘ F_out) ∘ Φ₀) z)
    rw [fderiv_comp z hFo_diff hΦ₀_diff]
    change Function.Bijective (⇑(fderiv ℝ (chartAt Euc4 (F_out (Φ₀ z)) ∘ F_out) (Φ₀ z)) ∘ ⇑(fderiv ℝ Φ₀ z))
    exact (hF_out_bij (Φ₀ z) hz.2).comp (outerRadialMap4D_A9_bijective_fderiv hα_pos hα_le1 hε₀_pos hhz1)
  have hFout'_inj : InjOn F_out' K_out := fun x hx y hy hEq =>
    outerRadialMap4D_A9_injOn hα_pos hα_le1 hε₀_pos
      (show (1 / 2 : ℝ) ≤ ‖(euc4ToEuc2Prod x).1‖ by linarith [hx.1])
      (show (1 / 2 : ℝ) ≤ ‖(euc4ToEuc2Prod y).1‖ by linarith [hy.1])
      (hF_out_inj (hΦ₀_Kout hx) (hΦ₀_Kout hy) hEq)
  have hSeam' : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → F_in z = F_out' z := fun z h1 h2 => by
    change F_in z = F_out (Φ₀ z)
    dsimp only [Φ₀]; rw [outerRadialMap4D_A9_eq_self_on_unit hε₀_pos h1]; exact hSeam z h1 h2
  have hDisj' : ∀ z₁ z₂ : Euc4, r_lo ≤ ‖(euc4ToEuc2Prod z₁).1‖ → ‖(euc4ToEuc2Prod z₁).1‖ < 1 → ‖(euc4ToEuc2Prod z₁).2‖ ≤ 1 →
      1 ≤ ‖(euc4ToEuc2Prod z₂).1‖ → ‖(euc4ToEuc2Prod z₂).1‖ ≤ r_hi → ‖(euc4ToEuc2Prod z₂).2‖ ≤ 1 →
      F_in z₁ ≠ F_out' z₂ := fun z₁ z₂ hlo h1 h2 h3 h4 h5 => by
    have hmem := hΦ₀_Kout ⟨h3, h4, h5⟩
    exact hDisj z₁ (Φ₀ z₂) hlo h1 h2 hmem.1 hmem.2.1 hmem.2.2
  have hRadGe2' : ∀ (W_out' : Set Euc4) (inv_out' : M → Euc4),
      IsOpen W_out' → K_out ⊆ W_out' → (∀ z ∈ W_out', inv_out' (F_out' z) = z) →
      ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      2 ≤ inner ℝ (fderiv ℝ (inv_out' ∘ F_in) z (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)))
        (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)) := by
    intro W_out' inv_out' hWo' hKo' hinv' z h1 h2
    have hzK : z ∈ K_seam := ⟨h1, h2⟩
    let er : Euc4 := euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)
    have her_eq : collarRadUnit z = er := by simp [collarRadUnit, er, h1]
    have her_norm : ‖er‖ = 1 := by
      rw [← her_eq]; exact norm_collarRadUnit (norm_ne_zero_iff.mp (by rw [h1]; norm_num))
    -- Near `z`, `Φ₀ ∘ (inv_out' ∘ F_in) = T`!
    -- Specifically, `F_out' '' W_out'` is open (Wait: we have `W_out' ∩ Φ₀⁻¹' W_out` open containing `z`!).
    -- Actually, we can get `inv_out' ∘ F_in` differentiable at `z` directly since `F_out'` is a local diffeo at `z`:
    -- Wait: we only know `hinv' : ∀ w ∈ W_out', inv_out' (F_out' w) = w`!
    -- Even better: `F_out'` maps an open neighborhood `W₀' ⊆ W_out'` of `z` diffeomorphically onto an open neighborhood of `F_out' z = F_in z`!
    -- Let's apply `exists_open_diffeo_of_compact_injOn`? No, we already have `T = inv_out ∘ F_in`!
    -- Look: `F_out' (q) = F_out (Φ₀ q)`, so for `q ∈ W_out' ∩ Φ₀⁻¹' W_out`, `inv_out' (F_out (Φ₀ q)) = q`,
    -- i.e. on an open neighborhood of `z` where `Φ₀` is invertible (`Φ₀_inv`), `inv_out' ∘ F_in = Φ₀_inv ∘ T`!!
    -- Wait: `Φ₀ = collarLinMap α` on `B := {x | 1 - ε₀/4 < ‖x.1‖ < 1 + ε₀/4}`!
    -- And `collarLinMap α` has EXPLICIT inverse `collarLinMap α⁻¹` near `K_seam`!
    -- Check: `1 + α * ((1 + α⁻¹ * (r - 1)) - 1) = r`!
    -- So on `N_z := {q | 1 - ε₀/4 < ‖q.1‖ < 1 + ε₀/4} ∩ (collarLinMap α⁻¹)⁻¹' W_out'`, `Φ₀ (collarLinMap α⁻¹ w) = w`!
    -- Hence for `q` near `z` with `T q ∈ N_z`, `F_out' (collarLinMap α⁻¹ (T q)) = F_out (Φ₀ (collarLinMap α⁻¹ (T q))) = F_out (T q) = F_in q`,
    -- so `inv_out' (F_in q) = collarLinMap α⁻¹ (T q)`!!
    -- OH!! THAT IS LITERALLY 10 LINES AND ZERO EXTRA INVERSES!!
    let ψ : Euc4 → Euc4 := collarLinMap α⁻¹
    have hψ_id : ∀ x, ‖(euc4ToEuc2Prod x).1‖ = 1 → ψ x = x := fun x hx1 => by
      simp [ψ, collarLinMap, hx1, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hψ_cd : ContDiffOn ℝ ∞ ψ {x : Euc4 | 0 < ‖(euc4ToEuc2Prod x).1‖} := by
      intro x hx
      have hne : (euc4ToEuc2Prod x).1 ≠ 0 := norm_ne_zero_iff.mp hx.ne'
      have hn : ContDiffAt ℝ ∞ (fun y : Euc4 => ‖(euc4ToEuc2Prod y).1‖) x :=
        (contDiffAt_norm ℝ hne).comp x euc4FstCLM.contDiff.contDiffAt
      exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp x
        (((((contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_const.sub hn))).mul
          (hn.inv hx.ne'))).smul euc4FstCLM.contDiff.contDiffAt).prodMk
          euc4SndCLM.contDiff.contDiffAt)).contDiffWithinAt
    have hΦ₀_ψ_ev : ∀ᶠ w in 𝓝 z, Φ₀ (ψ w) = w ∧ ψ w ∈ W_out' := by
      let S₁ : Set Euc4 := {w | 1 - α * ε₀ / 4 < ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ < 1 + α * ε₀ / 4}
      have hS₁_o : IsOpen S₁ :=
        (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
          (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const)
      have hzS₁ : z ∈ S₁ := ⟨by rw [h1]; nlinarith [hα_pos, hε₀_pos], by rw [h1]; nlinarith [hα_pos, hε₀_pos]⟩
      have hS₂_o : IsOpen ({w : Euc4 | 0 < ‖(euc4ToEuc2Prod w).1‖} ∩ ψ ⁻¹' W_out') :=
        hψ_cd.continuousOn.isOpen_inter_preimage
          (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)) hWo'
      have hzS₂ : z ∈ {w : Euc4 | 0 < ‖(euc4ToEuc2Prod w).1‖} ∩ ψ ⁻¹' W_out' :=
        ⟨by show (0 : ℝ) < ‖(euc4ToEuc2Prod z).1‖; linarith [h1],
         by rw [mem_preimage, hψ_id z h1]; exact hKo' ⟨h1.ge, h1.le.trans hr_hi.le, h2⟩⟩
      filter_upwards [(hS₁_o.inter hS₂_o).mem_nhds ⟨hzS₁, hzS₂⟩] with w ⟨⟨hwlo, hwhi⟩, hwpos, hψW⟩
      have hwpos' : (0 : ℝ) < ‖(euc4ToEuc2Prod w).1‖ := hwpos
      have hlin_eq : 1 - α⁻¹ * (1 - ‖(euc4ToEuc2Prod w).1‖) = 1 + α⁻¹ * (‖(euc4ToEuc2Prod w).1‖ - 1) := by ring
      have hψ_rad : 0 < 1 - α⁻¹ * (1 - ‖(euc4ToEuc2Prod w).1‖) := by
        rw [hlin_eq]
        have h1' : -(ε₀ / 4) < α⁻¹ * (‖(euc4ToEuc2Prod w).1‖ - 1) := by
          rw [lt_inv_mul_iff₀ hα_pos]; nlinarith
        linarith [min_le_right ((r_hi - 1) / 2) (1 / 4)]
      have hψ_rad_hi : 1 - α⁻¹ * (1 - ‖(euc4ToEuc2Prod w).1‖) ≤ 1 + ε₀ / 4 := by
        rw [hlin_eq]
        have h1' : α⁻¹ * (‖(euc4ToEuc2Prod w).1‖ - 1) < ε₀ / 4 := by
          rw [inv_mul_lt_iff₀ hα_pos]; nlinarith
        linarith
      have hψ_norm : ‖(euc4ToEuc2Prod (ψ w)).1‖ = 1 - α⁻¹ * (1 - ‖(euc4ToEuc2Prod w).1‖) := by
        simp only [ψ, collarLinMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
          abs_mul, abs_inv, abs_of_pos hψ_rad, abs_of_pos hwpos', mul_assoc, inv_mul_cancel₀ hwpos'.ne', mul_one]
      refine ⟨?_, hψW⟩
      rw [show Φ₀ (ψ w) = collarLinMap α (ψ w) from outerRadialMap4D_A9_eq_collarLin hε₀_pos (by rw [hψ_norm]; exact hψ_rad_hi)]
      apply euc4HomeoEuc2Prod.injective
      change euc4ToEuc2Prod (collarLinMap α (ψ w)) = euc4ToEuc2Prod w
      simp only [collarLinMap, ψ, euc4ToEuc2Prod_euc2ProdToEuc4]
      apply Prod.ext
      · rw [show ‖((1 - α⁻¹ * (1 - ‖(euc4ToEuc2Prod w).1‖)) * ‖(euc4ToEuc2Prod w).1‖⁻¹) • (euc4ToEuc2Prod w).1‖ =
            1 - α⁻¹ * (1 - ‖(euc4ToEuc2Prod w).1‖) by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hψ_rad, abs_of_pos hwpos',
            mul_assoc, inv_mul_cancel₀ hwpos'.ne', mul_one]]
        rw [smul_smul]
        have hscal : (1 - α * (1 - (1 - α⁻¹ * (1 - ‖(euc4ToEuc2Prod w).1‖)))) *
            (1 - α⁻¹ * (1 - ‖(euc4ToEuc2Prod w).1‖))⁻¹ *
            ((1 - α⁻¹ * (1 - ‖(euc4ToEuc2Prod w).1‖)) * ‖(euc4ToEuc2Prod w).1‖⁻¹) = 1 := by
          have h1' : 1 - α * (1 - (1 - α⁻¹ * (1 - ‖(euc4ToEuc2Prod w).1‖))) = ‖(euc4ToEuc2Prod w).1‖ := by
            rw [sub_sub_cancel, ← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul]; ring
          rw [h1', mul_assoc, inv_mul_cancel_left₀ hψ_rad.ne', mul_inv_cancel₀ hwpos'.ne']
        rw [hscal, one_smul]
      · rfl
    have hev_eq : (inv_out' ∘ F_in) =ᶠ[𝓝 z] (ψ ∘ T) := by
      have hT_cont : ContinuousAt T z := (hT_cd.contDiffAt (hUT_open.mem_nhds (hKseam_UT hzK))).continuousAt
      have h1 : ∀ᶠ q in 𝓝 z, Φ₀ (ψ (T q)) = T q ∧ ψ (T q) ∈ W_out' := by
        have := hT_cont.tendsto.eventually (by rwa [hT_id z h1 h2] : ∀ᶠ w in 𝓝 (T z), Φ₀ (ψ w) = w ∧ ψ w ∈ W_out')
        exact this
      filter_upwards [h1, hUT_open.mem_nhds (hKseam_UT hzK)] with q ⟨hΦψ, hψW⟩ hqUT
      change inv_out' (F_in q) = ψ (T q)
      have hFq : F_in q = F_out' (ψ (T q)) := by
        change F_in q = F_out (Φ₀ (ψ (T q)))
        rw [hΦψ]; exact (hinv_out_r (F_in q) hqUT.2).symm
      rw [hFq, hinv' (ψ (T q)) hψW]
    have hΦ₀_ψ_comp : (Φ₀ ∘ (inv_out' ∘ F_in)) =ᶠ[𝓝 z] T := by
      have hT_cont : ContinuousAt T z := (hT_cd.contDiffAt (hUT_open.mem_nhds (hKseam_UT hzK))).continuousAt
      have h1 : ∀ᶠ q in 𝓝 z, Φ₀ (ψ (T q)) = T q :=
        (hT_cont.tendsto.eventually (by rwa [hT_id z h1 h2] : ∀ᶠ w in 𝓝 (T z), Φ₀ (ψ w) = w ∧ ψ w ∈ W_out')).mono
          (fun _ h => h.1)
      filter_upwards [hev_eq, h1] with q hq1 hq2
      change Φ₀ ((inv_out' ∘ F_in) q) = T q
      rw [hq1]; exact hq2
    have hψ_diff : DifferentiableAt ℝ ψ z :=
      (hψ_cd.contDiffAt ((isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).mem_nhds
        (show (0 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ by linarith [h1]))).differentiableAt (by simp)
    have hT_diff : DifferentiableAt ℝ T z :=
      (hT_cd.contDiffAt (hUT_open.mem_nhds (hKseam_UT hzK))).differentiableAt (by simp)
    have hψ_diff' : DifferentiableAt ℝ ψ (T z) := by rw [hT_id z h1 h2]; exact hψ_diff
    have hinv'_diff : DifferentiableAt ℝ (inv_out' ∘ F_in) z :=
      (hψ_diff'.comp z hT_diff).congr_of_eventuallyEq hev_eq
    have hΦ₀_diff : DifferentiableAt ℝ Φ₀ z :=
      ((outerRadialMap4D_A9_contDiffOn α ε₀).contDiffAt
        ((isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).mem_nhds
          (show (0 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ by linarith [h1]))).differentiableAt (by simp)
    have hfd_comp := hΦ₀_ψ_comp.fderiv_eq (𝕜 := ℝ)
    have hval_z : (inv_out' ∘ F_in) z = z := by
      rw [hev_eq.eq_of_nhds]; change ψ (T z) = z; rw [hT_id z h1 h2, hψ_id z h1]
    rw [fderiv_comp z (by rwa [hval_z]) hinv'_diff, hval_z] at hfd_comp
    -- Evaluate `inner (fderiv Φ₀ z v) er = α * inner v er` for `v := fderiv (inv_out' ∘ F_in) z er`:
    let v : Euc4 := fderiv ℝ (inv_out' ∘ F_in) z er
    have hΦ₀_er : fderiv ℝ Φ₀ z er = α • er := by
      have h := outerRadialMap4D_A9_fderiv_rad hα_pos hα_le1 hε₀_pos (show 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ by linarith [h1])
      rw [h1, outerRadialProf_A9_deriv_one hε₀_pos] at h
      convert h using 1
      apply euc4HomeoEuc2Prod.injective
      change euc4ToEuc2Prod (α • er) = euc4ToEuc2Prod (euc2ProdToEuc4 (α • (euc4ToEuc2Prod z).1, 0))
      apply Prod.ext <;> (ext i; fin_cases i <;> simp [er, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2, mkEuc4])
    let v_perp : Euc4 := v - (inner ℝ v er) • er
    have hv_orth : inner ℝ v_perp (collarRadUnit z) = 0 := by
      rw [her_eq]; dsimp [v_perp]
      rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, her_norm]; simp
    have hΦ₀_perp : fderiv ℝ Φ₀ z v_perp = v_perp :=
      fderiv_eq_id_on_tangent_of_eq_id_on_S1xD2
        (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)) zero_lt_one
        (fun q hq => show (0 : ℝ) < ‖(euc4ToEuc2Prod q).1‖ by linarith [hq.1])
        (outerRadialMap4D_A9_contDiffOn α ε₀)
        (fun q hq1 _ => outerRadialMap4D_A9_eq_self_on_unit hε₀_pos hq1) hzK hv_orth
    have hΦ₀_v_in : inner ℝ (fderiv ℝ Φ₀ z v) er = α * inner ℝ v er := by
      conv_lhs => rw [show v = (inner ℝ v er) • er + v_perp by dsimp [v_perp]; abel]
      rw [map_add, map_smul, hΦ₀_er, hΦ₀_perp, inner_add_left, inner_smul_left, inner_smul_left,
        show inner ℝ v_perp er = 0 from her_eq ▸ hv_orth, add_zero,
        real_inner_self_eq_norm_sq, her_norm, one_pow]
      simp only [RCLike.conj_to_real, mul_one]; ring
    have hcomp_in : inner ℝ (fderiv ℝ Φ₀ z v) er = radFn z := by
      have h := congrArg (fun L : Euc4 →L[ℝ] Euc4 => inner ℝ (L er) er) hfd_comp
      simpa [v, radFn, er] using h
    have hge_cmin : c_min ≤ α * inner ℝ v er := by
      rw [← hΦ₀_v_in, hcomp_in]; exact hmin hzK
    have h2α : 2 * α ≤ c_min := by linarith [min_le_left (c_min / 2) (1 / 2)]
    nlinarith [hα_pos]
  -- Apply `exists_glued_4d_seam_scaled_A9` to `F_in` and `F_out'`!
  obtain ⟨δ, Λ, ε_out, W_glued, F_glued, F_inv, hδ0, hδ8, hδ_rlo, hΛ0, hΛ2, hε0, hεlt,
    hWg_o, hKall_Wg, hFg_cd, hFg_bij, hFg_inj, hFg_open, hFinv_cd, hFinv_l, hFinv_r,
    hEq_in, hEq_out', hCore_in, hOut_form⟩ :=
    exists_glued_4d_seam_scaled_A9 _hr_lo0 hr_lo1 hr_hi hU_in hUout'_open hSub_in hSub_out'
      hF_in_cd hF_in_bij hF_in_inj hFout'_cd hFout'_bij hFout'_inj hSeam' hDisj' hRadGe2'
  let ε_hi : ℝ := max ε₀ ε_out
  refine ⟨δ, ε_hi, W_glued, F_glued, F_inv, hδ0, hδ8, hδ_rlo, lt_max_of_lt_left hε₀_pos,
    by dsimp [ε_hi]; rw [add_max]; exact max_lt hε₀_lt hεlt,
    hWg_o, hKall_Wg, hFg_cd, hFg_bij, hFg_inj, hFg_open, hFinv_cd, hFinv_l, hFinv_r,
    hEq_in, ?_, hCore_in, ?_⟩
  · intro z hzW hzge
    have h1 : 1 + ε_out ≤ ‖(euc4ToEuc2Prod z).1‖ := by linarith [le_max_right ε₀ ε_out]
    have h2 : 1 + 3 * ε₀ / 4 ≤ ‖(euc4ToEuc2Prod z).1‖ := by linarith [le_max_left ε₀ ε_out, hε₀_pos]
    rw [hEq_out' z hzW h1]
    change F_out (Φ₀ z) = F_out z
    dsimp only [Φ₀]; rw [outerRadialMap4D_A9_eq_id hε₀_pos h2]
  · intro z h1 h2 h3
    rw [hOut_form z h1 h2 h3]
    have hbd1 := outerRadialProf_A9_bounds hΛ0 (by linarith) hε0 h1
    have hmem1 : outerRadialMap4D_A9 Λ ε_out z ∈ K_out :=
      ⟨by rw [outerRadialMap4D_A9_norm_fst hΛ0 (by linarith) hε0 (by linarith)]; exact hbd1.1,
       by rw [outerRadialMap4D_A9_norm_fst hΛ0 (by linarith) hε0 (by linarith)]; exact hbd1.2.trans h2,
       by rw [outerRadialMap4D_A9_snd]; exact h3⟩
    exact ⟨Φ₀ (outerRadialMap4D_A9 Λ ε_out z), hΦ₀_Kout hmem1, rfl⟩

/-- Disk-to-annulus specialization (`r_lo = 0`) of `exists_glued_4d_annulus_seam_A9`. -/
theorem exists_glued_4d_seam_A9
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U_in U_out : Set Euc4} {F_in F_out : Euc4 → M} {r_hi : ℝ}
    (hr_hi : 1 < r_hi)
    (hU_in : IsOpen U_in) (hU_out : IsOpen U_out)
    (hSub_in : {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_in)
    (hSub_out : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ r_hi ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_out)
    (hF_in_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_in U_in)
    (hF_in_bij : ∀ z ∈ U_in, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_in z) ∘ F_in) z))
    (hF_in_inj : InjOn F_in {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
    (hF_out_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out U_out)
    (hF_out_bij : ∀ z ∈ U_out, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z))
    (hF_out_inj : InjOn F_out {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ r_hi ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
    (hSeam : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → F_in z = F_out z)
    (hDisj : ∀ z₁ z₂ : Euc4, ‖(euc4ToEuc2Prod z₁).1‖ < 1 → ‖(euc4ToEuc2Prod z₁).2‖ ≤ 1 →
      1 ≤ ‖(euc4ToEuc2Prod z₂).1‖ → ‖(euc4ToEuc2Prod z₂).1‖ ≤ r_hi → ‖(euc4ToEuc2Prod z₂).2‖ ≤ 1 →
      F_in z₁ ≠ F_out z₂) :
    ∃ (δ ε_hi : ℝ) (W_glued : Set Euc4) (F_glued : Euc4 → M) (F_inv : M → Euc4),
      0 < δ ∧ δ ≤ 1 / 8 ∧ 0 < ε_hi ∧ 1 + ε_hi < r_hi ∧
      IsOpen W_glued ∧
      {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ r_hi ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ W_glued ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_glued W_glued ∧
      (∀ z ∈ W_glued, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_glued z) ∘ F_glued) z)) ∧
      InjOn F_glued W_glued ∧
      IsOpen (F_glued '' W_glued) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_inv (F_glued '' W_glued) ∧
      (∀ z ∈ W_glued, F_inv (F_glued z) = z) ∧
      (∀ y ∈ F_glued '' W_glued, F_glued (F_inv y) = y) ∧
      (∀ z ∈ W_glued, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - 2 * δ → F_glued z = F_in z) ∧
      (∀ z ∈ W_glued, 1 + ε_hi ≤ ‖(euc4ToEuc2Prod z).1‖ → F_glued z = F_out z) ∧
      (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ < 1 → (euc4ToEuc2Prod z).2 = 0 →
        F_glued z ∈ F_in '' {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 1 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1}) ∧
      (∀ z : Euc4, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ r_hi →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        F_glued z ∈ F_out '' {w : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ r_hi ∧
          ‖(euc4ToEuc2Prod w).2‖ ≤ 1}) := by
  obtain ⟨δ, ε_hi, W_glued, F_glued, F_inv, hδ0, hδ8, _, hε0, hεlt,
    hWg_o, hKall_Wg, hFg_cd, hFg_bij, hFg_inj, hFg_open, hFinv_cd, hFinv_l, hFinv_r,
    hEq_in, hEq_out, hCore_in, hOut_in⟩ :=
    exists_glued_4d_annulus_seam_A9 (r_lo := 0) le_rfl zero_lt_one hr_hi hU_in hU_out
      (fun z hz => hSub_in ⟨hz.2.1, hz.2.2⟩) hSub_out hF_in_cd hF_in_bij
      (hF_in_inj.mono (show {z : Euc4 | (0 : ℝ) ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆
        {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} from fun _ hz => ⟨hz.2.1, hz.2.2⟩))
      hF_out_cd hF_out_bij hF_out_inj hSeam
      (fun z₁ z₂ _ h1 h2 h3 h4 h5 => hDisj z₁ z₂ h1 h2 h3 h4 h5)
  exact ⟨δ, ε_hi, W_glued, F_glued, F_inv, hδ0, hδ8, hε0, hεlt, hWg_o,
    fun z hz => hKall_Wg ⟨norm_nonneg _, hz.1, hz.2⟩,
    hFg_cd, hFg_bij, hFg_inj, hFg_open, hFinv_cd, hFinv_l, hFinv_r, hEq_in, hEq_out,
    fun z hz1 hz2 => by
      obtain ⟨w, ⟨_, hw1, hw2⟩, hEq⟩ := hCore_in z (norm_nonneg _) hz1 hz2
      exact ⟨w, ⟨hw1, hw2⟩, hEq⟩,
    hOut_in⟩

/-! ## Section 3 — Circle Diffeomorphism Lift & Annulus Collar Isotopy -/

private lemma exp_two_pi_I_eq_one_A9 {x : ℝ}
    (h : Complex.exp (↑(2 * Real.pi * x) * Complex.I) = 1) : ∃ k : ℤ, x = k := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨k, ?_⟩
  have him := congrArg Complex.im hk
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
    Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, add_zero, zero_mul, sub_zero] at him
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  exact mul_left_cancel₀ hpi (by linarith)

/-- Any `C^∞` bijective map `f : unitCircle → unitCircle` with nowhere-vanishing angular derivative
has a definite orientation sign (`+1` or `-1`) and lifts to a `C^∞` map `H : ℝ → ℝ` satisfying
`f (circleParam t) = circleParam (H t)` and `H (t + 1) = H t ± 1`. -/
theorem exists_circle_diffeo_lift_A9
    {f : unitCircle → unitCircle}
    (hf_bij : Function.Bijective f)
    (hg_cd : ContDiff ℝ ∞ (fun t : ℝ => (f (circleParam t)).val))
    (hg_nd : ∀ t : ℝ, deriv (fun s : ℝ => (f (circleParam s)).val) t ≠ 0) :
    ∃ (H : ℝ → ℝ) (oriPos : Bool),
      ContDiff ℝ ∞ H ∧
      (∀ t : ℝ, f (circleParam t) = circleParam (H t)) ∧
      (if oriPos then
        (∀ t : ℝ, 0 < deriv H t) ∧ (∀ t : ℝ, H (t + 1) = H t + 1)
      else
        (∀ t : ℝ, deriv H t < 0) ∧ (∀ t : ℝ, H (t + 1) = H t - 1)) := by
  classical
  let g : ℝ → ℂ := fun t => (f (circleParam t)).val
  have hg_norm : ∀ t : ℝ, ‖g t‖ = 1 := fun t => by simp [g]
  have hg_per : ∀ t : ℝ, g (t + 1) = g t := fun t => by
    simp only [g, circleParam_add, circleParam_one, mul_one]
  let angVel : ℝ → ℝ := fun t => (star (g t) * deriv g t).im / (2 * Real.pi)
  have hω_cd : ContDiff ℝ ∞ angVel := by
    have hgd : ContDiff ℝ ∞ (deriv g) :=
      contDiffOn_univ.mp ((hg_cd.contDiffOn.deriv_of_isOpen isOpen_univ) (by simp))
    have hstar : ContDiff ℝ ∞ (fun t => star (g t)) :=
      Complex.conjCLE.contDiff.comp hg_cd
    exact (Complex.imCLM.contDiff.comp (hstar.mul hgd)).div_const (2 * Real.pi)
  have hstar_mul : ∀ t : ℝ, star (g t) * g t = 1 := fun t => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hg_norm t]; simp
  have hre0 : ∀ t : ℝ, (star (g t) * deriv g t).re = 0 := fun t => by
    have hdiff_g : HasDerivAt g (deriv g t) t := (hg_cd.differentiable (by decide) t).hasDerivAt
    have hdiff_s : HasDerivAt (fun s => star (g s)) (star (deriv g t)) t :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hdiff_g
    have hprod := hdiff_s.mul hdiff_g
    have hconst : HasDerivAt (fun s : ℝ => star (g s) * g s) 0 t := by
      have : (fun s : ℝ => star (g s) * g s) = fun _ => (1 : ℂ) := funext hstar_mul
      rw [this]; exact hasDerivAt_const t (1 : ℂ)
    have h0 := hprod.unique hconst
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.zero_re] at hre
    have hre2 : (star (g t) * deriv g t).re = (g t).re * (deriv g t).re + (g t).im * (deriv g t).im := by
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    linarith
  have hderiv_eq : ∀ t : ℝ, deriv g t = g t * (↑(2 * Real.pi * angVel t) * Complex.I) := fun t => by
    have h1 : star (g t) * deriv g t = ↑(2 * Real.pi * angVel t) * Complex.I := by
      apply Complex.ext
      · rw [hre0 t]; simp
      · dsimp only [angVel]
        simp [mul_div_cancel₀ _ (show (2 * Real.pi : ℝ) ≠ 0 by positivity)]
    calc deriv g t = (g t * star (g t)) * deriv g t := by rw [mul_comm (g t), hstar_mul t, one_mul]
      _ = g t * (star (g t) * deriv g t) := mul_assoc _ _ _
      _ = g t * (↑(2 * Real.pi * angVel t) * Complex.I) := by rw [h1]
  have hω_ne : ∀ t : ℝ, angVel t ≠ 0 := fun t h0 => by
    have := hderiv_eq t
    rw [h0, mul_zero, Complex.ofReal_zero, zero_mul, mul_zero] at this
    exact hg_nd t this
  have hω_per : ∀ t : ℝ, angVel (t + 1) = angVel t := fun t => by
    have hd_per : deriv g (t + 1) = deriv g t := by
      have h := ((hg_cd.differentiable (by decide) (t + 1)).hasDerivAt).scomp t ((hasDerivAt_id' t).add_const (1 : ℝ))
      have h1 : HasDerivAt (g ∘ fun s => s + 1) (deriv g (t + 1)) t := h.congr_deriv (one_smul _ _)
      have heq : (g ∘ fun s => s + 1) = g := funext hg_per
      rw [heq] at h1
      exact h1.unique ((hg_cd.differentiable (by decide) t).hasDerivAt)
    dsimp only [angVel]; rw [hg_per t, hd_per]
  have hω_sign : (∀ t : ℝ, 0 < angVel t) ∨ (∀ t : ℝ, angVel t < 0) := by
    by_cases h0 : 0 < angVel 0
    · left; intro t
      by_contra hle
      have hneg : angVel t < 0 := lt_of_le_of_ne (not_lt.mp hle) (hω_ne t)
      rcases le_total 0 t with h0t | ht0
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' h0t hω_cd.continuous.continuousOn ⟨hneg.le, h0.le⟩
        exact hω_ne c hc
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc ht0 hω_cd.continuous.continuousOn ⟨hneg.le, h0.le⟩
        exact hω_ne c hc
    · right; intro t
      have h0neg : angVel 0 < 0 := lt_of_le_of_ne (not_lt.mp h0) (hω_ne 0)
      by_contra hge
      have hpos : 0 < angVel t := lt_of_le_of_ne (not_lt.mp hge) (hω_ne t).symm
      rcases le_total 0 t with h0t | ht0
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc h0t hω_cd.continuous.continuousOn ⟨h0neg.le, hpos.le⟩
        exact hω_ne c hc
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' ht0 hω_cd.continuous.continuousOn ⟨h0neg.le, hpos.le⟩
        exact hω_ne c hc
  let t₀ : ℝ := Complex.arg (g 0) / (2 * Real.pi)
  have ht₀ : Complex.exp (↑(2 * Real.pi * t₀) * Complex.I) = g 0 := by
    have hmul : 2 * Real.pi * t₀ = Complex.arg (g 0) := by
      dsimp only [t₀]; exact mul_div_cancel₀ _ (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
    rw [hmul]
    have h := Complex.norm_mul_exp_arg_mul_I (g 0)
    rw [hg_norm 0, Complex.ofReal_one, one_mul] at h
    exact h
  let H : ℝ → ℝ := fun t => t₀ + ∫ s in (0 : ℝ)..t, angVel s
  have hH_hasDeriv : ∀ t : ℝ, HasDerivAt H (angVel t) t := fun t => by
    have h1 := intervalIntegral.integral_hasDerivAt_right
      (hω_cd.continuous.intervalIntegrable (μ := volume) 0 t)
      (hω_cd.continuous.stronglyMeasurableAtFilter _ _)
      hω_cd.continuous.continuousAt
    exact h1.const_add t₀
  have hH_deriv : deriv H = angVel := funext fun t => (hH_hasDeriv t).deriv
  have hH_cd : ContDiff ℝ ∞ H := by
    rw [contDiff_infty]
    intro n
    cases n with
    | zero => exact contDiff_zero.mpr (Differentiable.continuous fun t => (hH_hasDeriv t).differentiableAt)
    | succ k =>
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      exact ⟨fun t => (hH_hasDeriv t).differentiableAt, fun h => absurd h (by simp),
        by rw [hH_deriv]; exact hω_cd.of_le (WithTop.coe_le_coe.mpr le_top)⟩
  have hlift : ∀ t : ℝ, g t = Complex.exp (↑(2 * Real.pi * H t) * Complex.I) := fun t => by
    let q : ℝ → ℂ := fun s => g s * Complex.exp (-(↑(2 * Real.pi * H s) * Complex.I))
    have hqd : ∀ s : ℝ, HasDerivAt q 0 s := fun s => by
      have h1 : HasDerivAt g (deriv g s) s := (hg_cd.differentiable (by decide) s).hasDerivAt
      have h2 : HasDerivAt (fun r : ℝ => -(↑(2 * Real.pi * H r) * Complex.I))
          (-(↑(2 * Real.pi * angVel s) * Complex.I)) s := by
        have ha : HasDerivAt (fun r : ℝ => (2 * Real.pi * H r : ℝ)) (2 * Real.pi * angVel s) s :=
          (hH_hasDeriv s).const_mul (2 * Real.pi)
        have hb : HasDerivAt (fun r : ℝ => (↑(2 * Real.pi * H r) : ℂ)) (↑(2 * Real.pi * angVel s) : ℂ) s :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s ha
        exact (hb.mul_const Complex.I).neg
      have h3 := h1.mul (h2.cexp)
      convert h3 using 1
      rw [hderiv_eq s]; ring
    have hq_const : q t = q 0 := is_const_of_deriv_eq_zero
      (fun s => (hqd s).differentiableAt) (fun s => (hqd s).deriv) t 0
    have hq0 : q 0 = 1 := by
      dsimp only [q, H]
      rw [intervalIntegral.integral_same, add_zero, Complex.exp_neg, ht₀]
      have hne : g 0 ≠ 0 := by intro h; have := hg_norm 0; rw [h, norm_zero] at this; norm_num at this
      exact mul_inv_cancel₀ hne
    rw [hq0] at hq_const
    calc g t = q t * Complex.exp (↑(2 * Real.pi * H t) * Complex.I) := by
          dsimp only [q]; rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = Complex.exp (↑(2 * Real.pi * H t) * Complex.I) := by rw [hq_const, one_mul]
  have hlift_sub : ∀ t : ℝ, f (circleParam t) = circleParam (H t) := fun t => by
    apply Subtype.ext; exact hlift t
  have hH_inc_const : ∀ t : ℝ, H (t + 1) - H t = H 1 - H 0 := fun t => by
    let δH : ℝ → ℝ := fun s => H (s + 1) - H s
    have hd : ∀ s : ℝ, HasDerivAt δH 0 s := fun s => by
      have h1 : HasDerivAt (H ∘ fun r => r + 1) (angVel (s + 1)) s :=
        ((hH_hasDeriv (s + 1)).comp s ((hasDerivAt_id' s).add_const (1 : ℝ))).congr_deriv (mul_one _)
      exact (h1.sub (hH_hasDeriv s)).congr_deriv (by rw [hω_per s, sub_self])
    have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
    simpa [δH] using hc
  have hexp_k : Complex.exp (↑(2 * Real.pi * (H 1 - H 0)) * Complex.I) = 1 := by
    have h1 := hlift 1
    have h0 := hlift 0
    have hper0 : g 1 = g 0 := by simpa using hg_per 0
    rw [hper0] at h1
    calc Complex.exp (↑(2 * Real.pi * (H 1 - H 0)) * Complex.I)
        = Complex.exp (↑(2 * Real.pi * H 1) * Complex.I) *
          (Complex.exp (↑(2 * Real.pi * H 0) * Complex.I))⁻¹ := by
            rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast; ring
      _ = g 0 * (g 0)⁻¹ := by rw [← h1, ← h0]
      _ = 1 := mul_inv_cancel₀ (by intro h; have := hg_norm 0; rw [h, norm_zero] at this; norm_num at this)
  obtain ⟨k, hk_real⟩ := exp_two_pi_I_eq_one_A9 hexp_k
  rcases hω_sign with hpos | hneg
  · have hH_sm : StrictMono H := strictMono_of_deriv_pos (by rw [hH_deriv]; exact hpos)
    have hk_pos : (0 : ℤ) < k := by
      have : (0 : ℝ) < (k : ℝ) := by rw [← hk_real]; linarith [hH_sm zero_lt_one]
      exact_mod_cast this
    have hk_eq1 : k = 1 := by
      by_contra hne
      have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by
        have : (2 : ℤ) ≤ k := by omega
        exact_mod_cast this
      have hmem : H 0 + 1 ∈ Icc (H 0) (H 1) := ⟨by linarith, by linarith [hk_real]⟩
      obtain ⟨s, hs, hHs⟩ := intermediate_value_Icc zero_le_one hH_cd.continuous.continuousOn hmem
      have hs0 : s ≠ 0 := by intro h; rw [h] at hHs; linarith
      have hs1 : s ≠ 1 := by intro h; rw [h] at hHs; linarith [hk_real, hk_ge2]
      have hfeq : f (circleParam s) = f (circleParam 0) := by
        rw [hlift_sub s, hlift_sub 0, hHs, circleParam_add, circleParam_one, mul_one]
      have hcp_eq := hf_bij.1 hfeq
      have hcp_ne : circleParam s ≠ circleParam 0 := by
        intro heq
        obtain ⟨m, hsm⟩ := circleParam_iff.mp heq
        rw [sub_zero] at hsm
        have hlt1 : (0 : ℝ) < s := lt_of_le_of_ne hs.1 hs0.symm
        have hgt1 : s < 1 := lt_of_le_of_ne hs.2 hs1
        rw [hsm] at hlt1 hgt1
        have hm0 : (0 : ℤ) < m := by exact_mod_cast hlt1
        have hm1 : m < 1 := by exact_mod_cast hgt1
        omega
      exact hcp_ne hcp_eq
    refine ⟨H, true, hH_cd, hlift_sub, ?_⟩
    simp only [ite_true]
    exact ⟨fun t => by rw [hH_deriv]; exact hpos t,
      fun t => by have := hH_inc_const t; rw [hk_real, hk_eq1] at this; norm_num at this; linarith⟩
  · have hH_sa : StrictAnti H := strictAnti_of_deriv_neg (by rw [hH_deriv]; exact hneg)
    have hk_neg : k < 0 := by
      have : (k : ℝ) < 0 := by rw [← hk_real]; linarith [hH_sa zero_lt_one]
      exact_mod_cast this
    have hk_eqm1 : k = -1 := by
      by_contra hne
      have hk_le2 : (k : ℝ) ≤ -2 := by
        have : k ≤ -2 := by omega
        exact_mod_cast this
      have hmem : H 0 - 1 ∈ Icc (H 1) (H 0) := ⟨by linarith [hk_real], by linarith⟩
      obtain ⟨s, hs, hHs⟩ := intermediate_value_Icc' zero_le_one hH_cd.continuous.continuousOn hmem
      have hs0 : s ≠ 0 := by intro h; rw [h] at hHs; linarith
      have hs1 : s ≠ 1 := by intro h; rw [h] at hHs; linarith [hk_real, hk_le2]
      have hfeq : f (circleParam s) = f (circleParam 0) := by
        rw [hlift_sub s, hlift_sub 0, hHs]
        have h1 : circleParam ((H 0 - 1) + 1) = circleParam (H 0 - 1) := by
          rw [circleParam_add, circleParam_one, mul_one]
        simpa [sub_add_cancel] using h1.symm
      have hcp_eq := hf_bij.1 hfeq
      have hcp_ne : circleParam s ≠ circleParam 0 := by
        intro heq
        obtain ⟨m, hsm⟩ := circleParam_iff.mp heq
        rw [sub_zero] at hsm
        have hlt1 : (0 : ℝ) < s := lt_of_le_of_ne hs.1 hs0.symm
        have hgt1 : s < 1 := lt_of_le_of_ne hs.2 hs1
        rw [hsm] at hlt1 hgt1
        have hm0 : (0 : ℤ) < m := by exact_mod_cast hlt1
        have hm1 : m < 1 := by exact_mod_cast hgt1
        omega
      exact hcp_ne hcp_eq
    refine ⟨H, false, hH_cd, hlift_sub, ?_⟩
    simp only [Bool.false_eq_true, ite_false]
    exact ⟨fun t => by rw [hH_deriv]; exact hneg t,
      fun t => by have := hH_inc_const t; rw [hk_real, hk_eqm1] at this; norm_num at this; linarith⟩

/-- Smooth cutoff equal to `1` for `r ≤ 5/4` and `0` for `7/4 ≤ r`. -/
def circleCollarCut_A9 (r : ℝ) : ℝ :=
  1 - Real.smoothTransition (2 * (r - 5 / 4))

lemma circleCollarCut_A9_contDiff : ContDiff ℝ ∞ circleCollarCut_A9 :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const)))

lemma circleCollarCut_A9_mem_Icc (r : ℝ) : circleCollarCut_A9 r ∈ Icc (0 : ℝ) 1 :=
  ⟨by unfold circleCollarCut_A9; linarith [Real.smoothTransition.le_one (2 * (r - 5 / 4))],
   by unfold circleCollarCut_A9; linarith [Real.smoothTransition.nonneg (2 * (r - 5 / 4))]⟩

lemma circleCollarCut_A9_eq_one {r : ℝ} (hr : r ≤ 5 / 4) : circleCollarCut_A9 r = 1 := by
  unfold circleCollarCut_A9
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring

lemma circleCollarCut_A9_eq_zero {r : ℝ} (hr : 7 / 4 ≤ r) : circleCollarCut_A9 r = 0 := by
  unfold circleCollarCut_A9
  rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring

/-- Periodic angular displacement `ΔH(arg z / 2π)` for an orientation-preserving circle diffeo lift `H`. -/
def circleCollarDelta_A9 (H : ℝ → ℝ) (z : ℂ) : ℝ :=
  H (Complex.arg z / (2 * Real.pi)) - Complex.arg z / (2 * Real.pi)

/-- Explicit `C^∞` diffeomorphism of `{z : ℂ | z ≠ 0}` preserving `‖z‖`, equal to `id` for
`7/4 ≤ ‖z‖` and to `‖z‖ • circleParam (H (arg z / 2π))` for `‖z‖ ≤ 5/4`. -/
def circleCollarIso_A9 (H : ℝ → ℝ) (z : ℂ) : ℂ :=
  z * Complex.exp (↑(2 * Real.pi * circleCollarCut_A9 ‖z‖ * circleCollarDelta_A9 H z) * Complex.I)

private lemma circleCollarDelta_A9_periodic_int {H : ℝ → ℝ} (hH_per : ∀ t, H (t + 1) = H t + 1)
    (t : ℝ) (k : ℤ) : H (t + k) - (t + k) = H t - t := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [show t + ((n : ℝ) + 1) = (t + (n : ℝ)) + 1 by ring, hH_per]
    linarith
  | pred n ih =>
    have h1 : t + ((-↑n - 1 : ℤ) : ℝ) + 1 = t + ((-↑n : ℤ) : ℝ) := by push_cast; ring
    have h2 := hH_per (t + ((-↑n - 1 : ℤ) : ℝ))
    rw [h1] at h2; linarith

lemma circleCollarDelta_A9_contDiffAt {H : ℝ → ℝ} (hH_cd : ContDiff ℝ ∞ H)
    (hH_per : ∀ t, H (t + 1) = H t + 1) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    ContDiffAt ℝ ∞ (circleCollarDelta_A9 H) z₀ := by
  let t₀ : ℝ := Complex.arg z₀ / (2 * Real.pi)
  let loc : ℂ → ℝ := fun z => t₀ + Real.arctan ((z * z₀⁻¹).im / (z * z₀⁻¹).re) / (2 * Real.pi)
  have hre0_pos : 0 < (z₀ * z₀⁻¹).re := by rw [mul_inv_cancel₀ hz₀]; simp
  have hloc_cd : ContDiffAt ℝ ∞ loc z₀ := by
    have hmul_cd : ContDiffAt ℝ ∞ (fun z : ℂ => z * z₀⁻¹) z₀ := contDiffAt_id.mul contDiffAt_const
    have hre_cd : ContDiffAt ℝ ∞ (fun z : ℂ => (z * z₀⁻¹).re) z₀ :=
      Complex.reCLM.contDiff.contDiffAt.comp _ hmul_cd
    have him_cd : ContDiffAt ℝ ∞ (fun z : ℂ => (z * z₀⁻¹).im) z₀ :=
      Complex.imCLM.contDiff.contDiffAt.comp _ hmul_cd
    have hdiv_cd : ContDiffAt ℝ ∞ (fun z : ℂ => (z * z₀⁻¹).im / (z * z₀⁻¹).re) z₀ :=
      him_cd.div hre_cd hre0_pos.ne'
    exact contDiffAt_const.add ((Real.contDiff_arctan.contDiffAt.comp _ hdiv_cd).div_const (2 * Real.pi))
  have hcomp_cd : ContDiffAt ℝ ∞ (fun z => H (loc z) - loc z) z₀ :=
    (hH_cd.contDiffAt.comp z₀ hloc_cd).sub hloc_cd
  have hev : circleCollarDelta_A9 H =ᶠ[𝓝 z₀] fun z => H (loc z) - loc z := by
    have hopen : IsOpen ({z : ℂ | z ≠ 0} ∩ {z : ℂ | 0 < (z * z₀⁻¹).re}) :=
      isOpen_ne.inter (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.mul continuous_const)))
    filter_upwards [hopen.mem_nhds ⟨hz₀, hre0_pos⟩] with z ⟨hz, hre_pos⟩
    have hre_pos' : 0 < (z * z₀⁻¹).re := hre_pos
    have harg_exp : Complex.exp (↑(2 * Real.pi * (Complex.arg z / (2 * Real.pi) - loc z)) * Complex.I) = 1 := by
      let w : ℂ := z * z₀⁻¹
      have hw_re : 0 < w.re := hre_pos'
      have hmul : 2 * Real.pi * (Complex.arg z / (2 * Real.pi) - loc z) =
          Complex.arg z - Complex.arg z₀ - Real.arctan (w.im / w.re) := by
        dsimp only [loc, t₀, w]; field_simp [Real.pi_ne_zero]; ring
      rw [hmul, show (↑(Complex.arg z - Complex.arg z₀ - Real.arctan (w.im / w.re)) : ℂ) * Complex.I =
          ↑(Complex.arg z) * Complex.I - ↑(Complex.arg z₀) * Complex.I - ↑(Real.arctan (w.im / w.re)) * Complex.I by
        push_cast; ring]
      rw [Complex.exp_sub, Complex.exp_sub]
      have hz_eq : Complex.exp (↑(Complex.arg z) * Complex.I) = z / ↑‖z‖ := by
        have h := Complex.norm_mul_exp_arg_mul_I z
        have hnz : (↑‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
        exact eq_div_of_mul_eq hnz (by rw [mul_comm, h])
      have hz0_eq : Complex.exp (↑(Complex.arg z₀) * Complex.I) = z₀ / ↑‖z₀‖ := by
        have h := Complex.norm_mul_exp_arg_mul_I z₀
        have hnz0 : (↑‖z₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz₀)
        exact eq_div_of_mul_eq hnz0 (by rw [mul_comm, h])
      have hw_eq : Complex.exp (↑(Real.arctan (w.im / w.re)) * Complex.I) = w / ↑‖w‖ := by
        have hrad : Real.sqrt (1 + (w.im / w.re) ^ 2) = ‖w‖ / w.re := by
          have h1 : 1 + (w.im / w.re) ^ 2 = (‖w‖ / w.re) ^ 2 := by
            have hnsq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
            field_simp [hw_re.ne']; linarith
          rw [h1, Real.sqrt_sq (div_nonneg (norm_nonneg w) hw_re.le)]
        apply Complex.ext
        · rw [Complex.exp_ofReal_mul_I_re, Real.cos_arctan, hrad]
          simp only [Complex.div_ofReal_re]
          field_simp [hw_re.ne', (norm_pos_iff.mpr (mul_ne_zero hz (inv_ne_zero hz₀) : w ≠ 0)).ne']
        · rw [Complex.exp_ofReal_mul_I_im, Real.sin_arctan, hrad]
          simp only [Complex.div_ofReal_im]
          field_simp [hw_re.ne', (norm_pos_iff.mpr (mul_ne_zero hz (inv_ne_zero hz₀) : w ≠ 0)).ne']
      rw [hz_eq, hz0_eq, hw_eq]
      dsimp only [w]
      rw [norm_mul, norm_inv]
      have hnz : (↑‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      have hnz0 : (↑‖z₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz₀)
      push_cast
      field_simp [hz, hz₀, hnz, hnz0]
      exact div_self hz
    obtain ⟨k, hk⟩ := exp_two_pi_I_eq_one_A9 harg_exp
    have hk_eq : Complex.arg z / (2 * Real.pi) = loc z + (k : ℝ) := by linarith
    unfold circleCollarDelta_A9
    rw [hk_eq]
    exact circleCollarDelta_A9_periodic_int hH_per (loc z) k
  exact hcomp_cd.congr_of_eventuallyEq hev

lemma circleCollarIso_A9_norm (H : ℝ → ℝ) (z : ℂ) : ‖circleCollarIso_A9 H z‖ = ‖z‖ := by
  unfold circleCollarIso_A9
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma circleCollarIso_A9_eq_id {H : ℝ → ℝ} {z : ℂ} (hz : 7 / 4 ≤ ‖z‖) :
    circleCollarIso_A9 H z = z := by
  unfold circleCollarIso_A9
  rw [circleCollarCut_A9_eq_zero hz]; simp

lemma circleCollarIso_A9_eq_inner {H : ℝ → ℝ} {z : ℂ} (_hz : z ≠ 0) (hle : ‖z‖ ≤ 5 / 4) :
    circleCollarIso_A9 H z =
      (‖z‖ : ℂ) * Complex.exp (↑(2 * Real.pi * H (Complex.arg z / (2 * Real.pi))) * Complex.I) := by
  unfold circleCollarIso_A9 circleCollarDelta_A9
  rw [circleCollarCut_A9_eq_one hle, mul_one]
  conv_lhs => arg 1; rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  have h1 : Complex.arg z + 2 * Real.pi * (H (Complex.arg z / (2 * Real.pi)) - Complex.arg z / (2 * Real.pi)) =
      2 * Real.pi * H (Complex.arg z / (2 * Real.pi)) := by
    field_simp [Real.pi_ne_zero]; ring
  calc ↑(Complex.arg z) * Complex.I +
        ↑(2 * Real.pi * (H (Complex.arg z / (2 * Real.pi)) - Complex.arg z / (2 * Real.pi))) * Complex.I
      = ↑(Complex.arg z + 2 * Real.pi * (H (Complex.arg z / (2 * Real.pi)) - Complex.arg z / (2 * Real.pi))) * Complex.I := by
        push_cast; ring
    _ = ↑(2 * Real.pi * H (Complex.arg z / (2 * Real.pi))) * Complex.I := by rw [h1]

lemma circleCollarIso_A9_eq_circle_map {H : ℝ → ℝ} {f : unitCircle → unitCircle}
    (hf : ∀ t : ℝ, f (circleParam t) = circleParam (H t))
    {z : ℂ} (hz : z ≠ 0) (hle : ‖z‖ ≤ 5 / 4) :
    circleCollarIso_A9 H z = (‖z‖ : ℂ) * (f (radialDirection z)).val := by
  rw [circleCollarIso_A9_eq_inner hz hle]
  have hrad : radialDirection z = circleParam (Complex.arg z / (2 * Real.pi)) := by
    apply Subtype.ext
    have h1 := scale_radialDirection z
    have h2 := Complex.norm_mul_exp_arg_mul_I z
    have hnz : (↑‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    rw [circleParam_val, mul_div_cancel₀ _ (show (2 * Real.pi : ℝ) ≠ 0 by positivity)]
    apply mul_left_cancel₀ hnz
    rw [← Complex.real_smul, h1, h2]
  rw [hrad, hf]; rfl

lemma circleCollarIso_A9_contDiffOn {H : ℝ → ℝ} (hH_cd : ContDiff ℝ ∞ H)
    (hH_per : ∀ t, H (t + 1) = H t + 1) :
    ContDiffOn ℝ ∞ (circleCollarIso_A9 H) {z : ℂ | z ≠ 0} := by
  intro z hz
  have hcut : ContDiffAt ℝ ∞ (fun w : ℂ => circleCollarCut_A9 ‖w‖) z :=
    circleCollarCut_A9_contDiff.contDiffAt.comp z (contDiffAt_norm ℝ hz)
  have hdel : ContDiffAt ℝ ∞ (circleCollarDelta_A9 H) z :=
    circleCollarDelta_A9_contDiffAt hH_cd hH_per hz
  have hang : ContDiffAt ℝ ∞
      (fun w : ℂ => (↑(2 * Real.pi * circleCollarCut_A9 ‖w‖ * circleCollarDelta_A9 H w) : ℂ) * Complex.I) z :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp _
      ((contDiffAt_const.mul hcut).mul hdel)).mul contDiffAt_const
  exact (contDiffAt_id.mul (Complex.contDiff_exp.contDiffAt.comp _ hang)).contDiffWithinAt

lemma circleCollarIso_A9_injOn {H : ℝ → ℝ} (hH_cd : ContDiff ℝ ∞ H)
    (hH_pos : ∀ t, 0 < deriv H t) (hH_per : ∀ t, H (t + 1) = H t + 1) :
    InjOn (circleCollarIso_A9 H) {z : ℂ | z ≠ 0} := by
  intro z₁ hz₁ z₂ hz₂ hEq
  have hnorm : ‖z₁‖ = ‖z₂‖ := by
    rw [← circleCollarIso_A9_norm H z₁, ← circleCollarIso_A9_norm H z₂, hEq]
  let r : ℝ := ‖z₁‖
  let c : ℝ := circleCollarCut_A9 r
  have hc : c ∈ Icc (0 : ℝ) 1 := circleCollarCut_A9_mem_Icc r
  let Ψ : ℝ → ℝ := fun t => (1 - c) * t + c * H t
  have hΨ_deriv : ∀ t, HasDerivAt Ψ ((1 - c) + c * deriv H t) t := fun t =>
    (((hasDerivAt_id' t).const_mul (1 - c)).add
      (((hH_cd.differentiable (by decide) t).hasDerivAt).const_mul c)).congr_deriv (by ring)
  have hΨ_sm : StrictMono Ψ := strictMono_of_deriv_pos fun t => by
    rw [(hΨ_deriv t).deriv]
    by_cases hc0 : c = 0
    · rw [hc0]; norm_num
    · have hcpos : 0 < c := lt_of_le_of_ne hc.1 (Ne.symm hc0)
      nlinarith [hc.2, hH_pos t]
  have hΨ_per : ∀ t, Ψ (t + 1) = Ψ t + 1 := fun t => by
    dsimp only [Ψ]; rw [hH_per t]; ring
  let t₁ : ℝ := Complex.arg z₁ / (2 * Real.pi)
  let t₂ : ℝ := Complex.arg z₂ / (2 * Real.pi)
  have hform : ∀ z : ℂ, ‖z‖ = r →
      circleCollarIso_A9 H z = (r : ℂ) * Complex.exp (↑(2 * Real.pi * Ψ (Complex.arg z / (2 * Real.pi))) * Complex.I) := by
    intro z hzr
    unfold circleCollarIso_A9 circleCollarDelta_A9
    rw [hzr]
    conv_lhs => arg 1; rw [← Complex.norm_mul_exp_arg_mul_I z, hzr]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    have h1 : Complex.arg z + 2 * Real.pi * c * (H (Complex.arg z / (2 * Real.pi)) - Complex.arg z / (2 * Real.pi)) =
        2 * Real.pi * Ψ (Complex.arg z / (2 * Real.pi)) := by
      dsimp only [Ψ]; field_simp [Real.pi_ne_zero]; ring
    calc ↑(Complex.arg z) * Complex.I +
          ↑(2 * Real.pi * c * (H (Complex.arg z / (2 * Real.pi)) - Complex.arg z / (2 * Real.pi))) * Complex.I
        = ↑(Complex.arg z + 2 * Real.pi * c * (H (Complex.arg z / (2 * Real.pi)) - Complex.arg z / (2 * Real.pi))) * Complex.I := by
          push_cast; ring
      _ = ↑(2 * Real.pi * Ψ (Complex.arg z / (2 * Real.pi))) * Complex.I := by rw [h1]
  rw [hform z₁ rfl, hform z₂ hnorm.symm] at hEq
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz₁)
  have hexp : Complex.exp (↑(2 * Real.pi * (Ψ t₁ - Ψ t₂)) * Complex.I) = 1 := by
    have h1 := mul_left_cancel₀ hr_ne hEq
    calc Complex.exp (↑(2 * Real.pi * (Ψ t₁ - Ψ t₂)) * Complex.I)
        = Complex.exp (↑(2 * Real.pi * Ψ t₁) * Complex.I) * (Complex.exp (↑(2 * Real.pi * Ψ t₂) * Complex.I))⁻¹ := by
          rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast; ring
      _ = 1 := by rw [h1, mul_inv_cancel₀ (Complex.exp_ne_zero _)]
  obtain ⟨k, hk_eq⟩ := exp_two_pi_I_eq_one_A9 hexp
  have ht1_lo : -(1 / 2 : ℝ) < t₁ := by
    dsimp only [t₁]; rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
    linarith [Complex.neg_pi_lt_arg z₁]
  have ht1_hi : t₁ ≤ 1 / 2 := by
    dsimp only [t₁]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
    linarith [Complex.arg_le_pi z₁]
  have ht2_lo : -(1 / 2 : ℝ) < t₂ := by
    dsimp only [t₂]; rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
    linarith [Complex.neg_pi_lt_arg z₂]
  have ht2_hi : t₂ ≤ 1 / 2 := by
    dsimp only [t₂]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
    linarith [Complex.arg_le_pi z₂]
  have ht_eq : t₁ = t₂ := by
    rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
    · have h1 : Ψ t₁ < Ψ t₂ := hΨ_sm hlt
      have h2 : Ψ t₂ < Ψ (t₁ + 1) := hΨ_sm (by linarith)
      rw [hΨ_per] at h2
      have hk1 : (-1 : ℝ) < (k : ℝ) := by linarith
      have hk2 : (k : ℝ) < 0 := by linarith
      have : (-1 : ℤ) < k := by exact_mod_cast hk1
      have : k < 0 := by exact_mod_cast hk2
      omega
    · exact heq
    · have h1 : Ψ t₂ < Ψ t₁ := hΨ_sm hgt
      have h2 : Ψ t₁ < Ψ (t₂ + 1) := hΨ_sm (by linarith)
      rw [hΨ_per] at h2
      have hk1 : (0 : ℝ) < (k : ℝ) := by linarith
      have hk2 : (k : ℝ) < 1 := by linarith
      have : (0 : ℤ) < k := by exact_mod_cast hk1
      have : k < 1 := by exact_mod_cast hk2
      omega
  have harg_eq : Complex.arg z₁ = Complex.arg z₂ := by
    have : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    dsimp only [t₁, t₂] at ht_eq
    exact (div_left_inj' this).mp ht_eq
  rw [← Complex.norm_mul_exp_arg_mul_I z₁, ← Complex.norm_mul_exp_arg_mul_I z₂, hnorm, harg_eq]

lemma circleCollarIso_A9_bijective_fderiv {H : ℝ → ℝ} (hH_cd : ContDiff ℝ ∞ H)
    (hH_pos : ∀ t, 0 < deriv H t) (hH_per : ∀ t, H (t + 1) = H t + 1)
    {z : ℂ} (hz : z ≠ 0) :
    Function.Bijective (fderiv ℝ (circleCollarIso_A9 H) z) := by
  let Φ := circleCollarIso_A9 H
  have hΦ_diff : DifferentiableAt ℝ Φ z :=
    ((circleCollarIso_A9_contDiffOn hH_cd hH_per).contDiffAt (isOpen_ne.mem_nhds hz)).differentiableAt (by simp)
  have hΦz_ne : Φ z ≠ 0 := by
    intro h0; have := circleCollarIso_A9_norm H z
    dsimp only [Φ] at h0; rw [h0, norm_zero] at this
    exact hz (norm_eq_zero.mp this.symm)
  -- Directional derivative 1: along `γ₁(s) = (1 + s) * z`, `fderiv Φ z z = (1 + i * α₁) * Φ z`!
  let δz : ℝ := circleCollarDelta_A9 H z
  have hdel_scale : ∀ s : ℝ, 0 < 1 + s → circleCollarDelta_A9 H ((1 + s : ℝ) * z) = δz := fun s hs => by
    unfold circleCollarDelta_A9 δz
    rw [Complex.arg_real_mul z hs]; rfl
  let c_rad : ℝ := 2 * Real.pi * deriv circleCollarCut_A9 ‖z‖ * ‖z‖ * δz
  have hrad : fderiv ℝ Φ z z = (1 + ↑c_rad * Complex.I) * Φ z := by
    let γ₁ : ℝ → ℂ := fun s => (↑(1 + s) : ℂ) * z
    have hγ₁0 : γ₁ 0 = z := by simp [γ₁]
    have hγ₁d : HasDerivAt γ₁ z 0 := by
      have h1 : HasDerivAt (fun s : ℝ => (1 + s : ℝ)) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add (1 : ℝ)
      have h2 : HasDerivAt (fun s : ℝ => (↑(1 + s) : ℂ)) 1 0 :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h1).congr_deriv (by simp)
      exact (h2.mul_const z).congr_deriv (by simp)
    have hev : (Φ ∘ γ₁) =ᶠ[𝓝 (0 : ℝ)]
        fun s => (↑(1 + s) : ℂ) * z * Complex.exp (↑(2 * Real.pi * circleCollarCut_A9 ((1 + s) * ‖z‖) * δz) * Complex.I) := by
      filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with s hs
      have h1s : 0 < 1 + s := by linarith [show (-1 : ℝ) < s from hs]
      change Φ ((↑(1 + s) : ℂ) * z) = _
      unfold Φ circleCollarIso_A9
      rw [hdel_scale s h1s, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1s]
    have hcut_d : HasDerivAt (fun s : ℝ => 2 * Real.pi * circleCollarCut_A9 ((1 + s) * ‖z‖) * δz) c_rad 0 := by
      have hlin : HasDerivAt (fun s : ℝ => (1 + s) * ‖z‖) ‖z‖ 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).const_add (1 : ℝ)).mul_const ‖z‖
      have hc : HasDerivAt circleCollarCut_A9 (deriv circleCollarCut_A9 ‖z‖) ((1 + 0) * ‖z‖) := by
        rw [add_zero, one_mul]; exact (circleCollarCut_A9_contDiff.differentiable (by decide) ‖z‖).hasDerivAt
      have h1 := ((hc.comp 0 hlin).const_mul (2 * Real.pi)).mul_const δz
      exact h1.congr_deriv (by dsimp [c_rad]; ring)
    have hexp_d : HasDerivAt (fun s : ℝ => Complex.exp (↑(2 * Real.pi * circleCollarCut_A9 ((1 + s) * ‖z‖) * δz) * Complex.I))
        (Complex.exp (↑(2 * Real.pi * circleCollarCut_A9 ‖z‖ * δz) * Complex.I) * (↑c_rad * Complex.I)) 0 := by
      have h1 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hcut_d).mul_const Complex.I
      simpa [add_zero, one_mul] using h1.cexp
    have hrhs := hγ₁d.mul hexp_d
    have hΦ0 : HasFDerivAt Φ (fderiv ℝ Φ z) (γ₁ 0) := by rw [hγ₁0]; exact hΦ_diff.hasFDerivAt
    have huniq := (hΦ0.comp_hasDerivAt 0 hγ₁d).unique (hrhs.congr_of_eventuallyEq hev)
    rw [huniq]; simp only [γ₁, add_zero, Complex.ofReal_one, one_mul]
    unfold Φ circleCollarIso_A9 δz; ring
  -- Directional derivative 2: along `γ₂(s) = exp (↑(2π s) * I) * z`, `fderiv Φ z (2π I * z) = (2π * dΨ) * I * Φ z`!
  let c : ℝ := circleCollarCut_A9 ‖z‖
  have hc : c ∈ Icc (0 : ℝ) 1 := circleCollarCut_A9_mem_Icc ‖z‖
  let t₀ : ℝ := Complex.arg z / (2 * Real.pi)
  let dΨ : ℝ := (1 - c) + c * deriv H t₀
  have hdΨ_pos : 0 < dΨ := by
    dsimp only [dΨ]
    by_cases hc0 : c = 0
    · rw [hc0]; norm_num
    · have hcpos : 0 < c := lt_of_le_of_ne hc.1 (Ne.symm hc0)
      nlinarith [hc.2, hH_pos t₀]
  have htang : fderiv ℝ Φ z (↑(2 * Real.pi) * Complex.I * z) = (↑(2 * Real.pi * dΨ) * Complex.I) * Φ z := by
    let γ₂ : ℝ → ℂ := fun s => Complex.exp (↑(2 * Real.pi * s) * Complex.I) * z
    have hγ₂0 : γ₂ 0 = z := by simp [γ₂]
    have hγ₂d : HasDerivAt γ₂ (↑(2 * Real.pi) * Complex.I * z) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => (2 * Real.pi * s : ℝ)) (2 * Real.pi) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (2 * Real.pi)
      have h2 : HasDerivAt (fun s : ℝ => Complex.exp (↑(2 * Real.pi * s) * Complex.I))
          (Complex.exp (↑(2 * Real.pi * 0) * Complex.I) * (↑(2 * Real.pi) * Complex.I)) 0 :=
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h1).mul_const Complex.I).cexp
      exact (h2.mul_const z).congr_deriv (by simp)
    have hcomp_eq : Φ ∘ γ₂ = fun s =>
        (↑‖z‖ : ℂ) * Complex.exp (↑(2 * Real.pi * ((1 - c) * (t₀ + s) + c * H (t₀ + s))) * Complex.I) := by
      funext s
      change Φ (Complex.exp (↑(2 * Real.pi * s) * Complex.I) * z) = _
      unfold Φ circleCollarIso_A9 circleCollarDelta_A9
      have hnr : ‖Complex.exp (↑(2 * Real.pi * s) * Complex.I) * z‖ = ‖z‖ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [hnr]
      have harg_mod : ∃ k : ℤ, Complex.arg (Complex.exp (↑(2 * Real.pi * s) * Complex.I) * z) / (2 * Real.pi) =
          (t₀ + s) + (k : ℝ) := by
        have hnz : (↑‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
        have hexp1 : Complex.exp (↑(2 * Real.pi * (Complex.arg (Complex.exp (↑(2 * Real.pi * s) * Complex.I) * z) / (2 * Real.pi) - (t₀ + s))) * Complex.I) = 1 := by
          have hm : 2 * Real.pi * (Complex.arg (Complex.exp (↑(2 * Real.pi * s) * Complex.I) * z) / (2 * Real.pi) - (t₀ + s)) =
              Complex.arg (Complex.exp (↑(2 * Real.pi * s) * Complex.I) * z) - Complex.arg z - 2 * Real.pi * s := by
            dsimp only [t₀]; field_simp [Real.pi_ne_zero]; ring
          rw [hm, show (↑(Complex.arg (Complex.exp (↑(2 * Real.pi * s) * Complex.I) * z) - Complex.arg z - 2 * Real.pi * s) : ℂ) * Complex.I =
              ↑(Complex.arg (Complex.exp (↑(2 * Real.pi * s) * Complex.I) * z)) * Complex.I -
              ↑(Complex.arg z) * Complex.I - ↑(2 * Real.pi * s) * Complex.I by push_cast; ring]
          rw [Complex.exp_sub, Complex.exp_sub]
          have ha := Complex.norm_mul_exp_arg_mul_I (Complex.exp (↑(2 * Real.pi * s) * Complex.I) * z)
          rw [hnr] at ha
          have hb := Complex.norm_mul_exp_arg_mul_I z
          have h1 : Complex.exp (↑(Complex.arg (Complex.exp (↑(2 * Real.pi * s) * Complex.I) * z)) * Complex.I) =
              Complex.exp (↑(2 * Real.pi * s) * Complex.I) * z / ↑‖z‖ := eq_div_of_mul_eq hnz (by rw [mul_comm, ha])
          have h2 : Complex.exp (↑(Complex.arg z) * Complex.I) = z / ↑‖z‖ := eq_div_of_mul_eq hnz (by rw [mul_comm, hb])
          rw [h1, h2]; field_simp [hz, hnz, Complex.exp_ne_zero]
        obtain ⟨k, hk⟩ := exp_two_pi_I_eq_one_A9 hexp1
        exact ⟨k, by linarith⟩
      obtain ⟨k, hk⟩ := harg_mod
      rw [hk, circleCollarDelta_A9_periodic_int hH_per (t₀ + s) k]
      conv_lhs => arg 1; arg 2; rw [← Complex.norm_mul_exp_arg_mul_I z]
      have hargz : Complex.arg z = 2 * Real.pi * t₀ := by
        dsimp only [t₀]; exact (mul_div_cancel₀ _ (show (2 * Real.pi : ℝ) ≠ 0 by positivity)).symm
      rw [hargz]
      calc Complex.exp (↑(2 * Real.pi * s) * Complex.I) *
            (↑‖z‖ * Complex.exp (↑(2 * Real.pi * t₀) * Complex.I)) *
            Complex.exp (↑(2 * Real.pi * c * (H (t₀ + s) - (t₀ + s))) * Complex.I)
          = ↑‖z‖ * (Complex.exp (↑(2 * Real.pi * s) * Complex.I) *
              Complex.exp (↑(2 * Real.pi * t₀) * Complex.I) *
              Complex.exp (↑(2 * Real.pi * c * (H (t₀ + s) - (t₀ + s))) * Complex.I)) := by ring
        _ = ↑‖z‖ * Complex.exp (↑(2 * Real.pi * ((1 - c) * (t₀ + s) + c * H (t₀ + s))) * Complex.I) := by
            rw [← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast; ring
    have hΨ_d : HasDerivAt (fun s : ℝ => 2 * Real.pi * ((1 - c) * (t₀ + s) + c * H (t₀ + s))) (2 * Real.pi * dΨ) 0 := by
      have hs : HasDerivAt (fun s : ℝ => t₀ + s) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add t₀
      have hH_d : HasDerivAt (fun s : ℝ => H (t₀ + s)) (deriv H t₀) 0 := by
        have h := ((hH_cd.differentiable (by decide) (t₀ + 0)).hasDerivAt).comp 0 hs
        rw [add_zero] at h
        exact h.congr_deriv (mul_one _)
      have h1 := ((hs.const_mul (1 - c)).add (hH_d.const_mul c)).const_mul (2 * Real.pi)
      exact h1.congr_deriv (by dsimp [dΨ]; ring)
    have hrhs : HasDerivAt (fun s : ℝ => (↑‖z‖ : ℂ) * Complex.exp (↑(2 * Real.pi * ((1 - c) * (t₀ + s) + c * H (t₀ + s))) * Complex.I))
        ((↑‖z‖ : ℂ) * (Complex.exp (↑(2 * Real.pi * ((1 - c) * t₀ + c * H t₀)) * Complex.I) * (↑(2 * Real.pi * dΨ) * Complex.I))) 0 := by
      have h1 := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hΨ_d).mul_const Complex.I).cexp
      simpa [add_zero] using h1.const_mul (↑‖z‖ : ℂ)
    have hΦ0 : HasFDerivAt Φ (fderiv ℝ Φ z) (γ₂ 0) := by rw [hγ₂0]; exact hΦ_diff.hasFDerivAt
    have huniq := (hΦ0.comp_hasDerivAt 0 hγ₂d).unique (hcomp_eq.symm ▸ hrhs)
    rw [huniq]
    have hΦz_form : (↑‖z‖ : ℂ) * Complex.exp (↑(2 * Real.pi * ((1 - c) * t₀ + c * H t₀)) * Complex.I) = Φ z := by
      have := congrFun hcomp_eq 0; simpa [γ₂] using this.symm
    rw [← hΦz_form]; ring
  -- Upper-triangular matrix in basis `{z, 2π I * z}` → injective → bijective!
  have hinj : Function.Injective (fderiv ℝ Φ z) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    let u : ℂ := w * z⁻¹
    let a : ℝ := u.re
    let b : ℝ := u.im / (2 * Real.pi)
    have hw_split : w = a • z + b • (↑(2 * Real.pi) * Complex.I * z) := by
      have hu : u = ↑a + ↑(2 * Real.pi * b) * Complex.I := by
        apply Complex.ext <;> simp [a, b, mul_div_cancel₀ _ (show (2 * Real.pi : ℝ) ≠ 0 by positivity)]
      calc w = u * z := by dsimp [u]; rw [mul_assoc, inv_mul_cancel₀ hz, mul_one]
        _ = (↑a + ↑(2 * Real.pi * b) * Complex.I) * z := by rw [hu]
        _ = a • z + b • (↑(2 * Real.pi) * Complex.I * z) := by simp [Complex.real_smul]; ring
    rw [hw_split, map_add, map_smul, map_smul, hrad, htang] at hw
    have hfac : (↑a + ↑(a * c_rad + b * (2 * Real.pi * dΨ)) * Complex.I) * Φ z = 0 := by
      convert hw using 1; simp [Complex.real_smul]; ring
    have hcoef0 := (mul_eq_zero.mp hfac).resolve_right hΦz_ne
    have ha0 : a = 0 := by
      have := congrArg Complex.re hcoef0; simpa using this
    have hb0 : b = 0 := by
      have h := congrArg Complex.im hcoef0
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add, Complex.zero_im] at h
      rw [ha0, zero_mul, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_right (mul_pos (by positivity) hdΨ_pos).ne'
    rw [hw_split, ha0, hb0]; simp
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

end Poincare4DModern.Core
