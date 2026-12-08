/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.DiffTop.SmoothFlow
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusStraighten4D

/-!
# Frontier #3 Path Alpha — Module `ChildALead_07`: Exact 4D Double-Hit Finger-Push Model Diffeomorphism
(`BKKPR15_16Stage4_SwarmP1AF3_ChildALead_07_FingerMoveModel4D`)

Constructs the compactly supported `C^∞` 4D model double-hit finger-push diffeomorphism
(BKKPR Ch. 15–16, Figs. 15.6 & 16.12) in pure Euclidean `Euc 4 = Euc 2 × Euc 2` coordinates
`(x₀, x₁; v₀, v₁)` (where `(x₀, x₁)` are local Stage-1 torus coordinates with `∂(G.C y) = {x₁ = 0}`,
`S1.T y.1 = {‖v‖ ≤ 1}`, exterior normal collar `{1 < ‖v‖ < 1 + ε_ext}`, and cap wall
`Wall_y = {x₁ = 0, v₁ = 0, v₀ ≥ 1}` for `isB = false` or `v₀ ≤ -1` for `isB = true`):

1. **Zero-ODE Exact Iterated-Möbius 4D `SmoothEucDiffeo 4`**:
   Uses an `N`-fold iterate of a single compactly supported 2D real Möbius cutoff step
   `σ_ε(t, w) = w + β(‖w‖) • (mobius2D (t * ε) w - w)` in the normal `v`-fiber controlled by the
   flat-top smooth bump `χ(x₀, x₁) = fingerFlatBump` on the torus coordinates `(x₀, x₁)`.
   Because every iterate on `closedBall 0 r_in` stays strictly inside `{‖w‖ < r_cut}` where `β = 1`,
   the `N`-fold iterate equals the exact Möbius transformation `mobius2D (aSeq N (χ * ε))` with
   **zero approximation error**, while being identically `id` outside `(-r_x0, r_x0) × (-s_hi, s_hi) × B(0, R_supp) ⊂⊂ (-r_x0, r_x0) × (-s_hi, s_hi) × B(0, 1 + ε_ext)`.
2. **Exact Double-Hit Geometry & Closed-Form Disc Parametrizations**:
   For ANY `0 < ε₁ < ε_ext`, `0 < r_x0`, `0 < s_lo < s_hi` (e.g. `s_lo = 3/8, s_hi = 5/8` placing
   both outer rims strictly inside `K_safe = {|x₁| ∈ [3/8, 5/8]}`):
   - Deletes ALL hits of the pushed sheet `Sheet₁(u₁, u₂) = Φ(0, u₁, R_mid, u₂)` with
     `{x₁ = 0 ∧ v₁ = 0 ∧ -(1 + ε₁) ≤ v₀}` (hence completely clears `Wall_y`),
   - Produces **exactly two** opposite-sign transverse core hits with `T_core = {v = 0}` at
     `(±r_star, 0)` (`s_lo < r_star < s_hi`), with explicit diagonal transverse derivatives,
   - Gives **exact closed-form `C^∞` graph parametrizations** `v ↦ (0, ±x1Plus v, v)` on
     `closedBall 0 R_col` (`1 + ε₁ < R_col < R_mid`) characterizing the exact preimage of
     `{‖v‖ ≤ R}` for EVERY `0 < R ≤ R_col` (both `S1.T y.1 = {‖v‖ ≤ 1}` AND the exterior rim shell
     `{‖v‖ ≤ 1 + ε₁}`!), with BOTH rims `∂D_+`, `∂D_-` disjoint and sitting strictly in
     `s_lo < |x₁| < s_hi` on opposite sides of `∂(G.C y) = {x₁ = 0}`,
   - Preserves `(x₀, x₁)` identically (`(Φ z) 0 = z 0 ∧ (Φ z) 1 = z 1`), so `Sheet₁` touches
     `{|x₁| < s_lo}` ONLY on `{|u₁| < s_lo}` (which stays strictly outside `{‖v‖ ≤ R_col}`!).
3. **Both Basis Sides (`isB = false` and `isB = true`) & Global Manifold Lift**:
   - `childALead07_exists_fingerMoveModel4D` (`isB = false`),
   - `childALead07_exists_fingerMoveModel4D_isB` (`isB = true`, via `v₀ ↦ -v₀` reflection),
   - `childALead07_exists_manifold_fingerMoveDiffeo` (lifts `Φ` through any smooth regular injective
     4D chart `E : U → M` to a global `SmoothDiffeo4D M` equal to `id` outside the support box).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: 4D Diffeomorphism Upgrades & Flat-Top Smooth Transition -/

section DiffeoAndBump

/-- Upgrade any global `C^∞` bijection `f : Euc 4 → Euc 4` with bijective `fderiv` everywhere
to a `SmoothEucDiffeo 4`. -/
lemma childALead07_smoothEucDiffeo4_of_bijective {f : Euc 4 → Euc 4}
    (hf_cd : ContDiff ℝ ∞ f) (hf_bij : Function.Bijective f)
    (hf_df : ∀ z : Euc 4, Function.Bijective (fderiv ℝ f z)) :
    ∃ Φ : SmoothEucDiffeo 4, ∀ z : Euc 4, Φ.toEquiv z = f z := by
  let e : Euc 4 ≃ Euc 4 := Equiv.ofBijective f hf_bij
  have hinv_at : ∀ w : Euc 4, ContDiffAt ℝ ∞ e.symm w := fun w => by
    let u := e.symm w
    let L : Euc 4 ≃L[ℝ] Euc 4 :=
      (LinearEquiv.ofBijective (fderiv ℝ f u).toLinearMap (hf_df u)).toContinuousLinearEquiv
    have hfd : HasFDerivAt f (L : Euc 4 →L[ℝ] Euc 4) u := by
      have hL : (L : Euc 4 →L[ℝ] Euc 4) = fderiv ℝ f u := ContinuousLinearMap.ext fun _ => rfl
      rw [hL]; exact (hf_cd.differentiable (by simp) u).hasFDerivAt
    let ph := (hf_cd.contDiffAt (x := u)).toOpenPartialHomeomorph f hfd (by simp)
    have hph_cd : ContDiffAt ℝ ∞ ph.symm (f u) :=
      (hf_cd.contDiffAt (x := u)).to_localInverse hfd (by simp)
    have huw : f u = w := e.apply_symm_apply w
    have hsrc : w ∈ ph.target :=
      huw ▸ (hf_cd.contDiffAt (x := u)).image_mem_toOpenPartialHomeomorph_target hfd (by simp)
    have hev : e.symm =ᶠ[𝓝 w] ph.symm := by
      filter_upwards [ph.open_target.mem_nhds hsrc] with y hy
      have h1 : f (ph.symm y) = y := ph.right_inv hy
      exact e.injective ((e.apply_symm_apply y).trans h1.symm)
    exact (huw ▸ hph_cd).congr_of_eventuallyEq hev
  exact ⟨⟨e, hf_cd, contDiff_iff_contDiffAt.mpr hinv_at⟩, fun _ => rfl⟩

/-- `N`-fold composition of a `SmoothEucDiffeo n`. -/
def childALead07_diffeoIterate {n : ℕ} (Φ : SmoothEucDiffeo n) : ℕ → SmoothEucDiffeo n
  | 0 => SmoothEucDiffeo.refl n
  | k + 1 => (childALead07_diffeoIterate Φ k).trans Φ

lemma childALead07_diffeoIterate_apply {n : ℕ} (Φ : SmoothEucDiffeo n) (k : ℕ) (z : Euc n) :
    (childALead07_diffeoIterate Φ k).toEquiv z = Φ.toEquiv^[k] z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Φ.toEquiv ((childALead07_diffeoIterate Φ k).toEquiv z) = Φ.toEquiv^[k + 1] z
    rw [ih, Function.iterate_succ_apply']

/-- 1D smooth inverse helper: if `f : ℝ → ℝ` is `C^∞` on an open set containing `Icc a b` (`a < b`),
has `deriv f > 0` on `Ioo a b`, `f a = c`, `f b = d` (`c < d`), then `f` has a `C^∞` inverse
`invF : ℝ → ℝ` on `Ioo c d` into `Ioo a b`. -/
private lemma childALead07_exists_smooth_inv_Ioo_inc {f : ℝ → ℝ} {a b c d : ℝ}
    (hab : a < b) (hcd_f : ContDiffOn ℝ ∞ f (Ioo a b)) (hcont : ContinuousOn f (Icc a b))
    (hderiv_pos : ∀ x ∈ Ioo a b, 0 < deriv f x) (hfa : f a = c) (hfb : f b = d) :
    ∃ g : ℝ → ℝ,
      ContDiffOn ℝ ∞ g (Ioo c d) ∧
      (∀ y ∈ Ioo c d, g y ∈ Ioo a b ∧ f (g y) = y) ∧
      (∀ x ∈ Ioo a b, g (f x) = x) := by
  have hmono : StrictMonoOn f (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) hcont (by simpa [interior_Icc] using hderiv_pos)
  have hsurj : ∀ y ∈ Ioo c d, ∃ x ∈ Ioo a b, f x = y := fun y hy => by
    have hmem : y ∈ Icc (f a) (f b) := ⟨hfa ▸ hy.1.le, hfb ▸ hy.2.le⟩
    obtain ⟨x, hx_icc, hfx⟩ := intermediate_value_Icc hab.le hcont hmem
    have hxa : a < x := lt_of_le_of_ne hx_icc.1 fun h => by rw [← h, hfa] at hfx; linarith [hy.1]
    have hxb : x < b := lt_of_le_of_ne hx_icc.2 fun h => by rw [h, hfb] at hfx; linarith [hy.2]
    exact ⟨x, ⟨hxa, hxb⟩, hfx⟩
  let g : ℝ → ℝ := fun y =>
    if hy : y ∈ Ioo c d then Classical.choose (hsurj y hy) else 0
  have hg_prop : ∀ y ∈ Ioo c d, g y ∈ Ioo a b ∧ f (g y) = y := fun y hy => by
    dsimp only [g]; rw [dif_pos hy]; exact Classical.choose_spec (hsurj y hy)
  have hg_left : ∀ x ∈ Ioo a b, g (f x) = x := fun x hx => by
    have hfx_mem : f x ∈ Ioo c d :=
      ⟨hfa ▸ hmono ⟨le_rfl, hab.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1,
       hfb ▸ hmono ⟨hx.1.le, hx.2.le⟩ ⟨hab.le, le_rfl⟩ hx.2⟩
    obtain ⟨hmem, heq⟩ := hg_prop (f x) hfx_mem
    exact hmono.injOn ⟨hmem.1.le, hmem.2.le⟩ ⟨hx.1.le, hx.2.le⟩ heq
  have hg_cd : ContDiffOn ℝ ∞ g (Ioo c d) := fun y hy => by
    refine ContDiffAt.contDiffWithinAt ?_
    obtain ⟨hx_ioo, hfx⟩ := hg_prop y hy
    let x := g y
    have hcd_x : ContDiffAt ℝ ∞ f x := hcd_f.contDiffAt (isOpen_Ioo.mem_nhds hx_ioo)
    have hdp : deriv f x ≠ 0 := (hderiv_pos x hx_ioo).ne'
    let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv f x) hdp)
    have hfd : HasFDerivAt f (L : ℝ →L[ℝ] ℝ) x := by
      have hd1 : HasDerivAt f (deriv f x) x := (hcd_x.differentiableAt (by simp)).hasDerivAt
      simpa [L, ContinuousLinearEquiv.unitsEquivAut, HasDerivAt.hasFDerivAt] using hd1.hasFDerivAt
    let ph := hcd_x.toOpenPartialHomeomorph f hfd (by simp)
    have hph_cd : ContDiffAt ℝ ∞ ph.symm (f x) := hcd_x.to_localInverse hfd (by simp)
    have hsrc : y ∈ ph.target :=
      hfx ▸ hcd_x.image_mem_toOpenPartialHomeomorph_target hfd (by simp)
    have hcont_symm : ContinuousAt ph.symm y := (hfx ▸ hph_cd).continuousAt
    have hmem_ioo : ∀ᶠ z in 𝓝 y, ph.symm z ∈ Ioo a b := by
      have h0 : ph.symm y = x := by
        rw [← hfx]; exact ph.left_inv (hcd_x.mem_toOpenPartialHomeomorph_source hfd (by simp))
      exact hcont_symm.eventually (isOpen_Ioo.mem_nhds (h0.symm ▸ hx_ioo))
    have hev : g =ᶠ[𝓝 y] ph.symm := by
      filter_upwards [ph.open_target.mem_nhds hsrc, isOpen_Ioo.mem_nhds hy, hmem_ioo] with z hz hz_cd hz_ab
      have hfz : f (ph.symm z) = z := ph.right_inv hz
      rw [← hfz, hg_left (ph.symm z) hz_ab]
    exact (hfx ▸ hph_cd).congr_of_eventuallyEq hev
  exact ⟨g, hg_cd, hg_prop, hg_left⟩

/-- Even flat-top smooth bump equal to `1` on `|s| ≤ s_lo`, `0` on `|s| ≥ s_hi`, and strictly
decreasing with negative derivative on `(s_lo, s_hi)`. -/
def fingerFlatBump (s_lo s_hi : ℝ) (s : ℝ) : ℝ :=
  1 - Real.smoothTransition ((s ^ 2 - s_lo ^ 2) / (s_hi ^ 2 - s_lo ^ 2))

lemma fingerFlatBump_contDiff (s_lo s_hi : ℝ) : ContDiff ℝ ∞ (fingerFlatBump s_lo s_hi) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_id.pow 2).sub contDiff_const).div_const _))

lemma fingerFlatBump_even (s_lo s_hi s : ℝ) :
    fingerFlatBump s_lo s_hi (-s) = fingerFlatBump s_lo s_hi s := by
  simp [fingerFlatBump]

lemma fingerFlatBump_bounds (s_lo s_hi s : ℝ) :
    0 ≤ fingerFlatBump s_lo s_hi s ∧ fingerFlatBump s_lo s_hi s ≤ 1 := by
  unfold fingerFlatBump
  constructor <;> linarith [Real.smoothTransition.nonneg ((s ^ 2 - s_lo ^ 2) / (s_hi ^ 2 - s_lo ^ 2)),
    Real.smoothTransition.le_one ((s ^ 2 - s_lo ^ 2) / (s_hi ^ 2 - s_lo ^ 2))]

lemma fingerFlatBump_eq_one {s_lo s_hi s : ℝ} (hlo : 0 < s_lo) (hlh : s_lo < s_hi)
    (hs : |s| ≤ s_lo) : fingerFlatBump s_lo s_hi s = 1 := by
  unfold fingerFlatBump
  have hden : 0 < s_hi ^ 2 - s_lo ^ 2 := by nlinarith
  have hnum : s ^ 2 - s_lo ^ 2 ≤ 0 := by nlinarith [sq_abs s, abs_nonneg s]
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden.le), sub_zero]

lemma fingerFlatBump_eq_zero {s_lo s_hi s : ℝ} (hlo : 0 < s_lo) (hlh : s_lo < s_hi)
    (hs : s_hi ≤ |s|) : fingerFlatBump s_lo s_hi s = 0 := by
  unfold fingerFlatBump
  have hden : 0 < s_hi ^ 2 - s_lo ^ 2 := by nlinarith
  have hge : 1 ≤ (s ^ 2 - s_lo ^ 2) / (s_hi ^ 2 - s_lo ^ 2) :=
    (one_le_div hden).mpr (by nlinarith [sq_abs s, abs_nonneg s])
  rw [Real.smoothTransition.one_of_one_le hge, sub_self]

private lemma childALead07_hasDerivAt_expNegInvGlue_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt expNegInvGlue (Real.exp (-x⁻¹) * x⁻¹ ^ 2) x := by
  have h1 : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹)) (Real.exp (-x⁻¹) * (-( -(x ^ 2)⁻¹))) x :=
    ((hasDerivAt_inv hx.ne').neg).exp
  have h2 : Real.exp (-x⁻¹) * -(-(x ^ 2)⁻¹) = Real.exp (-x⁻¹) * x⁻¹ ^ 2 := by
    rw [neg_neg, inv_pow]
  rw [h2] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  simp [expNegInvGlue, not_le.mpr hy]

private lemma childALead07_hasDerivAt_smoothTransition_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt Real.smoothTransition
      ((Real.exp (-x⁻¹) * x⁻¹ ^ 2 * expNegInvGlue (1 - x) +
        expNegInvGlue x * (Real.exp (-(1 - x)⁻¹) * (1 - x)⁻¹ ^ 2)) /
        (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2) x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hg : HasDerivAt expNegInvGlue (Real.exp (-x⁻¹) * x⁻¹ ^ 2) x :=
    childALead07_hasDerivAt_expNegInvGlue_of_pos hx.1
  have hh_inner : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
  have hh : HasDerivAt (fun y => expNegInvGlue (1 - y))
      (-(Real.exp (-(1 - x)⁻¹) * (1 - x)⁻¹ ^ 2)) x := by
    have hcomp := (childALead07_hasDerivAt_expNegInvGlue_of_pos h1x).comp x hh_inner
    simpa [Function.comp_def] using hcomp
  have hdiv := hg.fun_div (hg.fun_add hh) (Real.smoothTransition.pos_denom x).ne'
  have hfun : Real.smoothTransition =
      fun y => expNegInvGlue y / (expNegInvGlue y + expNegInvGlue (1 - y)) := rfl
  rw [hfun]
  convert hdiv using 1
  ring

lemma fingerFlatBump_deriv_neg {s_lo s_hi s : ℝ} (hlo : 0 < s_lo) (hlh : s_lo < s_hi)
    (hs : s ∈ Ioo s_lo s_hi) : deriv (fingerFlatBump s_lo s_hi) s < 0 := by
  have hden : 0 < s_hi ^ 2 - s_lo ^ 2 := by nlinarith
  let q : ℝ → ℝ := fun x => (x ^ 2 - s_lo ^ 2) / (s_hi ^ 2 - s_lo ^ 2)
  have hqs_mem : q s ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (by nlinarith [hs.1]) hden, (div_lt_one hden).mpr (by nlinarith [hs.2])⟩
  have hq_deriv : HasDerivAt q (2 * s / (s_hi ^ 2 - s_lo ^ 2)) s := by
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 - s_lo ^ 2) (2 * s) s := by
      simpa using ((hasDerivAt_pow 2 s).sub_const (s_lo ^ 2))
    exact h1.div_const (s_hi ^ 2 - s_lo ^ 2)
  have hst_deriv := childALead07_hasDerivAt_smoothTransition_of_mem_Ioo hqs_mem
  have hcomp : HasDerivAt (fingerFlatBump s_lo s_hi)
      (-((Real.exp (-(q s)⁻¹) * (q s)⁻¹ ^ 2 * expNegInvGlue (1 - q s) +
          expNegInvGlue (q s) * (Real.exp (-(1 - q s)⁻¹) * (1 - q s)⁻¹ ^ 2)) /
        (expNegInvGlue (q s) + expNegInvGlue (1 - q s)) ^ 2 * (2 * s / (s_hi ^ 2 - s_lo ^ 2)))) s := by
    have h1 := (hst_deriv.comp s hq_deriv).const_sub (1 : ℝ)
    simpa [fingerFlatBump, q, Function.comp_def] using h1
  rw [hcomp.deriv]
  have h1 : 0 < expNegInvGlue (q s) := expNegInvGlue.pos_of_pos hqs_mem.1
  have h2 : 0 < expNegInvGlue (1 - q s) := expNegInvGlue.pos_of_pos (sub_pos.mpr hqs_mem.2)
  have h3 : 0 < Real.exp (-(q s)⁻¹) * (q s)⁻¹ ^ 2 * expNegInvGlue (1 - q s) := by
    have : 0 < (q s)⁻¹ := inv_pos.mpr hqs_mem.1; positivity
  have h4 : 0 < expNegInvGlue (q s) * (Real.exp (-(1 - q s)⁻¹) * (1 - q s)⁻¹ ^ 2) := by
    have : 0 < (1 - q s)⁻¹ := inv_pos.mpr (sub_pos.mpr hqs_mem.2); positivity
  have h5 : 0 < 2 * s / (s_hi ^ 2 - s_lo ^ 2) := div_pos (by linarith [hs.1]) hden
  have h6 : 0 < (expNegInvGlue (q s) + expNegInvGlue (1 - q s)) ^ 2 := by positivity
  have hpos : 0 < (Real.exp (-(q s)⁻¹) * (q s)⁻¹ ^ 2 * expNegInvGlue (1 - q s) +
      expNegInvGlue (q s) * (Real.exp (-(1 - q s)⁻¹) * (1 - q s)⁻¹ ^ 2)) /
    (expNegInvGlue (q s) + expNegInvGlue (1 - q s)) ^ 2 * (2 * s / (s_hi ^ 2 - s_lo ^ 2)) :=
    mul_pos (div_pos (add_pos h3 h4) h6) h5
  linarith

lemma fingerFlatBump_exists_smooth_inv {s_lo s_hi : ℝ} (hlo : 0 < s_lo) (hlh : s_lo < s_hi) :
    ∃ invB : ℝ → ℝ,
      ContDiffOn ℝ ∞ invB (Ioo 0 1) ∧
      (∀ t ∈ Ioo 0 1, invB t ∈ Ioo s_lo s_hi ∧ fingerFlatBump s_lo s_hi (invB t) = t) ∧
      (∀ s ∈ Ioo s_lo s_hi, invB (fingerFlatBump s_lo s_hi s) = s) := by
  let f : ℝ → ℝ := fun x => 1 - fingerFlatBump s_lo s_hi x
  have hf_cd : ContDiff ℝ ∞ f := contDiff_const.sub (fingerFlatBump_contDiff s_lo s_hi)
  have hf_deriv : ∀ x ∈ Ioo s_lo s_hi, 0 < deriv f x := fun x hx => by
    have hd : HasDerivAt f (-(deriv (fingerFlatBump s_lo s_hi) x)) x := by
      simpa [f] using ((fingerFlatBump_contDiff s_lo s_hi).differentiable (by simp) x).hasDerivAt.const_sub (1 : ℝ)
    rw [hd.deriv]; linarith [fingerFlatBump_deriv_neg hlo hlh hx]
  have hfa : f s_lo = 0 := by
    dsimp only [f]; rw [fingerFlatBump_eq_one hlo hlh (by rw [abs_of_pos hlo])]; norm_num
  have hfb : f s_hi = 1 := by
    dsimp only [f]; rw [fingerFlatBump_eq_zero hlo hlh (by rw [abs_of_pos (hlo.trans hlh)])]; norm_num
  obtain ⟨g, hg_cd, hg_prop, hg_left⟩ :=
    childALead07_exists_smooth_inv_Ioo_inc hlh hf_cd.contDiffOn hf_cd.continuous.continuousOn hf_deriv hfa hfb
  let invB : ℝ → ℝ := fun t => g (1 - t)
  refine ⟨invB, hg_cd.comp (contDiff_const.sub contDiff_id).contDiffOn
    (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩), fun t ht => ?_, fun s hs => ?_⟩
  · obtain ⟨hmem, heq⟩ := hg_prop (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact ⟨hmem, by dsimp only [f] at heq; linarith⟩
  · have h1 : f s = 1 - fingerFlatBump s_lo s_hi s := rfl
    simpa [invB, h1] using hg_left s hs

end DiffeoAndBump

/-! ## Section 2: Exact Real 2D Möbius Group, Rational Iteration, & Closed-Form Chord Inverse -/

section Mobius2D

/-- Denominator `|1 - s w|² = (1 - s u)² + (s y)²` of the real 2D hyperbolic translation `mobius2D`. -/
def mobius2DDen (s : ℝ) (w : Euc 2) : ℝ :=
  (1 - s * w 0) ^ 2 + (s * w 1) ^ 2

/-- Real 2D hyperbolic translation `w ↦ (w - s) / (1 - s w)` of the unit disc in `Euc 2`. -/
def mobius2D (s : ℝ) (w : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![
    ((w 0 - s) * (1 - s * w 0) - s * (w 1) ^ 2) / mobius2DDen s w,
    (w 1 * (1 - s ^ 2)) / mobius2DDen s w]

private lemma euc2_norm_sq (w : Euc 2) : ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

lemma mobius2DDen_pos {s : ℝ} {w : Euc 2} (hsw : |s| * ‖w‖ < 1) : 0 < mobius2DDen s w := by
  unfold mobius2DDen
  have hw0 : |w 0| ≤ ‖w‖ := by
    have := PiLp.norm_apply_le w 0; simpa [Real.norm_eq_abs] using this
  have hprod : |s * w 0| < 1 := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hw0 (abs_nonneg s)).trans_lt hsw
  have h1 : 0 < 1 - s * w 0 := by linarith [(abs_lt.mp hprod).2]
  nlinarith [sq_nonneg (s * w 1)]

lemma mobius2D_zero (w : Euc 2) : mobius2D 0 w = w := by
  ext i; fin_cases i <;> simp [mobius2D, mobius2DDen]

lemma mobius2D_norm_sq {s : ℝ} {w : Euc 2} (hden : 0 < mobius2DDen s w) :
    ‖mobius2D s w‖ ^ 2 = ((w 0 - s) ^ 2 + (w 1) ^ 2) / mobius2DDen s w := by
  rw [euc2_norm_sq]
  simp only [mobius2D, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hd : mobius2DDen s w ≠ 0 := hden.ne'
  unfold mobius2DDen at hd ⊢
  field_simp [hd]
  ring

lemma mobius2D_one_sub_norm_sq {s : ℝ} {w : Euc 2} (hden : 0 < mobius2DDen s w) :
    1 - ‖mobius2D s w‖ ^ 2 = (1 - s ^ 2) * (1 - ‖w‖ ^ 2) / mobius2DDen s w := by
  rw [mobius2D_norm_sq hden, euc2_norm_sq]
  have hd : mobius2DDen s w ≠ 0 := hden.ne'
  unfold mobius2DDen at hd ⊢
  field_simp [hd]
  ring

lemma mobius2D_norm_lt_one {s : ℝ} {w : Euc 2} (hs : |s| < 1) (hw : ‖w‖ < 1) :
    ‖mobius2D s w‖ < 1 := by
  have hsw : |s| * ‖w‖ < 1 := by
    have : |s| * ‖w‖ ≤ |s| * 1 := mul_le_mul_of_nonneg_left hw.le (abs_nonneg s)
    linarith
  have hden := mobius2DDen_pos hsw
  have h1s : 0 < 1 - s ^ 2 := by nlinarith [sq_abs s, abs_nonneg s]
  have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hsub := mobius2D_one_sub_norm_sq hden
  have hpos : 0 < 1 - ‖mobius2D s w‖ ^ 2 := by rw [hsub]; positivity
  nlinarith [norm_nonneg (mobius2D s w)]

lemma mobius2D_norm_le {s : ℝ} {w : Euc 2} (hs : |s| < 1) (hw : ‖w‖ ≤ 1) :
    ‖mobius2D s w‖ ≤ (‖w‖ + |s|) / (1 + |s| * ‖w‖) := by
  have hsw : |s| * ‖w‖ < 1 := by
    have : |s| * ‖w‖ ≤ |s| * 1 := mul_le_mul_of_nonneg_left hw (abs_nonneg s)
    linarith
  have hden := mobius2DDen_pos hsw
  have hden2 : 0 < 1 + |s| * ‖w‖ := by positivity
  have hle_sq : ‖mobius2D s w‖ ^ 2 ≤ ((‖w‖ + |s|) / (1 + |s| * ‖w‖)) ^ 2 := by
    rw [mobius2D_norm_sq hden, div_pow, div_le_div_iff₀ hden (pow_pos hden2 2)]
    have hw_sq := euc2_norm_sq w
    have hw0 : |w 0| ≤ ‖w‖ := by
      have := PiLp.norm_apply_le w 0; simpa [Real.norm_eq_abs] using this
    have hsu : s * w 0 ≤ |s| * ‖w‖ :=
      (le_abs_self (s * w 0)).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hw0 (abs_nonneg s))
    have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith [sq_abs s, abs_nonneg s]
    have h1r : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have hdiff : ((‖w‖ + |s|) ^ 2 * mobius2DDen s w) -
        (((w 0 - s) ^ 2 + (w 1) ^ 2) * (1 + |s| * ‖w‖) ^ 2) =
        2 * (|s| * ‖w‖ - s * w 0) * (1 - ‖w‖ ^ 2) * (1 - s ^ 2) := by
      unfold mobius2DDen
      have hsq_s : |s| ^ 2 = s ^ 2 := sq_abs s
      have hy2 : (w 1) ^ 2 = ‖w‖ ^ 2 - (w 0) ^ 2 := by linarith
      rw [hy2]
      calc ((‖w‖ + |s|) ^ 2 * ((1 - s * w 0) ^ 2 + (s ^ 2 * (‖w‖ ^ 2 - (w 0) ^ 2)))) -
            (((w 0 - s) ^ 2 + (‖w‖ ^ 2 - (w 0) ^ 2)) * (1 + |s| * ‖w‖) ^ 2)
          = ((‖w‖ + |s|) ^ 2 * (1 - 2 * s * w 0 + |s| ^ 2 * ‖w‖ ^ 2)) -
            ((‖w‖ ^ 2 - 2 * s * w 0 + |s| ^ 2) * (1 + |s| * ‖w‖) ^ 2) := by rw [hsq_s]; ring
        _ = 2 * (|s| * ‖w‖ - s * w 0) * (1 - ‖w‖ ^ 2) * (1 - |s| ^ 2) := by ring
        _ = 2 * (|s| * ‖w‖ - s * w 0) * (1 - ‖w‖ ^ 2) * (1 - s ^ 2) := by rw [hsq_s]
    have hnn : 0 ≤ 2 * (|s| * ‖w‖ - s * w 0) * (1 - ‖w‖ ^ 2) * (1 - s ^ 2) := by
      have : 0 ≤ |s| * ‖w‖ - s * w 0 := sub_nonneg.mpr hsu
      positivity
    linarith
  have hrhs_nn : 0 ≤ (‖w‖ + |s|) / (1 + |s| * ‖w‖) := by positivity
  nlinarith [norm_nonneg (mobius2D s w)]

private def euc2ToComplex (w : Euc 2) : ℂ := ⟨w 0, w 1⟩

private lemma euc2ToComplex_inj : Function.Injective euc2ToComplex := fun a b h => by
  ext i; fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

private lemma mobius2D_toComplex {s : ℝ} {w : Euc 2} (hden : 0 < mobius2DDen s w) :
    euc2ToComplex (mobius2D s w) = (euc2ToComplex w - (s : ℂ)) / (1 - (s : ℂ) * euc2ToComplex w) := by
  have hns : Complex.normSq (1 - (s : ℂ) * euc2ToComplex w) = mobius2DDen s w := by
    simp [Complex.normSq_apply, euc2ToComplex, mobius2DDen]; ring
  apply Complex.ext
  · simp only [euc2ToComplex, mobius2D, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Complex.div_re, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, hns]
    ring
  · simp only [euc2ToComplex, mobius2D, WithLp.ofLp_toLp, Matrix.cons_val_one,
      Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, hns]
    ring

lemma mobius2D_comp {s₁ s₂ : ℝ} {w : Euc 2}
    (hs₁ : |s₁| < 1) (hs₂ : |s₂| < 1) (hw : ‖w‖ < 1) :
    mobius2D s₁ (mobius2D s₂ w) = mobius2D ((s₁ + s₂) / (1 + s₁ * s₂)) w := by
  have h12_pos : 0 < 1 + s₁ * s₂ := by
    have : |s₁ * s₂| < 1 := by
      rw [abs_mul]
      calc |s₁| * |s₂| ≤ |s₁| * 1 := mul_le_mul_of_nonneg_left hs₂.le (abs_nonneg s₁)
        _ < 1 := by linarith
    linarith [(abs_lt.mp this).1]
  have hsum_lt : |(s₁ + s₂) / (1 + s₁ * s₂)| < 1 := by
    rw [abs_div, abs_of_pos h12_pos, div_lt_one h12_pos]
    have h1 : 0 < (1 - s₁ ^ 2) * (1 - s₂ ^ 2) := by
      have ha : 0 < 1 - s₁ ^ 2 := by nlinarith [sq_abs s₁, abs_nonneg s₁]
      have hb : 0 < 1 - s₂ ^ 2 := by nlinarith [sq_abs s₂, abs_nonneg s₂]
      positivity
    have hsq : (s₁ + s₂) ^ 2 < (1 + s₁ * s₂) ^ 2 := by nlinarith
    nlinarith [sq_abs (s₁ + s₂), abs_nonneg (s₁ + s₂)]
  have hw2 : ‖mobius2D s₂ w‖ < 1 := mobius2D_norm_lt_one hs₂ hw
  have hden2 : 0 < mobius2DDen s₂ w := mobius2DDen_pos (by
    have : |s₂| * ‖w‖ ≤ |s₂| * 1 := mul_le_mul_of_nonneg_left hw.le (abs_nonneg s₂); linarith)
  have hden1 : 0 < mobius2DDen s₁ (mobius2D s₂ w) := mobius2DDen_pos (by
    have : |s₁| * ‖mobius2D s₂ w‖ ≤ |s₁| * 1 := mul_le_mul_of_nonneg_left hw2.le (abs_nonneg s₁); linarith)
  have hden12 : 0 < mobius2DDen ((s₁ + s₂) / (1 + s₁ * s₂)) w := mobius2DDen_pos (by
    have : |(s₁ + s₂) / (1 + s₁ * s₂)| * ‖w‖ ≤ |(s₁ + s₂) / (1 + s₁ * s₂)| * 1 :=
      mul_le_mul_of_nonneg_left hw.le (abs_nonneg _); linarith)
  have hnz : ∀ (s : ℝ) (u : Euc 2), 0 < mobius2DDen s u → (1 - (s : ℂ) * euc2ToComplex u) ≠ 0 := by
    intro s u hd h0
    have hns : Complex.normSq (1 - (s : ℂ) * euc2ToComplex u) = mobius2DDen s u := by
      simp [Complex.normSq_apply, euc2ToComplex, mobius2DDen]; ring
    rw [h0, map_zero] at hns; linarith
  have hc1 := hnz s₁ (mobius2D s₂ w) hden1
  have hc2 := hnz s₂ w hden2
  have hc12 := hnz ((s₁ + s₂) / (1 + s₁ * s₂)) w hden12
  have h12c : (1 : ℂ) + (s₁ : ℂ) * (s₂ : ℂ) ≠ 0 := by
    exact_mod_cast h12_pos.ne'
  apply euc2ToComplex_inj
  rw [mobius2D_toComplex hden1, mobius2D_toComplex hden2, mobius2D_toComplex hden12]
  rw [mobius2D_toComplex hden2] at hc1
  push_cast at hc12 ⊢
  field_simp [hc1, hc2, hc12, h12c]
  ring

lemma mobius2D_chord_norm_ge {s r_mid y : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hrm0 : 0 < r_mid) (hrm1 : r_mid < 1) (hge : r_mid ≤ s) :
    (s - r_mid) / (1 - s * r_mid) ≤ ‖mobius2D s (WithLp.toLp 2 ![r_mid, y])‖ := by
  have h1sr : 0 < 1 - s * r_mid := by nlinarith
  have hden : 0 < mobius2DDen s (WithLp.toLp 2 ![r_mid, y]) := by
    unfold mobius2DDen; simp; nlinarith [sq_nonneg (s * y)]
  have hsq : ((s - r_mid) / (1 - s * r_mid)) ^ 2 ≤ ‖mobius2D s (WithLp.toLp 2 ![r_mid, y])‖ ^ 2 := by
    rw [mobius2D_norm_sq hden, div_pow, div_le_div_iff₀ (pow_pos h1sr 2) hden]
    simp only [mobius2DDen, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hdiff : ((r_mid - s) ^ 2 + y ^ 2) * (1 - s * r_mid) ^ 2 -
        (s - r_mid) ^ 2 * ((1 - s * r_mid) ^ 2 + (s * y) ^ 2) =
        y ^ 2 * (1 - s ^ 2) * (1 + s ^ 2 - 2 * s * r_mid) := by ring
    have h1s2 : 0 < 1 - s ^ 2 := by nlinarith
    have hmid : 0 < 1 + s ^ 2 - 2 * s * r_mid := by nlinarith [sq_nonneg (1 - s)]
    have hnn : 0 ≤ y ^ 2 * (1 - s ^ 2) * (1 + s ^ 2 - 2 * s * r_mid) := by positivity
    linarith
  have hlhs_nn : 0 ≤ (s - r_mid) / (1 - s * r_mid) := div_nonneg (sub_nonneg.mpr hge) h1sr.le
  nlinarith [norm_nonneg (mobius2D s (WithLp.toLp 2 ![r_mid, y]))]

/-- Rational `k`-fold Möbius parameter composition `aSeq k s = tanh(k * artanh(s))`. -/
def mobiusASeq : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k + 1, s => (s + mobiusASeq k s) / (1 + s * mobiusASeq k s)

lemma mobiusASeq_zero (k : ℕ) : mobiusASeq k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [mobiusASeq, ih]

lemma mobiusASeq_bounds (k : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    0 ≤ mobiusASeq k s ∧ mobiusASeq k s < 1 := by
  induction k with
  | zero => exact ⟨le_rfl, zero_lt_one⟩
  | succ k ih =>
    obtain ⟨h0, h1⟩ := ih
    have hden : 0 < 1 + s * mobiusASeq k s := by nlinarith
    refine ⟨div_nonneg (by linarith) hden.le, (div_lt_one hden).mpr (by nlinarith)⟩

lemma mobiusASeq_mono_step (k : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    mobiusASeq k s ≤ mobiusASeq (k + 1) s := by
  obtain ⟨h0, h1⟩ := mobiusASeq_bounds k hs0 hs1
  have hden : 0 < 1 + s * mobiusASeq k s := by nlinarith
  rw [mobiusASeq, le_div_iff₀ hden]
  nlinarith

lemma mobiusASeq_contDiffOn (k : ℕ) : ContDiffOn ℝ ∞ (mobiusASeq k) (Ioo (-1) 1) := by
  induction k with
  | zero => exact contDiffOn_const
  | succ k ih =>
    have hden_ne : ∀ s ∈ Ioo (-1 : ℝ) 1, 1 + s * mobiusASeq k s ≠ 0 := by
      have hbound : ∀ m : ℕ, ∀ s ∈ Ioo (-1 : ℝ) 1, |mobiusASeq m s| < 1 := fun m => by
        induction m with
        | zero => intro s _; simp [mobiusASeq]
        | succ m ihm =>
          intro s hs
          have hms := ihm s hs
          have hs_abs : |s| < 1 := abs_lt.mpr hs
          have hden : 0 < 1 + s * mobiusASeq m s := by
            have : |s * mobiusASeq m s| < 1 := by
              rw [abs_mul]; nlinarith [abs_nonneg s, abs_nonneg (mobiusASeq m s)]
            linarith [(abs_lt.mp this).1]
          rw [mobiusASeq, abs_div, abs_of_pos hden, div_lt_one hden]
          have h1 : 0 < (1 - s ^ 2) * (1 - (mobiusASeq m s) ^ 2) := by
            have ha : 0 < 1 - s ^ 2 := by nlinarith [sq_abs s, abs_nonneg s]
            have hb : 0 < 1 - (mobiusASeq m s) ^ 2 := by nlinarith [sq_abs (mobiusASeq m s), abs_nonneg (mobiusASeq m s)]
            positivity
          have hsq : (s + mobiusASeq m s) ^ 2 < (1 + s * mobiusASeq m s) ^ 2 := by nlinarith
          nlinarith [sq_abs (s + mobiusASeq m s), abs_nonneg (s + mobiusASeq m s)]
      intro s hs
      have hms := hbound k s hs
      have hs_abs : |s| < 1 := abs_lt.mpr hs
      have : |s * mobiusASeq k s| < 1 := by
        rw [abs_mul]; nlinarith [abs_nonneg s, abs_nonneg (mobiusASeq k s)]
      linarith [(abs_lt.mp this).1]
    exact (contDiffOn_id.add ih).div (contDiffOn_const.add (contDiffOn_id.mul ih)) hden_ne

lemma mobiusASeq_deriv_pos {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    0 < deriv (mobiusASeq k) s := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hs_mem : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hs1⟩
    obtain ⟨ha0, ha1⟩ := mobiusASeq_bounds k hs0 hs1
    have hden : 0 < 1 + s * mobiusASeq k s := by nlinarith
    have ha_diff : DifferentiableAt ℝ (mobiusASeq k) s :=
      ((mobiusASeq_contDiffOn k).contDiffAt (isOpen_Ioo.mem_nhds hs_mem)).differentiableAt (by simp)
    have hnum_d : HasDerivAt (fun x => x + mobiusASeq k x) (1 + deriv (mobiusASeq k) s) s :=
      (hasDerivAt_id s).add ha_diff.hasDerivAt
    have hden_d : HasDerivAt (fun x => 1 + x * mobiusASeq k x)
        (mobiusASeq k s + s * deriv (mobiusASeq k) s) s := by
      have hm := (hasDerivAt_id s).mul ha_diff.hasDerivAt
      simpa using (hasDerivAt_const s (1 : ℝ)).add hm
    have hq := hnum_d.div hden_d hden.ne'
    have hderiv_eq : deriv (mobiusASeq (k + 1)) s =
        ((1 - (mobiusASeq k s) ^ 2) + (1 - s ^ 2) * deriv (mobiusASeq k) s) /
          (1 + s * mobiusASeq k s) ^ 2 := by
      rw [show mobiusASeq (k + 1) = fun x => (x + mobiusASeq k x) / (1 + x * mobiusASeq k x) from rfl,
        hq.deriv]
      ring
    rw [hderiv_eq]
    have h1a : 0 < 1 - (mobiusASeq k s) ^ 2 := by nlinarith
    have h1s : 0 < 1 - s ^ 2 := by nlinarith
    have hda_nn : 0 ≤ deriv (mobiusASeq k) s := by
      cases k with
      | zero => simp [mobiusASeq]
      | succ m => exact (ih (Nat.succ_le_succ (Nat.zero_le m))).le
    exact div_pos (by nlinarith) (pow_pos hden 2)

lemma mobiusASeq_reaches {a ε : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (N : ℕ) (ε_star : ℝ), 1 ≤ N ∧ 0 < ε_star ∧ ε_star ≤ ε ∧ mobiusASeq N ε_star = a := by
  have hstep_pos : 0 < ε * (1 - a ^ 2) / 2 := by
    have : 0 < 1 - a ^ 2 := by nlinarith
    positivity
  obtain ⟨N0, hN0⟩ := exists_nat_gt (a / (ε * (1 - a ^ 2) / 2))
  let N : ℕ := max 1 N0
  have hN1 : 1 ≤ N := le_max_left _ _
  have hreach : a ≤ mobiusASeq N ε := by
    by_contra hlt
    push Not at hlt
    have hall : ∀ k ≤ N, mobiusASeq k ε < a := fun k hk => by
      have hmono : ∀ m : ℕ, mobiusASeq k ε ≤ mobiusASeq (k + m) ε := fun m => by
        induction m with
        | zero => exact le_rfl
        | succ m ihm => exact ihm.trans (mobiusASeq_mono_step (k + m) hε0.le hε1)
      have hle : mobiusASeq k ε ≤ mobiusASeq N ε := by
        have := hmono (N - k); rwa [Nat.add_sub_of_le hk] at this
      exact hle.trans_lt hlt
    have hind : ∀ k ≤ N, (k : ℝ) * (ε * (1 - a ^ 2) / 2) ≤ mobiusASeq k ε := fun k => by
      induction k with
      | zero => intro _; simp [mobiusASeq]
      | succ k ih =>
        intro hk
        have hkN : k ≤ N := Nat.le_of_succ_le hk
        have hprev := ih hkN
        have hka : mobiusASeq k ε < a := hall k hkN
        obtain ⟨h0, h1⟩ := mobiusASeq_bounds k hε0.le hε1
        have hden : 0 < 1 + ε * mobiusASeq k ε := by nlinarith
        have hden_le : 1 + ε * mobiusASeq k ε ≤ 2 := by nlinarith
        have hdiff : mobiusASeq (k + 1) ε - mobiusASeq k ε =
            ε * (1 - (mobiusASeq k ε) ^ 2) / (1 + ε * mobiusASeq k ε) := by
          rw [mobiusASeq]; field_simp [hden.ne']; ring
        have hstep : ε * (1 - a ^ 2) / 2 ≤ mobiusASeq (k + 1) ε - mobiusASeq k ε := by
          rw [hdiff, div_le_div_iff₀ (by norm_num) hden]
          have : 1 - a ^ 2 ≤ 1 - (mobiusASeq k ε) ^ 2 := by nlinarith
          have : 0 ≤ ε * (1 - a ^ 2) := by have : 0 < 1 - a ^ 2 := by nlinarith; positivity
          nlinarith
        push_cast; linarith
    have hN_bound := hind N le_rfl
    have hN_gt : a < (N : ℝ) * (ε * (1 - a ^ 2) / 2) := by
      have h1 : (N0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right 1 N0
      have h2 : a / (ε * (1 - a ^ 2) / 2) < (N : ℝ) := hN0.trans_le h1
      exact (div_lt_iff₀ hstep_pos).mp h2
    linarith
  have hcont : ContinuousOn (mobiusASeq N) (Icc 0 ε) :=
    (mobiusASeq_contDiffOn N).continuousOn.mono fun s hs => ⟨by linarith [hs.1], hs.2.trans_lt hε1⟩
  have hmem : a ∈ Icc (mobiusASeq N 0) (mobiusASeq N ε) := ⟨by rw [mobiusASeq_zero]; exact ha0.le, hreach⟩
  obtain ⟨ε_star, hεs_icc, hεs_eq⟩ := intermediate_value_Icc hε0.le hcont hmem
  have hεs_pos : 0 < ε_star := lt_of_le_of_ne hεs_icc.1 fun h => by
    rw [← h, mobiusASeq_zero] at hεs_eq; linarith
  exact ⟨N, ε_star, hN1, hεs_pos, hεs_icc.2, hεs_eq⟩

/-- Closed-form inverse components for `(s, y) ↦ mobius2D s (r_mid, y)` on `ball 0 1`. -/
def mobiusChordB (r_mid : ℝ) (w : Euc 2) : ℝ :=
  1 + ((w 0) ^ 2 + (w 1) ^ 2) - 2 * r_mid * w 0

def mobiusChordDelta (r_mid : ℝ) (w : Euc 2) : ℝ :=
  (1 - ((w 0) ^ 2 + (w 1) ^ 2)) ^ 2 + 4 * (1 - r_mid ^ 2) * (w 1) ^ 2

def mobiusChordSInv (r_mid : ℝ) (w : Euc 2) : ℝ :=
  2 * (r_mid - w 0) / (mobiusChordB r_mid w + Real.sqrt (mobiusChordDelta r_mid w))

def mobiusChordYInv (r_mid : ℝ) (w : Euc 2) : ℝ :=
  let s := mobiusChordSInv r_mid w
  (w 1 * (1 - s ^ 2)) / ((1 + s * w 0) ^ 2 + (s * w 1) ^ 2)

lemma mobiusChordB_pos {r_mid : ℝ} {w : Euc 2} (hrm0 : 0 < r_mid) (hrm1 : r_mid < 1) (hw : ‖w‖ < 1) :
    0 < mobiusChordB r_mid w := by
  unfold mobiusChordB
  have hwsq := euc2_norm_sq w
  have hw0 : |w 0| ≤ ‖w‖ := by
    have := PiLp.norm_apply_le w 0; simpa [Real.norm_eq_abs] using this
  have hprod : r_mid * w 0 ≤ ‖w‖ := by
    have : r_mid * w 0 ≤ r_mid * |w 0| := mul_le_mul_of_nonneg_left (le_abs_self _) hrm0.le
    nlinarith [abs_nonneg (w 0)]
  nlinarith [sq_nonneg (1 - ‖w‖)]

lemma mobiusChordDelta_pos {r_mid : ℝ} {w : Euc 2} (hrm1 : r_mid < 1) (hw : ‖w‖ < 1) :
    0 < mobiusChordDelta r_mid w := by
  unfold mobiusChordDelta
  have hwsq := euc2_norm_sq w
  have h1 : 0 < 1 - ((w 0) ^ 2 + (w 1) ^ 2) := by nlinarith [norm_nonneg w]
  have h2 : 0 ≤ 4 * (1 - r_mid ^ 2) * (w 1) ^ 2 := by
    have : 0 ≤ 1 - r_mid ^ 2 := by nlinarith [sq_nonneg r_mid, hrm1]
    positivity
  nlinarith

lemma mobiusChordSInv_bounds {r_col r_star r_mid : ℝ} {w : Euc 2}
    (hrc0 : 0 < r_col) (hrc_rs : r_col < r_star) (hrs_rm : r_star < r_mid) (hrm1 : r_mid < 1)
    (hw : ‖w‖ ≤ r_col) :
    0 < mobiusChordSInv r_mid w ∧
    mobiusChordSInv r_mid w < (r_star + r_mid) / (1 + r_star * r_mid) ∧
    mobius2D (mobiusChordSInv r_mid w) (WithLp.toLp 2 ![r_mid, mobiusChordYInv r_mid w]) = w := by
  have hw1 : ‖w‖ < 1 := hw.trans_lt (hrc_rs.trans (hrs_rm.trans hrm1))
  have hrm0 : 0 < r_mid := hrc0.trans (hrc_rs.trans hrs_rm)
  have hB : 0 < mobiusChordB r_mid w := mobiusChordB_pos hrm0 hrm1 hw1
  have hΔ : 0 < mobiusChordDelta r_mid w := mobiusChordDelta_pos hrm1 hw1
  have hsqΔ : 0 < Real.sqrt (mobiusChordDelta r_mid w) := Real.sqrt_pos.mpr hΔ
  have hw0_le : w 0 ≤ r_col := (le_abs_self _).trans ((by
    have := PiLp.norm_apply_le w 0; simpa [Real.norm_eq_abs] using this : |w 0| ≤ ‖w‖).trans hw)
  have hw0_lt : w 0 < r_mid := hw0_le.trans_lt (hrc_rs.trans hrs_rm)
  let s := mobiusChordSInv r_mid w
  have hs_pos : 0 < s := div_pos (by linarith) (by linarith)
  -- Verify `s < 1` via `Δ - (2(r_mid - u) - B)² = 4 (r_mid - u)(1 - r_mid)((1 + u)² + v²) > 0`:
  have hBΔ_id : mobiusChordDelta r_mid w - (2 * (r_mid - w 0) - mobiusChordB r_mid w) ^ 2 =
      4 * (r_mid - w 0) * (1 - r_mid) * ((1 + w 0) ^ 2 + (w 1) ^ 2) := by
    unfold mobiusChordDelta mobiusChordB; ring
  have hw0_gt : -1 < w 0 := by
    have : |w 0| ≤ ‖w‖ := by have := PiLp.norm_apply_le w 0; simpa [Real.norm_eq_abs] using this
    linarith [(abs_le.mp this).1]
  have hquad_pos : 0 < (1 + w 0) ^ 2 + (w 1) ^ 2 := by nlinarith [sq_nonneg (w 1)]
  have hΔ_gt : (2 * (r_mid - w 0) - mobiusChordB r_mid w) ^ 2 < mobiusChordDelta r_mid w := by
    have : 0 < 4 * (r_mid - w 0) * (1 - r_mid) * ((1 + w 0) ^ 2 + (w 1) ^ 2) := by
      have ha : 0 < r_mid - w 0 := sub_pos.mpr hw0_lt
      have hb : 0 < 1 - r_mid := sub_pos.mpr hrm1
      positivity
    linarith
  have hs_lt1 : s < 1 := by
    dsimp only [s, mobiusChordSInv]
    rw [div_lt_one (by linarith)]
    have hlt_sqrt : 2 * (r_mid - w 0) - mobiusChordB r_mid w < Real.sqrt (mobiusChordDelta r_mid w) := by
      nlinarith [Real.sq_sqrt hΔ.le, hsqΔ]
    linarith
  -- Verify `mobius2D (-s) w = (r_mid, mobiusChordYInv r_mid w)`:
  have hns_abs : |-s| < 1 := by rw [abs_neg, abs_of_pos hs_pos]; exact hs_lt1
  have hden_ns : 0 < mobius2DDen (-s) w := mobius2DDen_pos (by
    have : |-s| * ‖w‖ ≤ |-s| * 1 := mul_le_mul_of_nonneg_left hw1.le (abs_nonneg _); linarith)
  have hquad_zero : (w 0 - r_mid * ((w 0) ^ 2 + (w 1) ^ 2)) * s ^ 2 +
      mobiusChordB r_mid w * s + (w 0 - r_mid) = 0 := by
    dsimp only [s, mobiusChordSInv]
    have hd_ne : (mobiusChordB r_mid w + Real.sqrt (mobiusChordDelta r_mid w)) ≠ 0 := by linarith
    have hsq : Real.sqrt (mobiusChordDelta r_mid w) ^ 2 = mobiusChordDelta r_mid w := Real.sq_sqrt hΔ.le
    field_simp [hd_ne]
    have hrel : (mobiusChordB r_mid w) ^ 2 - 4 * (w 0 - r_mid * ((w 0) ^ 2 + (w 1) ^ 2)) * (w 0 - r_mid) =
        mobiusChordDelta r_mid w := by
      unfold mobiusChordB mobiusChordDelta; ring
    nlinarith [hsq, hrel]
  have hmob_neg : mobius2D (-s) w = WithLp.toLp 2 ![r_mid, mobiusChordYInv r_mid w] := by
    ext i; fin_cases i
    · simp only [mobius2D, mobius2DDen, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hd : (1 - -s * w 0) ^ 2 + (-s * w 1) ^ 2 ≠ 0 := by
        simpa [mobius2DDen] using hden_ns.ne'
      rw [div_eq_iff hd]
      unfold mobiusChordB at hquad_zero
      nlinarith [hquad_zero]
    · simp only [mobius2D, mobius2DDen, mobiusChordYInv, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hs_eq : mobiusChordSInv r_mid w = s := rfl
      rw [hs_eq]; ring_nf
  have hmob_eq : mobius2D s (WithLp.toLp 2 ![r_mid, mobiusChordYInv r_mid w]) = w := by
    rw [← hmob_neg, mobius2D_comp (by rw [abs_of_pos hs_pos]; exact hs_lt1) hns_abs hw1]
    have h0 : (s + -s) / (1 + s * -s) = 0 := by ring
    rw [h0, mobius2D_zero]
  -- Deduce `s < a := (r_star + r_mid) / (1 + r_star * r_mid)` directly from `mobius2D_chord_norm_ge`!
  let a := (r_star + r_mid) / (1 + r_star * r_mid)
  have hs_lt_a : s < a := by
    by_contra hge
    push Not at hge
    have ha_gt_rm : r_mid < a := by
      dsimp only [a]; rw [lt_div_iff₀ (by positivity)]
      have h1 : 0 < r_star * (1 - r_mid ^ 2) := by
        have : 0 < r_star := hrc0.trans hrc_rs
        have : 0 < 1 - r_mid ^ 2 := by nlinarith
        positivity
      linarith
    have hnorm_ge := mobius2D_chord_norm_ge hs_pos.le hs_lt1 hrm0 hrm1 (ha_gt_rm.le.trans hge)
    rw [hmob_eq] at hnorm_ge
    have hmono_frac : r_star ≤ (s - r_mid) / (1 - s * r_mid) := by
      have h1sr : 0 < 1 - s * r_mid := by nlinarith
      have h1ar : 0 < 1 - a * r_mid := by
        dsimp only [a]; have h1 : 0 < 1 + r_star * r_mid := by positivity
        have : 1 - (r_star + r_mid) / (1 + r_star * r_mid) * r_mid =
            (1 - r_mid ^ 2) / (1 + r_star * r_mid) := by field_simp [h1.ne']; ring
        rw [this]; exact div_pos (by nlinarith) h1
      have ha_eq : (a - r_mid) / (1 - a * r_mid) = r_star := by
        dsimp only [a]; have h1 : 0 < 1 + r_star * r_mid := by positivity
        have h2 : 0 < 1 - r_mid ^ 2 := by nlinarith
        field_simp [h1.ne', h1ar.ne', h2.ne']; ring
      rw [← ha_eq, div_le_div_iff₀ h1ar h1sr]
      have : 0 ≤ (s - a) * (1 - r_mid ^ 2) := by
        have : 0 ≤ s - a := sub_nonneg.mpr hge
        have : 0 < 1 - r_mid ^ 2 := by nlinarith
        positivity
      linarith
    linarith
  exact ⟨hs_pos, hs_lt_a, hmob_eq⟩

lemma mobiusChordSInv_zero {r_mid : ℝ} (hrm0 : 0 < r_mid) (hrm1 : r_mid < 1) :
    mobiusChordSInv r_mid 0 = r_mid := by
  unfold mobiusChordSInv mobiusChordB mobiusChordDelta
  simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, sub_zero, mul_zero, one_pow, Real.sqrt_one]
  ring

lemma mobiusChordYInv_zero (r_mid : ℝ) : mobiusChordYInv r_mid 0 = 0 := by
  simp [mobiusChordYInv]

lemma mobiusChordSInv_contDiffOn {r_mid : ℝ} (hrm0 : 0 < r_mid) (hrm1 : r_mid < 1) :
    ContDiffOn ℝ ∞ (mobiusChordSInv r_mid) (Metric.ball (0 : Euc 2) 1) := by
  have hc0 : ContDiff ℝ ∞ (fun w : Euc 2 => w 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hc1 : ContDiff ℝ ∞ (fun w : Euc 2 => w 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hB_cd : ContDiff ℝ ∞ (mobiusChordB r_mid) :=
    (contDiff_const.add ((hc0.pow 2).add (hc1.pow 2))).sub (contDiff_const.mul hc0)
  have hΔ_cd : ContDiff ℝ ∞ (mobiusChordDelta r_mid) :=
    ((contDiff_const.sub ((hc0.pow 2).add (hc1.pow 2))).pow 2).add (contDiff_const.mul (hc1.pow 2))
  have hsq_cd : ContDiffOn ℝ ∞ (fun w => Real.sqrt (mobiusChordDelta r_mid w)) (Metric.ball 0 1) :=
    fun w hw => (hΔ_cd.contDiffAt.sqrt (mobiusChordDelta_pos hrm1 (mem_ball_zero_iff.mp hw)).ne').contDiffWithinAt
  refine (contDiff_const.mul (contDiff_const.sub hc0)).contDiffOn.div (hB_cd.contDiffOn.add hsq_cd) ?_
  intro w hw
  have h1 := mobiusChordB_pos hrm0 hrm1 (mem_ball_zero_iff.mp hw)
  have h2 := Real.sqrt_pos.mpr (mobiusChordDelta_pos hrm1 (mem_ball_zero_iff.mp hw))
  linarith

lemma mobiusChordYInv_contDiffOn {r_col r_star r_mid : ℝ}
    (hrc0 : 0 < r_col) (hrc_rs : r_col < r_star) (hrs_rm : r_star < r_mid) (hrm1 : r_mid < 1) :
    ContDiffOn ℝ ∞ (mobiusChordYInv r_mid) (Metric.closedBall (0 : Euc 2) r_col) := by
  have hrm0 : 0 < r_mid := hrc0.trans (hrc_rs.trans hrs_rm)
  have hsub : Metric.closedBall (0 : Euc 2) r_col ⊆ Metric.ball (0 : Euc 2) 1 :=
    Metric.closedBall_subset_ball (hrc_rs.trans (hrs_rm.trans hrm1))
  have hc0 : ContDiff ℝ ∞ (fun w : Euc 2 => w 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hc1 : ContDiff ℝ ∞ (fun w : Euc 2 => w 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hs_cd := (mobiusChordSInv_contDiffOn hrm0 hrm1).mono hsub
  refine (hc1.contDiffOn.mul (contDiffOn_const.sub (hs_cd.pow 2))).div
    (((contDiffOn_const.add (hs_cd.mul hc0.contDiffOn)).pow 2).add ((hs_cd.mul hc1.contDiffOn).pow 2)) ?_
  intro w hw
  obtain ⟨hs0, hsa, _⟩ := mobiusChordSInv_bounds hrc0 hrc_rs hrs_rm hrm1 (mem_closedBall_zero_iff.mp hw)
  have ha1 : (r_star + r_mid) / (1 + r_star * r_mid) < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith [hrc0.trans hrc_rs]
  have hs1 : mobiusChordSInv r_mid w < 1 := hsa.trans ha1
  have hw1 : ‖w‖ < 1 := (mem_closedBall_zero_iff.mp hw).trans_lt (hrc_rs.trans (hrs_rm.trans hrm1))
  have hpos := mobius2DDen_pos (s := -(mobiusChordSInv r_mid w)) (w := w) (by
    rw [abs_neg, abs_of_pos hs0]
    have : mobiusChordSInv r_mid w * ‖w‖ ≤ mobiusChordSInv r_mid w * 1 :=
      mul_le_mul_of_nonneg_left hw1.le hs0.le
    linarith)
  simpa [mobius2DDen] using hpos.ne'

end Mobius2D

/-! ## Section 3: Exact Compactly Supported 4D Double-Hit Finger-Push Diffeomorphism -/

section FingerMoveModel4D

/-- Radial cutoff in `Euc 2` equal to `1` on `‖w‖ ≤ r_cut` and `0` on `‖w‖ ≥ 1`. -/
private def mobiusRadCutoff (r_cut : ℝ) (w : Euc 2) : ℝ :=
  1 - Real.smoothTransition ((((w 0) ^ 2 + (w 1) ^ 2) - r_cut ^ 2) / (1 - r_cut ^ 2))

private lemma mobiusRadCutoff_contDiff (r_cut : ℝ) : ContDiff ℝ ∞ (mobiusRadCutoff r_cut) := by
  have hc0 : ContDiff ℝ ∞ (fun w : Euc 2 => w 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hc1 : ContDiff ℝ ∞ (fun w : Euc 2 => w 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((((hc0.pow 2).add (hc1.pow 2)).sub contDiff_const).div_const _))

private lemma mobiusRadCutoff_bounds (r_cut : ℝ) (w : Euc 2) :
    0 ≤ mobiusRadCutoff r_cut w ∧ mobiusRadCutoff r_cut w ≤ 1 := by
  unfold mobiusRadCutoff
  constructor <;> linarith [Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _]

private lemma mobiusRadCutoff_eq_one {r_cut : ℝ} {w : Euc 2} (hr0 : 0 < r_cut) (hr1 : r_cut < 1)
    (hw : ‖w‖ ≤ r_cut) : mobiusRadCutoff r_cut w = 1 := by
  unfold mobiusRadCutoff
  have hsq := euc2_norm_sq w
  have hden : 0 < 1 - r_cut ^ 2 := by nlinarith
  have hnum : ((w 0) ^ 2 + (w 1) ^ 2) - r_cut ^ 2 ≤ 0 := by nlinarith [norm_nonneg w]
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden.le), sub_zero]

private lemma mobiusRadCutoff_eq_zero {r_cut : ℝ} {w : Euc 2} (hr0 : 0 < r_cut) (hr1 : r_cut < 1)
    (hw : 1 ≤ ‖w‖) : mobiusRadCutoff r_cut w = 0 := by
  unfold mobiusRadCutoff
  have hsq := euc2_norm_sq w
  have hden : 0 < 1 - r_cut ^ 2 := by nlinarith
  have hge : 1 ≤ (((w 0) ^ 2 + (w 1) ^ 2) - r_cut ^ 2) / (1 - r_cut ^ 2) :=
    (one_le_div hden).mpr (by nlinarith [norm_nonneg w])
  rw [Real.smoothTransition.one_of_one_le hge, sub_self]

/-- Single compactly supported 2D Möbius displacement `G(s, w) = β(w) • (mobius2D s w - w)`
for `|s| < 1/2`, identically `0` on `‖w‖ ≥ 1` and equal to `mobius2D s w - w` on `‖w‖ ≤ r_cut`. -/
private def mobiusStepDisp (r_cut : ℝ) (s : ℝ) (w : Euc 2) : Euc 2 :=
  if ‖w‖ < 3 / 2 then mobiusRadCutoff r_cut w • (mobius2D s w - w) else 0

private lemma mobiusStepDisp_eq_zero_of_ge_one {r_cut : ℝ} (hr0 : 0 < r_cut) (hr1 : r_cut < 1)
    (s : ℝ) {w : Euc 2} (hw : 1 ≤ ‖w‖) : mobiusStepDisp r_cut s w = 0 := by
  unfold mobiusStepDisp
  split_ifs with h
  · rw [mobiusRadCutoff_eq_zero hr0 hr1 hw, zero_smul]
  · rfl

private lemma mobiusStepDisp_zero (r_cut : ℝ) (w : Euc 2) : mobiusStepDisp r_cut 0 w = 0 := by
  unfold mobiusStepDisp
  split_ifs <;> simp [mobius2D_zero]

private lemma mobiusStepDisp_contDiffOn {r_cut : ℝ} (hr0 : 0 < r_cut) (hr1 : r_cut < 1) :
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
    dsimp only [mobiusStepDisp]; rw [if_pos hp.2]
  · push Not at hw
    have hopen : IsOpen {p : ℝ × Euc 2 | 1 < ‖p.2‖} := isOpen_lt continuous_const continuous_snd.norm
    refine contDiffAt_const.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds (by linarith : (1 : ℝ) < ‖w‖)] with p hp
    exact mobiusStepDisp_eq_zero_of_ge_one hr0 hr1 p.1 hp.le

/-- Existence of a small step threshold `ε_step ∈ (0, 1/4]` such that for every `s ∈ [0, ε_step]`,
the partial derivative `D_w (mobiusStepDisp r_cut s) w` has operator norm `≤ 1/2` everywhere on `Euc 2`. -/
private lemma mobiusStepDisp_exists_half_lip {r_cut : ℝ} (hr0 : 0 < r_cut) (hr1 : r_cut < 1) :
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
    have h1 : ContinuousOn (fderiv ℝ G) U :=
      (hG_cd.fderiv_right (m := (1 : ℕ)) (by simp)).continuousOn.congr fun p hp =>
        fderivWithin_of_isOpen hU_open hp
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
  have hW_open : IsOpen W_small := by
    have hpre := hF_cont.isOpen_inter_preimage hU_open (isOpen_lt continuous_id continuous_const)
    exact hpre
  let K0 : Set (ℝ × Euc 2) := {0} ×ˢ Metric.closedBall (0 : Euc 2) 1
  have hK0_cpt : IsCompact K0 := isCompact_singleton.prod (isCompact_closedBall 0 1)
  have hK0_sub : K0 ⊆ W_small := by
    rintro ⟨s, w⟩ ⟨hs, _⟩
    rw [Set.mem_singleton_iff] at hs; subst hs
    exact ⟨by simp [U], by rw [hF_zero w]; norm_num⟩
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
private lemma childALead07_exists_stepDiffeo4D {r_x0 s_lo s_hi r_cut ε : ℝ}
    (hrx : 0 < r_x0) (hlo : 0 < s_lo) (hlh : s_lo < s_hi)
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
    exact ⟨mul_nonneg h1.1 h2.1, mul_le_one₀ h1.2 h2.1 h2.2⟩
  let f : Euc 4 → Euc 4 := fun z =>
    euc2ProdToEuc4 (euc4FstCLM z,
      euc4SndCLM z + mobiusStepDisp r_cut (χ (euc4FstCLM z) * ε) (euc4SndCLM z))
  have hf_cd : ContDiff ℝ ∞ f := by
    have hG_cd := mobiusStepDisp_contDiffOn hrc0 hrc1
    have harg_cd : ContDiff ℝ ∞ (fun z : Euc 4 => (χ (euc4FstCLM z) * ε, euc4SndCLM z)) :=
      ((hχ_cd.comp euc4FstCLM.contDiff).mul contDiff_const).prodMk euc4SndCLM.contDiff
    have hdisp_cd : ContDiff ℝ ∞ (fun z : Euc 4 => mobiusStepDisp r_cut (χ (euc4FstCLM z) * ε) (euc4SndCLM z)) :=
      hG_cd.comp_contDiff harg_cd fun z => by
        have hb := hχ_bounds (euc4FstCLM z)
        have hnn : 0 ≤ χ (euc4FstCLM z) * ε := mul_nonneg hb.1 hε0.le
        have hle : χ (euc4FstCLM z) * ε ≤ ε := mul_le_of_le_one_left hε0.le hb.2
        change |χ (euc4FstCLM z) * ε| < 1 / 2
        rw [abs_of_nonneg hnn]; linarith
    exact euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk (euc4SndCLM.contDiff.add hdisp_cd))
  -- Fiber-wise 1/2-Lipschitz bound for each fixed base point `q : Euc 2`:
  have hLip : ∀ q : Euc 2, LipschitzWith (1 / 2 : NNReal) (mobiusStepDisp r_cut (χ q * ε)) := fun q => by
    have hb := hχ_bounds q
    have hnn : 0 ≤ χ q * ε := mul_nonneg hb.1 hε0.le
    have hle : χ q * ε ≤ ε := mul_le_of_le_one_left hε0.le hb.2
    have hcd_q : ContDiff ℝ ∞ (mobiusStepDisp r_cut (χ q * ε)) :=
      (mobiusStepDisp_contDiffOn hrc0 hrc1).comp_contDiff (contDiff_const.prodMk contDiff_id) fun _ => by
        change |χ q * ε| < 1 / 2; rw [abs_of_nonneg hnn]; linarith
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
        have h1 : ‖euc4SndCLM z₁ - euc4SndCLM z₂‖ ≤ (1 / 2 : ℝ) * ‖euc4SndCLM z₁ - euc4SndCLM z₂‖ := by
          rw [hsub, norm_neg]; simpa using hdist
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
        calc v + mobiusStepDisp r_cut (χ q * ε) v = T v + mobiusStepDisp r_cut (χ q * ε) v := congrArg (· + _) hv.symm
          _ = w := sub_add_cancel w _
      rw [hvw]
      exact euc2ProdToEuc4_euc4ToEuc2Prod y
  -- Block-triangular derivative is injective (hence bijective) everywhere on `Euc 4`:
  have hf_df : ∀ z : Euc 4, Function.Bijective (fderiv ℝ f z) := fun z => by
    have hinj : Function.Injective (fderiv ℝ f z) := by
      rw [injective_iff_map_eq_zero]
      intro dz hdz
      have hfst_comp : euc4FstCLM ∘ f = euc4FstCLM := by
        funext x; change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
      have hfst_dz : euc4FstCLM dz = 0 := by
        have h1 : fderiv ℝ (euc4FstCLM ∘ f) z = euc4FstCLM.comp (fderiv ℝ f z) :=
          fderiv_comp z euc4FstCLM.differentiableAt (hf_cd.differentiable (by simp) z)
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
        have hfg := ((hf_cd.differentiable (by simp) z).hasFDerivAt.comp_of_eq hg_fderiv hgw)
        exact euc4SndCLM.hasFDerivAt.comp w hfg
      have hb := hχ_bounds q
      have hnn : 0 ≤ χ q * ε := mul_nonneg hb.1 hε0.le
      have hle : χ q * ε ≤ ε := mul_le_of_le_one_left hε0.le hb.2
      have hcd_q : ContDiff ℝ ∞ (mobiusStepDisp r_cut (χ q * ε)) :=
        (mobiusStepDisp_contDiffOn hrc0 hrc1).comp_contDiff (contDiff_const.prodMk contDiff_id) fun _ => by
          change |χ q * ε| < 1 / 2; rw [abs_of_nonneg hnn]; linarith
      have hcomp_fd2 : HasFDerivAt (fun v => v + mobiusStepDisp r_cut (χ q * ε) v)
          (ContinuousLinearMap.id ℝ (Euc 2) + fderiv ℝ (mobiusStepDisp r_cut (χ q * ε)) w) w :=
        (hasFDerivAt_id w).add (hcd_q.differentiable (by simp) w).hasFDerivAt
      rw [hcomp_eq] at hcomp_fd
      have hEq_fd := hcomp_fd.unique hcomp_fd2
      have hdv_zero : dv + fderiv ℝ (mobiusStepDisp r_cut (χ q * ε)) w dv = 0 := by
        have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L dv) hEq_fd.symm
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at h1
        rw [← hdz_eq, hdz, map_zero] at h1
        exact h1
      have hdv_norm : ‖dv‖ ≤ (1 / 2 : ℝ) * ‖dv‖ := by
        have heq : dv = -(fderiv ℝ (mobiusStepDisp r_cut (χ q * ε)) w dv) := eq_neg_of_add_eq_zero_left hdv_zero
        calc ‖dv‖ = ‖fderiv ℝ (mobiusStepDisp r_cut (χ q * ε)) w dv‖ := by rw [heq, norm_neg]
          _ ≤ ‖fderiv ℝ (mobiusStepDisp r_cut (χ q * ε)) w‖ * ‖dv‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (1 / 2 : ℝ) * ‖dv‖ := mul_le_mul_of_nonneg_right (hHalf (χ q * ε) hnn hle w) (norm_nonneg dv)
      have hdv0 : dv = 0 := norm_eq_zero.mp (by linarith [norm_nonneg dv])
      rw [hdz_eq, hdv0]; simp
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  exact childALead07_smoothEucDiffeo4_of_bijective hf_cd hf_bij hf_df

/-- Bundled exact 4D model double-hit finger-push data (BKKPR Fig. 15.6 / 16.12) for `isB = false`
(partner cap wall `Wall_y = {x₁ = 0 ∧ v₁ = 0 ∧ v₀ ≥ 1}`, Stage-1 body `{‖v‖ ≤ 1}`, exterior collar
`{1 < ‖v‖ < 1 + ε_ext}`, target outer-rim radius `1 + ε₁`, and safe torus rim band `|x₁| ∈ (s_lo, s_hi)`). -/
structure ChildALead07FingerMoveModelData (ε₁ ε_ext r_x0 s_lo s_hi : ℝ) where
  R_mid : ℝ
  R_col : ℝ
  R_supp : ℝ
  r_star : ℝ
  hR_bounds : 1 + ε₁ < R_col ∧ R_col < R_mid ∧ R_mid < R_supp ∧ R_supp < 1 + ε_ext
  hr_star : s_lo < r_star ∧ r_star < s_hi
  Φ : SmoothEucDiffeo 4
  /-- Exact compact support inside `(-r_x0, r_x0) × (-s_hi, s_hi) × B(0, R_supp) ⊂⊂ ... × B(0, 1 + ε_ext)`. -/
  supp_x0 : ∀ z : Euc 4, r_x0 ≤ |z 0| → Φ.toEquiv z = z
  supp_x1 : ∀ z : Euc 4, s_hi ≤ |z 1| → Φ.toEquiv z = z
  supp_v : ∀ z : Euc 4, R_supp ≤ ‖euc4SndCLM z‖ → Φ.toEquiv z = z
  /-- Preserves the two Stage-1 torus coordinates `(x₀, x₁)` identically. -/
  preserves_base : ∀ z : Euc 4, euc4FstCLM (Φ.toEquiv z) = euc4FstCLM z
  /-- Preserves the hyperplane `{v₁ = 0}` exactly. -/
  preserves_v1_zero : ∀ z : Euc 4, (Φ.toEquiv z) 3 = 0 ↔ z 3 = 0
  /-- Deletes ALL intersections of the pushed sheet `Sheet₁(u₁, u₂) = Φ(0, u₁, R_mid, u₂)` with
  `{x₁ = 0 ∧ v₁ = 0 ∧ -(1 + ε₁) ≤ v₀}` (hence completely disjoint from `Wall_y = {x₁ = 0, v₁ = 0, v₀ ≥ 1}`). -/
  sheet_disj_wall : ∀ u₁ u₂ : ℝ,
    let z := Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u₁], WithLp.toLp 2 ![R_mid, u₂]))
    ¬ (z 1 = 0 ∧ z 3 = 0 ∧ -(1 + ε₁) ≤ z 2)
  /-- Exact two core hits with `{v₀ = 0 ∧ v₁ = 0}` at `(±r_star, 0)`. -/
  sheet_core_hits_iff : ∀ u₁ u₂ : ℝ,
    euc4SndCLM (Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u₁], WithLp.toLp 2 ![R_mid, u₂]))) = 0 ↔
      (u₁ = r_star ∧ u₂ = 0) ∨ (u₁ = -r_star ∧ u₂ = 0)
  /-- Exact diagonal opposite-sign transverse derivatives at `(+r_star, 0)` and `(-r_star, 0)`. -/
  sheet_core_transv_pos : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    HasFDerivAt
      (fun u : Euc 2 => euc4SndCLM (Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u 0], WithLp.toLp 2 ![R_mid, u 1]))))
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ) |>.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![c₁ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2),
          c₂ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)]))
      (WithLp.toLp 2 ![r_star, 0])
  sheet_core_transv_neg : ∃ c₁ c₂ : ℝ, c₁ < 0 ∧ 0 < c₂ ∧
    HasFDerivAt
      (fun u : Euc 2 => euc4SndCLM (Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u 0], WithLp.toLp 2 ![R_mid, u 1]))))
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ) |>.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![c₁ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2),
          c₂ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)]))
      (WithLp.toLp 2 ![-r_star, 0])
  /-- Closed-form `C^∞` disc parametrizations `v ↦ (0, ±x1Plus v, v)` over `closedBall 0 R_col` (`1 + ε₁ < R_col`). -/
  x1Plus : Euc 2 → ℝ
  yPlus : Euc 2 → ℝ
  hx1Plus_cd : ContDiffOn ℝ ∞ x1Plus (Metric.closedBall (0 : Euc 2) R_col)
  hyPlus_cd : ContDiffOn ℝ ∞ yPlus (Metric.closedBall (0 : Euc 2) R_col)
  hx1Plus_band : ∀ v : Euc 2, ‖v‖ ≤ R_col → s_lo < x1Plus v ∧ x1Plus v < s_hi
  hSheet_paramPlus : ∀ v : Euc 2, ‖v‖ ≤ R_col →
    Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, x1Plus v], WithLp.toLp 2 ![R_mid, yPlus v])) =
      euc2ProdToEuc4 (WithLp.toLp 2 ![0, x1Plus v], v)
  hSheet_paramMinus : ∀ v : Euc 2, ‖v‖ ≤ R_col →
    Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, -x1Plus v], WithLp.toLp 2 ![R_mid, yPlus v])) =
      euc2ProdToEuc4 (WithLp.toLp 2 ![0, -x1Plus v], v)
  /-- Exact characterization of `{‖v(Sheet₁ u₁ u₂)‖ ≤ R}` for EVERY `0 < R ≤ R_col`
  (covering both `R = 1` = `S1.T y.1` and `R = 1 + ε₁` = exterior rim shell). -/
  sheet_preimage_le_iff : ∀ R : ℝ, 0 < R → R ≤ R_col → ∀ u₁ u₂ : ℝ,
    ‖euc4SndCLM (Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u₁], WithLp.toLp 2 ![R_mid, u₂])))‖ ≤ R ↔
      (∃ v : Euc 2, ‖v‖ ≤ R ∧ u₁ = x1Plus v ∧ u₂ = yPlus v) ∨
      (∃ v : Euc 2, ‖v‖ ≤ R ∧ u₁ = -x1Plus v ∧ u₂ = yPlus v)

/-- **ZERO-HYPOTHESIS 4D Model Double-Hit Finger-Push Construction (`childALead07_exists_fingerMoveModel4D`)**:
Constructs `ChildALead07FingerMoveModelData ε₁ ε_ext r_x0 s_lo s_hi` for ANY `0 < ε₁ < ε_ext`,
`0 < r_x0`, and `0 < s_lo < s_hi`. -/
theorem childALead07_exists_fingerMoveModel4D {ε₁ ε_ext r_x0 s_lo s_hi : ℝ}
    (hε₁ : 0 < ε₁) (hε : ε₁ < ε_ext) (hrx : 0 < r_x0) (hlo : 0 < s_lo) (hlh : s_lo < s_hi) :
    Nonempty (ChildALead07FingerMoveModelData ε₁ ε_ext r_x0 s_lo s_hi) := by
  -- Step 1: Choose exact nested radii in `(1 + ε₁, 1 + ε_ext)` and normalized unit-disc parameters!
  let R_supp : ℝ := 1 + (ε₁ + 3 * ε_ext) / 4
  have hRsupp_pos : 0 < R_supp := by dsimp only [R_supp]; linarith
  have hR1_lt_supp : 1 + ε₁ < R_supp := by dsimp only [R_supp]; linarith
  have hRsupp_lt_ext : R_supp < 1 + ε_ext := by dsimp only [R_supp]; linarith
  let r₁ : ℝ := (1 + ε₁) / R_supp
  have hr₁_pos : 0 < r₁ := div_pos (by linarith) hRsupp_pos
  have hr₁_lt1 : r₁ < 1 := (div_lt_one hRsupp_pos).mpr hR1_lt_supp
  let r_mid : ℝ := (r₁ + 1) / 2
  have hr₁_lt_mid : r₁ < r_mid := by dsimp only [r_mid]; linarith
  have hrmid_lt1 : r_mid < 1 := by dsimp only [r_mid]; linarith
  let r_star_m : ℝ := (r₁ + r_mid) / 2
  have hr₁_lt_rs : r₁ < r_star_m := by dsimp only [r_star_m]; linarith
  have hrs_lt_mid : r_star_m < r_mid := by dsimp only [r_star_m]; linarith
  let r_col : ℝ := (r₁ + r_star_m) / 2
  have hr₁_lt_col : r₁ < r_col := by dsimp only [r_col]; linarith
  have hcol_lt_rs : r_col < r_star_m := by dsimp only [r_col]; linarith
  have hcol_pos : 0 < r_col := hr₁_pos.trans hr₁_lt_col
  have hrs_pos : 0 < r_star_m := hcol_pos.trans hcol_lt_rs
  have hrmid_pos : 0 < r_mid := hrs_pos.trans hrs_lt_mid
  let a : ℝ := (r_star_m + r_mid) / (1 + r_star_m * r_mid)
  have ha_pos : 0 < a := div_pos (by linarith) (by positivity)
  have ha_lt1 : a < 1 := by
    dsimp only [a]; rw [div_lt_one (by positivity)]; nlinarith
  have hrmid_lt_a : r_mid < a := by
    dsimp only [a]; rw [lt_div_iff₀ (by positivity)]
    have : 0 < r_star_m * (1 - r_mid ^ 2) := by
      have : 0 < 1 - r_mid ^ 2 := by nlinarith
      positivity
    linarith
  let r_back : ℝ := (r_col + a) / (1 + a * r_col)
  have hrback_lt1 : r_back < 1 := by
    dsimp only [r_back]; rw [div_lt_one (by positivity)]
    have hcol1 : r_col < 1 := hcol_lt_rs.trans (hrs_lt_mid.trans hrmid_lt1)
    nlinarith
  let r_in : ℝ := (1 + max r_mid r_back) / 2
  have hrmid_lt_in : r_mid < r_in :=
    (le_max_left _ _).trans_lt (by dsimp only [r_in]; linarith [max_lt hrmid_lt1 hrback_lt1])
  have hrback_lt_in : r_back < r_in :=
    (le_max_right _ _).trans_lt (by dsimp only [r_in]; linarith [max_lt hrmid_lt1 hrback_lt1])
  have hrin_lt1 : r_in < 1 := by dsimp only [r_in]; linarith [max_lt hrmid_lt1 hrback_lt1]
  have hrin_pos : 0 < r_in := hrmid_pos.trans hrmid_lt_in
  let r_fwd : ℝ := (r_in + a) / (1 + a * r_in)
  have hrfwd_lt1 : r_fwd < 1 := by
    dsimp only [r_fwd]; rw [div_lt_one (by positivity)]; nlinarith
  let r_cut : ℝ := (1 + r_fwd) / 2
  have hrfwd_lt_cut : r_fwd < r_cut := by dsimp only [r_cut]; linarith
  have hrcut_lt1 : r_cut < 1 := by dsimp only [r_cut]; linarith
  have hrcut_pos : 0 < r_cut := (div_pos (by linarith) (by positivity)).trans hrfwd_lt_cut
  -- Step 2: Obtain step threshold `ε_step` and iteration count `N, ε_star` solving `mobiusASeq N ε_star = a`!
  obtain ⟨ε_step, hεs0, hεs1, hHalf⟩ := mobiusStepDisp_exists_half_lip hrcut_pos hrcut_lt1
  obtain ⟨N, ε_star, hN1, hεst0, hεst_le, hASeq_a⟩ :=
    mobiusASeq_reaches ha_pos ha_lt1 hεs0 (hεs1.trans_lt (by norm_num))
  have hHalf_st : ∀ s, 0 ≤ s → s ≤ ε_star → ∀ w : Euc 2, ‖fderiv ℝ (mobiusStepDisp r_cut s) w‖ ≤ 1 / 2 :=
    fun s hs0 hsl => hHalf s hs0 (hsl.trans hεst_le)
  -- Step 3: Build the 1-step 4D diffeo `Ψ1` (on unit fiber scale) and its `N`-fold iterate `ΨN`!
  let χ : Euc 2 → ℝ := fun q =>
    fingerFlatBump (r_x0 / 3) r_x0 (q 0) * fingerFlatBump s_lo s_hi (q 1)
  have hχ_bounds : ∀ q : Euc 2, 0 ≤ χ q ∧ χ q ≤ 1 := fun q => by
    have h1 := fingerFlatBump_bounds (r_x0 / 3) r_x0 (q 0)
    have h2 := fingerFlatBump_bounds s_lo s_hi (q 1)
    exact ⟨mul_nonneg h1.1 h2.1, mul_le_one₀ h1.2 h2.1 h2.2⟩
  obtain ⟨Ψ1, hΨ1_eq⟩ := childALead07_exists_stepDiffeo4D hrx hlo hlh hrcut_pos hrcut_lt1
    hεst0 (hεst_le.trans hεs1) hHalf_st
  let ΨN : SmoothEucDiffeo 4 := childALead07_diffeoIterate Ψ1 N
  -- Rescale the normal fiber `v` by `R_supp` (`Φ = Sc ∘ ΨN ∘ Sc⁻¹`):
  let Sc2 : SmoothEucDiffeo 2 :=
    { toEquiv :=
        { toFun := fun v => R_supp • v
          invFun := fun v => R_supp⁻¹ • v
          left_inv := fun v => by simp [smul_smul, inv_mul_cancel₀ hRsupp_pos.ne']
          right_inv := fun v => by simp [smul_smul, mul_inv_cancel₀ hRsupp_pos.ne'] }
      contDiff_toFun := contDiff_const.smul contDiff_id
      contDiff_invFun := contDiff_const.smul contDiff_id }
  let Sc : SmoothEucDiffeo 4 := Sc2.v3NormalLift
  let Φ : SmoothEucDiffeo 4 := (Sc.symm.trans ΨN).trans Sc
  -- Helper: track `Ψ1^[k]` on the fiber and base!
  let stepFib : ℝ → Euc 2 → Euc 2 := fun s w => w + mobiusStepDisp r_cut s w
  have hΨ1_iter : ∀ k : ℕ, ∀ z : Euc 4,
      Ψ1.toEquiv^[k] z = euc2ProdToEuc4 (euc4FstCLM z, (stepFib (χ (euc4FstCLM z) * ε_star))^[k] (euc4SndCLM z)) := by
    intro k
    induction k with
    | zero => intro z; exact (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
    | succ k ih =>
      intro z
      rw [Function.iterate_succ_apply', ih z, hΨ1_eq, Function.iterate_succ_apply']
      have h1 : euc4FstCLM (euc2ProdToEuc4 (euc4FstCLM z, (stepFib (χ (euc4FstCLM z) * ε_star))^[k] (euc4SndCLM z))) =
          euc4FstCLM z := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h2 : euc4SndCLM (euc2ProdToEuc4 (euc4FstCLM z, (stepFib (χ (euc4FstCLM z) * ε_star))^[k] (euc4SndCLM z))) =
          (stepFib (χ (euc4FstCLM z) * ε_star))^[k] (euc4SndCLM z) := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [h1, h2]
  have hΦ_apply : ∀ z : Euc 4,
      Φ.toEquiv z = euc2ProdToEuc4 (euc4FstCLM z,
        R_supp • ((stepFib (χ (euc4FstCLM z) * ε_star))^[N] (R_supp⁻¹ • euc4SndCLM z))) := fun z => by
    change Sc.toEquiv (ΨN.toEquiv (Sc.symm.toEquiv z)) = _
    dsimp only [ΨN]; rw [childALead07_diffeoIterate_apply, hΨ1_iter]
    have h1 : euc4FstCLM (Sc.symm.toEquiv z) = euc4FstCLM z := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h2 : euc4SndCLM (Sc.symm.toEquiv z) = R_supp⁻¹ • euc4SndCLM z := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
    rw [h1, h2]
    change euc2ProdToEuc4 (euc4FstCLM (euc2ProdToEuc4 _), R_supp • euc4SndCLM (euc2ProdToEuc4 _)) = _
    have h3 : euc4FstCLM (euc2ProdToEuc4 (euc4FstCLM z,
        (stepFib (χ (euc4FstCLM z) * ε_star))^[N] (R_supp⁻¹ • euc4SndCLM z))) = euc4FstCLM z := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h4 : euc4SndCLM (euc2ProdToEuc4 (euc4FstCLM z,
        (stepFib (χ (euc4FstCLM z) * ε_star))^[N] (R_supp⁻¹ • euc4SndCLM z))) =
        (stepFib (χ (euc4FstCLM z) * ε_star))^[N] (R_supp⁻¹ • euc4SndCLM z) := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [h3, h4]
  -- Exact zero-error Möbius iterate formula on `closedBall 0 r_in`!
  have hStep_exact : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ k ≤ N, ∀ w : Euc 2, ‖w‖ ≤ r_in →
      (stepFib (t * ε_star))^[k] w = mobius2D (mobiusASeq k (t * ε_star)) w := by
    intro t ht0 ht1 k
    induction k with
    | zero => intro _ w _; simp [mobiusASeq, mobius2D_zero]
    | succ k ih =>
      intro hk w hw
      have hkN : k ≤ N := Nat.le_of_succ_le hk
      rw [Function.iterate_succ_apply', ih hkN w hw]
      have hts0 : 0 ≤ t * ε_star := mul_nonneg ht0 hεst0.le
      have hts_le : t * ε_star ≤ ε_star := mul_le_of_le_one_left hεst0.le ht1
      have hts1 : t * ε_star < 1 := hts_le.trans_lt ((hεst_le.trans hεs1).trans_lt (by norm_num))
      -- Bound `mobiusASeq k (t * ε_star) ≤ a`!
      have hak_le_a : mobiusASeq k (t * ε_star) ≤ a := by
        have hmono_k : ∀ m : ℕ, mobiusASeq k (t * ε_star) ≤ mobiusASeq (k + m) (t * ε_star) := fun m => by
          induction m with
          | zero => exact le_rfl
          | succ m ihm => exact ihm.trans (mobiusASeq_mono_step (k + m) hts0 hts1)
        have h1 : mobiusASeq k (t * ε_star) ≤ mobiusASeq N (t * ε_star) := by
          have := hmono_k (N - k); rwa [Nat.add_sub_of_le hkN] at this
        have hmono_s : StrictMonoOn (mobiusASeq N) (Icc 0 ε_star) :=
          strictMonoOn_of_deriv_pos (convex_Icc 0 ε_star)
            ((mobiusASeq_contDiffOn N).continuousOn.mono fun x hx =>
              ⟨by linarith [hx.1], hx.2.trans_lt ((hεst_le.trans hεs1).trans_lt (by norm_num))⟩)
            (fun x hx => by
              rw [interior_Icc] at hx
              exact mobiusASeq_deriv_pos hN1 hx.1.le (hx.2.trans ((hεst_le.trans hεs1).trans_lt (by norm_num))))
        have h2 : mobiusASeq N (t * ε_star) ≤ mobiusASeq N ε_star :=
          hmono_s.monotoneOn ⟨hts0, hts_le⟩ ⟨hεst0.le, le_rfl⟩ hts_le
        linarith
      obtain ⟨hak0, hak1⟩ := mobiusASeq_bounds k hts0 hts1
      have hnorm_k : ‖mobius2D (mobiusASeq k (t * ε_star)) w‖ ≤ r_cut := by
        have h1 := mobius2D_norm_le (s := mobiusASeq k (t * ε_star)) (w := w)
          (by rw [abs_of_nonneg hak0]; exact hak1) (hw.trans hrin_lt1.le)
        rw [abs_of_nonneg hak0] at h1
        have h2 : (‖w‖ + mobiusASeq k (t * ε_star)) / (1 + mobiusASeq k (t * ε_star) * ‖w‖) ≤ r_fwd := by
          dsimp only [r_fwd]
          have hd1 : 0 < 1 + mobiusASeq k (t * ε_star) * ‖w‖ := by positivity
          have hd2 : 0 < 1 + a * r_in := by positivity
          rw [div_le_div_iff₀ hd1 hd2]
          have hdiff : (r_in + a) * (1 + mobiusASeq k (t * ε_star) * ‖w‖) -
              (‖w‖ + mobiusASeq k (t * ε_star)) * (1 + a * r_in) =
              (r_in - ‖w‖) * (1 - a * mobiusASeq k (t * ε_star)) +
              (a - mobiusASeq k (t * ε_star)) * (1 - r_in * ‖w‖) := by ring
          have hnn1 : 0 ≤ (r_in - ‖w‖) * (1 - a * mobiusASeq k (t * ε_star)) :=
            mul_nonneg (sub_nonneg.mpr hw) (by nlinarith)
          have hnn2 : 0 ≤ (a - mobiusASeq k (t * ε_star)) * (1 - r_in * ‖w‖) :=
            mul_nonneg (sub_nonneg.mpr hak_le_a) (by nlinarith [norm_nonneg w])
          linarith
        exact (h1.trans h2).trans hrfwd_lt_cut.le
      dsimp only [stepFib, mobiusStepDisp]
      rw [if_pos (hnorm_k.trans_lt (hrcut_lt1.trans (by norm_num))),
        mobiusRadCutoff_eq_one hrcut_pos hrcut_lt1 hnorm_k, one_smul, add_sub_cancel]
      rw [mobius2D_comp (by rw [abs_of_nonneg hts0]; exact hts1)
        (by rw [abs_of_nonneg hak0]; exact hak1) (hw.trans_lt hrin_lt1)]
      rfl
  -- Helper: `stepFib s` preserves `w 1 = 0` iff!
  have hStep_v1_zero : ∀ s, 0 ≤ s → s ≤ ε_star → ∀ w : Euc 2, (stepFib s w) 1 = 0 ↔ w 1 = 0 := by
    intro s hs0 hsl w
    have hs1 : s < 1 := hsl.trans_lt ((hεst_le.trans hεs1).trans_lt (by norm_num))
    dsimp only [stepFib, mobiusStepDisp]
    split_ifs with hlt
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, mobius2D,
        WithLp.ofLp_toLp, Matrix.cons_val_one]
      have hden : 0 < mobius2DDen s w := mobius2DDen_pos (by
        rw [abs_of_nonneg hs0]
        have : s ≤ 1 / 4 := hsl.trans (hεst_le.trans hεs1)
        nlinarith [norm_nonneg w])
      have hfac : w 1 + mobiusRadCutoff r_cut w * (w 1 * (1 - s ^ 2) / mobius2DDen s w - w 1) =
          w 1 * ((1 - mobiusRadCutoff r_cut w) + mobiusRadCutoff r_cut w * ((1 - s ^ 2) / mobius2DDen s w)) := by
        ring
      rw [hfac, mul_eq_zero]
      have hb := mobiusRadCutoff_bounds r_cut w
      have hpos_coeff : 0 < (1 - mobiusRadCutoff r_cut w) +
          mobiusRadCutoff r_cut w * ((1 - s ^ 2) / mobius2DDen s w) := by
        have hq : 0 < (1 - s ^ 2) / mobius2DDen s w := div_pos (by nlinarith) hden
        by_cases h0 : mobiusRadCutoff r_cut w = 0
        · rw [h0]; norm_num
        · have hbp : 0 < mobiusRadCutoff r_cut w := lt_of_le_of_ne hb.1 (Ne.symm h0)
          linarith [sub_nonneg.mpr hb.2, mul_pos hbp hq]
      exact ⟨fun h => h.resolve_right hpos_coeff.ne', fun h => Or.inl h⟩
    · simp
  have hStepN_v1_zero : ∀ s, 0 ≤ s → s ≤ ε_star → ∀ k : ℕ, ∀ w : Euc 2,
      ((stepFib s)^[k] w) 1 = 0 ↔ w 1 = 0 := fun s hs0 hsl k => by
    induction k with
    | zero => intro w; rfl
    | succ k ih =>
      intro w; rw [Function.iterate_succ_apply', hStep_v1_zero s hs0 hsl, ih]
  -- Helper: `stepFib s` is injective for `0 ≤ s ≤ ε_star` (from `Ψ1` bijective)!
  have hStepN_inj : ∀ q : Euc 2, Function.Injective ((stepFib (χ q * ε_star))^[N]) := by
    intro q w₁ w₂ hEq
    have hEq4 : ΨN.toEquiv (euc2ProdToEuc4 (q, w₁)) = ΨN.toEquiv (euc2ProdToEuc4 (q, w₂)) := by
      dsimp only [ΨN]; rw [childALead07_diffeoIterate_apply, childALead07_diffeoIterate_apply,
        hΨ1_iter, hΨ1_iter]
      have h1 : euc4FstCLM (euc2ProdToEuc4 (q, w₁)) = q := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h2 : euc4SndCLM (euc2ProdToEuc4 (q, w₁)) = w₁ := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h3 : euc4FstCLM (euc2ProdToEuc4 (q, w₂)) = q := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h4 : euc4SndCLM (euc2ProdToEuc4 (q, w₂)) = w₂ := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [h1, h2, h3, h4, hEq]
    have h4 := ΨN.toEquiv.injective hEq4
    have := congrArg euc4SndCLM h4
    simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
  -- Step 4: Smooth inverses `invB` (of `fingerFlatBump s_lo s_hi`) and `invA` (of `t ↦ mobiusASeq N (t * ε_star)`)!
  obtain ⟨invB, hinvB_cd, hinvB_prop, hinvB_left⟩ := fingerFlatBump_exists_smooth_inv hlo hlh
  let fA : ℝ → ℝ := fun t => mobiusASeq N (t * ε_star)
  have hfA_cd : ContDiffOn ℝ ∞ fA (Ioo (-1) 2) :=
    (mobiusASeq_contDiffOn N).comp (contDiff_id.mul contDiff_const).contDiffOn fun t ht => by
      have hεq : ε_star ≤ 1 / 4 := hεst_le.trans hεs1
      exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hfA_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < deriv fA t := fun t ht => by
    have hts0 : 0 ≤ t * ε_star := mul_nonneg ht.1.le hεst0.le
    have hts1 : t * ε_star < 1 := (mul_le_of_le_one_left hεst0.le ht.2.le).trans_lt
      ((hεst_le.trans hεs1).trans_lt (by norm_num))
    have hd_a : DifferentiableAt ℝ (mobiusASeq N) (t * ε_star) :=
      ((mobiusASeq_contDiffOn N).contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, hts1⟩)).differentiableAt (by simp)
    have hcomp : HasDerivAt fA (deriv (mobiusASeq N) (t * ε_star) * ε_star) t :=
      hd_a.hasDerivAt.comp t (by simpa using (hasDerivAt_id t).mul_const ε_star)
    rw [hcomp.deriv]
    exact mul_pos (mobiusASeq_deriv_pos hN1 hts0 hts1) hεst0
  obtain ⟨invA, hinvA_cd, hinvA_prop, hinvA_left⟩ :=
    childALead07_exists_smooth_inv_Ioo_inc zero_lt_one
      (hfA_cd.mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (hfA_cd.continuousOn.mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      hfA_deriv (by simp [fA, mobiusASeq_zero]) (by simp [fA, hASeq_a])
  -- Define `R_mid`, `R_col`, `r_star`, `x1Plus`, `yPlus`:
  let R_mid : ℝ := R_supp * r_mid
  let R_col : ℝ := R_supp * r_col
  let r_star : ℝ := invB (invA r_mid)
  have ht_star : invA r_mid ∈ Ioo (0 : ℝ) 1 := (hinvA_prop r_mid ⟨hrmid_pos, hrmid_lt_a⟩).1
  have hr_star_mem : r_star ∈ Ioo s_lo s_hi := (hinvB_prop _ ht_star).1
  let x1Plus : Euc 2 → ℝ := fun v => invB (invA (mobiusChordSInv r_mid (R_supp⁻¹ • v)))
  let yPlus : Euc 2 → ℝ := fun v => R_supp * mobiusChordYInv r_mid (R_supp⁻¹ • v)
  have hnorm_sc : ∀ v : Euc 2, ‖R_supp⁻¹ • v‖ = R_supp⁻¹ * ‖v‖ := fun v => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRsupp_pos.le)]
  have hv_to_rcol : ∀ v : Euc 2, ‖v‖ ≤ R_col → ‖R_supp⁻¹ • v‖ ≤ r_col := fun v hv => by
    rw [hnorm_sc]; dsimp only [R_col] at hv
    rw [inv_mul_le_iff₀ hRsupp_pos]; exact hv
  have hx1Plus_band : ∀ v : Euc 2, ‖v‖ ≤ R_col → s_lo < x1Plus v ∧ x1Plus v < s_hi := fun v hv => by
    obtain ⟨hs0, hsa, _⟩ := mobiusChordSInv_bounds hcol_pos hcol_lt_rs hrs_lt_mid hrmid_lt1 (hv_to_rcol v hv)
    exact (hinvB_prop _ (hinvA_prop _ ⟨hs0, hsa⟩).1).1
  have hx1Plus_cd : ContDiffOn ℝ ∞ x1Plus (Metric.closedBall (0 : Euc 2) R_col) := by
    have hsc_cd : ContDiff ℝ ∞ (fun v : Euc 2 => R_supp⁻¹ • v) := contDiff_const.smul contDiff_id
    have hs_cd : ContDiffOn ℝ ∞ (fun v : Euc 2 => mobiusChordSInv r_mid (R_supp⁻¹ • v))
        (Metric.closedBall (0 : Euc 2) R_col) :=
      (mobiusChordSInv_contDiffOn hrmid_pos hrmid_lt1).comp hsc_cd.contDiffOn fun v hv =>
        mem_ball_zero_iff.mpr ((hv_to_rcol v (mem_closedBall_zero_iff.mp hv)).trans_lt
          (hcol_lt_rs.trans (hrs_lt_mid.trans hrmid_lt1)))
    have hA_cd : ContDiffOn ℝ ∞ (fun v : Euc 2 => invA (mobiusChordSInv r_mid (R_supp⁻¹ • v)))
        (Metric.closedBall (0 : Euc 2) R_col) :=
      hinvA_cd.comp hs_cd fun v hv => by
        obtain ⟨hs0, hsa, _⟩ := mobiusChordSInv_bounds hcol_pos hcol_lt_rs hrs_lt_mid hrmid_lt1
          (hv_to_rcol v (mem_closedBall_zero_iff.mp hv))
        exact ⟨hs0, hsa⟩
    exact hinvB_cd.comp hA_cd fun v hv => by
      obtain ⟨hs0, hsa, _⟩ := mobiusChordSInv_bounds hcol_pos hcol_lt_rs hrs_lt_mid hrmid_lt1
        (hv_to_rcol v (mem_closedBall_zero_iff.mp hv))
      exact (hinvA_prop _ ⟨hs0, hsa⟩).1
  have hyPlus_cd : ContDiffOn ℝ ∞ yPlus (Metric.closedBall (0 : Euc 2) R_col) :=
    contDiffOn_const.mul ((mobiusChordYInv_contDiffOn hcol_pos hcol_lt_rs hrs_lt_mid hrmid_lt1).comp
      (contDiff_const.smul contDiff_id).contDiffOn fun v hv =>
        mem_closedBall_zero_iff.mpr (hv_to_rcol v (mem_closedBall_zero_iff.mp hv)))
  -- Helper: on `q = (0, u₁)`, `χ q = fingerFlatBump s_lo s_hi u₁`!
  have hχ_sheet : ∀ u₁ : ℝ, χ (WithLp.toLp 2 ![0, u₁]) = fingerFlatBump s_lo s_hi u₁ := fun u₁ => by
    dsimp only [χ]; simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [fingerFlatBump_eq_one (by linarith) (by linarith) (by simp; linarith), one_mul]
  -- Helper: `‖(r_mid, mobiusChordYInv r_mid w)‖ ≤ r_in` for `‖w‖ ≤ r_col`!
  have hChord_in_rin : ∀ w : Euc 2, ‖w‖ ≤ r_col →
      ‖(WithLp.toLp 2 ![r_mid, mobiusChordYInv r_mid w] : Euc 2)‖ ≤ r_in := fun w hw => by
    obtain ⟨hs0, hsa, hmob⟩ := mobiusChordSInv_bounds hcol_pos hcol_lt_rs hrs_lt_mid hrmid_lt1 hw
    have hs1 : mobiusChordSInv r_mid w < 1 := hsa.trans ha_lt1
    have hns_abs : |-(mobiusChordSInv r_mid w)| < 1 := by rw [abs_neg, abs_of_pos hs0]; exact hs1
    have hquad : (w 0 - r_mid * ((w 0) ^ 2 + (w 1) ^ 2)) * (mobiusChordSInv r_mid w) ^ 2 +
        mobiusChordB r_mid w * mobiusChordSInv r_mid w + (w 0 - r_mid) = 0 := by
      have hw1 : ‖w‖ < 1 := hw.trans_lt (hcol_lt_rs.trans (hrs_lt_mid.trans hrmid_lt1))
      have hB := mobiusChordB_pos hrmid_pos hrmid_lt1 hw1
      have hΔ := mobiusChordDelta_pos hrmid_lt1 hw1
      have hd_ne : (mobiusChordB r_mid w + Real.sqrt (mobiusChordDelta r_mid w)) ≠ 0 := by
        linarith only [hB, Real.sqrt_pos.mpr hΔ]
      dsimp only [mobiusChordSInv]
      field_simp [hd_ne]
      have hsq : Real.sqrt (mobiusChordDelta r_mid w) ^ 2 = mobiusChordDelta r_mid w := Real.sq_sqrt hΔ.le
      have hrel : (mobiusChordB r_mid w) ^ 2 - 4 * (w 0 - r_mid * ((w 0) ^ 2 + (w 1) ^ 2)) * (w 0 - r_mid) =
          mobiusChordDelta r_mid w := by unfold mobiusChordB mobiusChordDelta; ring
      nlinarith only [hsq, hrel]
    have hinv_eq : WithLp.toLp 2 ![r_mid, mobiusChordYInv r_mid w] = mobius2D (-(mobiusChordSInv r_mid w)) w := by
      have hw1 : ‖w‖ < 1 := hw.trans_lt (hcol_lt_rs.trans (hrs_lt_mid.trans hrmid_lt1))
      have hden_ns : 0 < mobius2DDen (-(mobiusChordSInv r_mid w)) w := mobius2DDen_pos (by
        have : |-(mobiusChordSInv r_mid w)| * ‖w‖ ≤ |-(mobiusChordSInv r_mid w)| * 1 :=
          mul_le_mul_of_nonneg_left hw1.le (abs_nonneg _); linarith only [this, hns_abs])
      ext i; fin_cases i
      · simp only [mobius2D, mobius2DDen, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hd : (1 - -(mobiusChordSInv r_mid w) * w 0) ^ 2 + (-(mobiusChordSInv r_mid w) * w 1) ^ 2 ≠ 0 := by
          simpa [mobius2DDen] using hden_ns.ne'
        symm; rw [div_eq_iff hd]; unfold mobiusChordB at hquad; nlinarith only [hquad]
      · simp only [mobius2D, mobius2DDen, mobiusChordYInv, WithLp.ofLp_toLp,
          Matrix.cons_val_zero, Matrix.cons_val_one]; ring_nf
    rw [hinv_eq]
    have hle := mobius2D_norm_le hns_abs (hw.trans (hcol_lt_rs.trans (hrs_lt_mid.trans hrmid_lt1)).le)
    rw [abs_neg, abs_of_pos hs0] at hle
    have hle2 : (‖w‖ + mobiusChordSInv r_mid w) / (1 + mobiusChordSInv r_mid w * ‖w‖) ≤ r_back := by
      dsimp only [r_back]
      have hd1 : 0 < 1 + mobiusChordSInv r_mid w * ‖w‖ := by positivity
      have hd2 : 0 < 1 + a * r_col := by positivity
      rw [div_le_div_iff₀ hd1 hd2]
      have hdiff : (r_col + a) * (1 + mobiusChordSInv r_mid w * ‖w‖) -
          (‖w‖ + mobiusChordSInv r_mid w) * (1 + a * r_col) =
          (r_col - ‖w‖) * (1 - a * mobiusChordSInv r_mid w) +
          (a - mobiusChordSInv r_mid w) * (1 - r_col * ‖w‖) := by ring
      have hcol1 : r_col < 1 := hcol_lt_rs.trans (hrs_lt_mid.trans hrmid_lt1)
      have hnn1 : 0 ≤ (r_col - ‖w‖) * (1 - a * mobiusChordSInv r_mid w) :=
        mul_nonneg (sub_nonneg.mpr hw) (by nlinarith)
      have hnn2 : 0 ≤ (a - mobiusChordSInv r_mid w) * (1 - r_col * ‖w‖) :=
        mul_nonneg (sub_nonneg.mpr hsa.le) (by nlinarith [norm_nonneg w])
      linarith
    exact (hle.trans hle2).trans hrback_lt_in.le
  -- Verify `hSheet_paramPlus` and `hSheet_paramMinus`!
  have hSheet_param_aux : ∀ (sgn : Bool) (v : Euc 2), ‖v‖ ≤ R_col →
      let x1 := if sgn then x1Plus v else -x1Plus v
      Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, x1], WithLp.toLp 2 ![R_mid, yPlus v])) =
        euc2ProdToEuc4 (WithLp.toLp 2 ![0, x1], v) := by
    intro sgn v hv x1
    have hsc : ‖R_supp⁻¹ • v‖ ≤ r_col := hv_to_rcol v hv
    obtain ⟨hs0, hsa, hmob⟩ := mobiusChordSInv_bounds hcol_pos hcol_lt_rs hrs_lt_mid hrmid_lt1 hsc
    rw [hΦ_apply]
    have h1 : euc4FstCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![0, x1], WithLp.toLp 2 ![R_mid, yPlus v])) =
        WithLp.toLp 2 ![0, x1] := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h2 : euc4SndCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![0, x1], WithLp.toLp 2 ![R_mid, yPlus v])) =
        WithLp.toLp 2 ![R_mid, yPlus v] := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [h1, h2, hχ_sheet]
    have hbump_eq : fingerFlatBump s_lo s_hi x1 = invA (mobiusChordSInv r_mid (R_supp⁻¹ • v)) := by
      cases sgn
      · dsimp only [x1]; rw [if_neg Bool.false_ne_true, fingerFlatBump_even]
        exact (hinvB_prop _ (hinvA_prop _ ⟨hs0, hsa⟩).1).2
      · dsimp only [x1]; rw [if_pos rfl]
        exact (hinvB_prop _ (hinvA_prop _ ⟨hs0, hsa⟩).1).2
    rw [hbump_eq]
    have ht_mem := (hinvA_prop _ ⟨hs0, hsa⟩).1
    have hvec : R_supp⁻¹ • (WithLp.toLp 2 ![R_mid, yPlus v] : Euc 2) =
        WithLp.toLp 2 ![r_mid, mobiusChordYInv r_mid (R_supp⁻¹ • v)] := by
      ext i; fin_cases i
      · simp [R_mid, inv_mul_cancel_left₀ hRsupp_pos.ne']
      · simp [yPlus, inv_mul_cancel_left₀ hRsupp_pos.ne']
    rw [hvec, hStep_exact _ ht_mem.1.le ht_mem.2.le N le_rfl _ (hChord_in_rin _ hsc)]
    have hA_eq : mobiusASeq N (invA (mobiusChordSInv r_mid (R_supp⁻¹ • v)) * ε_star) =
        mobiusChordSInv r_mid (R_supp⁻¹ • v) := (hinvA_prop _ ⟨hs0, hsa⟩).2
    rw [hA_eq, hmob, smul_smul, mul_inv_cancel₀ hRsupp_pos.ne', one_smul]
  -- Exact characterization `sheet_preimage_le_iff`!
  have hPre_iff : ∀ R : ℝ, 0 < R → R ≤ R_col → ∀ u₁ u₂ : ℝ,
      ‖euc4SndCLM (Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u₁], WithLp.toLp 2 ![R_mid, u₂])))‖ ≤ R ↔
        (∃ v : Euc 2, ‖v‖ ≤ R ∧ u₁ = x1Plus v ∧ u₂ = yPlus v) ∨
        (∃ v : Euc 2, ‖v‖ ≤ R ∧ u₁ = -x1Plus v ∧ u₂ = yPlus v) := by
    intro R hR0 hR_col u₁ u₂
    constructor
    · intro hle
      let q : Euc 2 := WithLp.toLp 2 ![0, u₁]
      let w₀ : Euc 2 := WithLp.toLp 2 ![r_mid, R_supp⁻¹ * u₂]
      let v : Euc 2 := euc4SndCLM (Φ.toEquiv (euc2ProdToEuc4 (q, WithLp.toLp 2 ![R_mid, u₂])))
      have hv_le : ‖v‖ ≤ R := hle
      have hv_col : ‖v‖ ≤ R_col := hle.trans hR_col
      have hw_v : R_supp⁻¹ • v = (stepFib (fingerFlatBump s_lo s_hi u₁ * ε_star))^[N] w₀ := by
        dsimp only [v]
        rw [hΦ_apply]
        have h1 : euc4FstCLM (euc2ProdToEuc4 (q, WithLp.toLp 2 ![R_mid, u₂])) = q := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have h2 : euc4SndCLM (euc2ProdToEuc4 (q, WithLp.toLp 2 ![R_mid, u₂])) = WithLp.toLp 2 ![R_mid, u₂] := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have h3 : euc4SndCLM (euc2ProdToEuc4 (q, R_supp • ((stepFib (χ q * ε_star))^[N] (R_supp⁻¹ • WithLp.toLp 2 ![R_mid, u₂])))) =
            R_supp • ((stepFib (χ q * ε_star))^[N] (R_supp⁻¹ • WithLp.toLp 2 ![R_mid, u₂])) := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [h1, h2, h3, hχ_sheet, smul_smul, inv_mul_cancel₀ hRsupp_pos.ne', one_smul]
        congr 2; ext i; fin_cases i
        · simp [w₀, R_mid, inv_mul_cancel_left₀ hRsupp_pos.ne']
        · simp [w₀]
      -- Since `‖R_supp⁻¹ • v‖ ≤ r_col`, `mobius2D (-s_b) (R_supp⁻¹ • v) ∈ closedBall 0 r_in`, so by injectivity
      -- of `(stepFib (t * ε_star))^[N]`, `w₀ = mobius2D (-s_b) (R_supp⁻¹ • v)`!
      let t := fingerFlatBump s_lo s_hi u₁
      have ht_b := fingerFlatBump_bounds s_lo s_hi u₁
      let s_b := mobiusASeq N (t * ε_star)
      have hts0 : 0 ≤ t * ε_star := mul_nonneg ht_b.1 hεst0.le
      have hts_le : t * ε_star ≤ ε_star := mul_le_of_le_one_left hεst0.le ht_b.2
      have hts1 : t * ε_star < 1 := hts_le.trans_lt ((hεst_le.trans hεs1).trans_lt (by norm_num))
      have hsb_b := mobiusASeq_bounds N hts0 hts1
      have hsb_le_a : s_b ≤ a := by
        have hmono_s : StrictMonoOn (mobiusASeq N) (Icc 0 ε_star) :=
          strictMonoOn_of_deriv_pos (convex_Icc 0 ε_star)
            ((mobiusASeq_contDiffOn N).continuousOn.mono fun x hx =>
              ⟨by linarith [hx.1], hx.2.trans_lt ((hεst_le.trans hεs1).trans_lt (by norm_num))⟩)
            (fun x hx => by
              rw [interior_Icc] at hx
              exact mobiusASeq_deriv_pos hN1 hx.1.le (hx.2.trans ((hεst_le.trans hεs1).trans_lt (by norm_num))))
        simpa [s_b, hASeq_a] using hmono_s.monotoneOn ⟨hts0, hts_le⟩ ⟨hεst0.le, le_rfl⟩ hts_le
      let w_pre : Euc 2 := mobius2D (-s_b) (R_supp⁻¹ • v)
      have hsc_v : ‖R_supp⁻¹ • v‖ ≤ r_col := hv_to_rcol v hv_col
      have hwpre_in : ‖w_pre‖ ≤ r_in := by
        have h1 := mobius2D_norm_le (s := -s_b) (w := R_supp⁻¹ • v)
          (by rw [abs_neg, abs_of_nonneg hsb_b.1]; exact hsb_b.2)
          (hsc_v.trans (hcol_lt_rs.trans (hrs_lt_mid.trans hrmid_lt1)).le)
        rw [abs_neg, abs_of_nonneg hsb_b.1] at h1
        have h2 : (‖R_supp⁻¹ • v‖ + s_b) / (1 + s_b * ‖R_supp⁻¹ • v‖) ≤ r_back := by
          dsimp only [r_back]
          have hd1 : 0 < 1 + s_b * ‖R_supp⁻¹ • v‖ := by positivity
          have hd2 : 0 < 1 + a * r_col := by positivity
          rw [div_le_div_iff₀ hd1 hd2]
          have hdiff : (r_col + a) * (1 + s_b * ‖R_supp⁻¹ • v‖) -
              (‖R_supp⁻¹ • v‖ + s_b) * (1 + a * r_col) =
              (r_col - ‖R_supp⁻¹ • v‖) * (1 - a * s_b) +
              (a - s_b) * (1 - r_col * ‖R_supp⁻¹ • v‖) := by ring
          have hcol1 : r_col < 1 := hcol_lt_rs.trans (hrs_lt_mid.trans hrmid_lt1)
          have hnn1 : 0 ≤ (r_col - ‖R_supp⁻¹ • v‖) * (1 - a * s_b) :=
            mul_nonneg (sub_nonneg.mpr hsc_v) (by nlinarith)
          have hnn2 : 0 ≤ (a - s_b) * (1 - r_col * ‖R_supp⁻¹ • v‖) :=
            mul_nonneg (sub_nonneg.mpr hsb_le_a) (by nlinarith [norm_nonneg (R_supp⁻¹ • v)])
          linarith
        exact (h1.trans h2).trans hrback_lt_in.le
      have hStep_wpre : (stepFib (t * ε_star))^[N] w_pre = R_supp⁻¹ • v := by
        rw [hStep_exact t ht_b.1 ht_b.2 N le_rfl w_pre hwpre_in]
        change mobius2D s_b (mobius2D (-s_b) (R_supp⁻¹ • v)) = _
        rw [mobius2D_comp (by rw [abs_of_nonneg hsb_b.1]; exact hsb_b.2)
          (by rw [abs_neg, abs_of_nonneg hsb_b.1]; exact hsb_b.2)
          (hsc_v.trans_lt (hcol_lt_rs.trans (hrs_lt_mid.trans hrmid_lt1)))]
        have h0 : (s_b + -s_b) / (1 + s_b * -s_b) = 0 := by ring
        rw [h0, mobius2D_zero]
      have hw0_eq : w₀ = w_pre := by
        apply hStepN_inj q
        rw [hχ_sheet]; exact hw_v.symm.trans hStep_wpre.symm
      -- Now `mobius2D (-s_b) (R_supp⁻¹ • v) = (r_mid, R_supp⁻¹ * u₂)` forces `s_b = mobiusChordSInv r_mid (R_supp⁻¹ • v)`!
      have hsb_eq : s_b = mobiusChordSInv r_mid (R_supp⁻¹ • v) := by
        obtain ⟨hs0, hsa, hmob_inv⟩ := mobiusChordSInv_bounds hcol_pos hcol_lt_rs hrs_lt_mid hrmid_lt1 hsc_v
        -- Both `s_b` and `s' := mobiusChordSInv ...` lie in `[0, a] ⊂ [0, 1)` and satisfy `(mobius2D (-s) w) 0 = r_mid`!
        -- Prove `s ↦ (mobius2D (-s) w) 0` is strictly increasing on `[0, 1)` (actually check `mobius2D (-s) w = (r_mid, y)` uniquely determines `s`!).
        let w := R_supp⁻¹ • v
        let s' := mobiusChordSInv r_mid w
        have hw1 : ‖w‖ < 1 := hsc_v.trans_lt (hcol_lt_rs.trans (hrs_lt_mid.trans hrmid_lt1))
        have hmob_sb : mobius2D s_b w₀ = w := by
          rw [← hStep_exact t ht_b.1 ht_b.2 N le_rfl w₀ (hw0_eq ▸ hwpre_in), ← hw_v]
        -- `mobius2D (-s') w = (r_mid, y')` and `mobius2D (-s_b) w = (r_mid, y₀)`:
        -- so `mobius2D (d) (r_mid, y') = (r_mid, y₀)` where `d = (s' - s_b) / (1 - s' * s_b)`!
        have hden_d : 0 < 1 - s' * s_b := by nlinarith [hsa.trans ha_lt1, hsb_b.2]
        let d := (s' - s_b) / (1 - s' * s_b)
        have hd_lt1 : |d| < 1 := by
          dsimp only [d]; rw [abs_div, abs_of_pos hden_d, div_lt_one hden_d]
          have ha1 : 0 < 1 - s' ^ 2 := by nlinarith [hsa.trans ha_lt1]
          have hb1 : 0 < 1 - s_b ^ 2 := by nlinarith [hsb_b.2]
          have hsq : (s' - s_b) ^ 2 < (1 - s' * s_b) ^ 2 := by nlinarith
          nlinarith [sq_abs (s' - s_b), abs_nonneg (s' - s_b)]
        have hcomp_d : mobius2D d (WithLp.toLp 2 ![r_mid, mobiusChordYInv r_mid w]) = w₀ := by
          have hz1 : ‖(WithLp.toLp 2 ![r_mid, mobiusChordYInv r_mid w] : Euc 2)‖ < 1 :=
            (hChord_in_rin w hsc_v).trans_lt hrin_lt1
          have h1 : mobius2D (-s_b) (mobius2D s' (WithLp.toLp 2 ![r_mid, mobiusChordYInv r_mid w])) = w₀ := by
            rw [hmob_inv]; exact hw0_eq.symm
          rw [mobius2D_comp (by rw [abs_neg, abs_of_nonneg hsb_b.1]; exact hsb_b.2)
            (by rw [abs_of_pos hs0]; exact hsa.trans ha_lt1) hz1] at h1
          have hdeq : (-s_b + s') / (1 + -s_b * s') = d := by dsimp only [d]; ring
          rwa [hdeq] at h1
        -- Take coordinate 0 of `mobius2D d (r_mid, y') = (r_mid, y₀)`!
        have hc0 := congrArg (fun z : Euc 2 => z 0) hcomp_d
        simp only [mobius2D, w₀, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] at hc0
        have hden_d0 : 0 < mobius2DDen d (WithLp.toLp 2 ![r_mid, mobiusChordYInv r_mid w]) :=
          mobius2DDen_pos (by
            have hz1 := (hChord_in_rin w hsc_v).trans_lt hrin_lt1
            have : |d| * ‖(WithLp.toLp 2 ![r_mid, mobiusChordYInv r_mid w] : Euc 2)‖ ≤ |d| * 1 :=
              mul_le_mul_of_nonneg_left hz1.le (abs_nonneg d); linarith)
        rw [div_eq_iff hden_d0.ne'] at hc0
        unfold mobius2DDen at hc0
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] at hc0
        have hfact : d * ((1 - r_mid ^ 2) + (mobiusChordYInv r_mid w) ^ 2 +
            r_mid * d * (r_mid ^ 2 + (mobiusChordYInv r_mid w) ^ 2 - 1)) = 0 := by nlinarith [hc0]
        -- Note `r_mid² + y'² < 1`, so `|r_mid * d * (1 - (r_mid² + y'²))| < 1 - (r_mid² + y'²) ≤ 1 - r_mid² + y'²`!
        have hz_sq : r_mid ^ 2 + (mobiusChordYInv r_mid w) ^ 2 < 1 := by
          have hz1 := (hChord_in_rin w hsc_v).trans_lt hrin_lt1
          have hsq := euc2_norm_sq (WithLp.toLp 2 ![r_mid, mobiusChordYInv r_mid w])
          simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
          nlinarith [norm_nonneg (WithLp.toLp 2 ![r_mid, mobiusChordYInv r_mid w] : Euc 2)]
        have hbr_pos : 0 < (1 - r_mid ^ 2) + (mobiusChordYInv r_mid w) ^ 2 +
            r_mid * d * (r_mid ^ 2 + (mobiusChordYInv r_mid w) ^ 2 - 1) := by
          have h1 : |r_mid * d| < 1 := by
            rw [abs_mul, abs_of_pos hrmid_pos]; nlinarith [abs_nonneg d]
          have h2 : 0 < 1 - (r_mid ^ 2 + (mobiusChordYInv r_mid w) ^ 2) := by linarith
          nlinarith [(abs_lt.mp h1).1, (abs_lt.mp h1).2, sq_nonneg (mobiusChordYInv r_mid w)]
        have hd0 : d = 0 := (mul_eq_zero.mp hfact).resolve_right hbr_pos.ne'
        have hsub0 : s' - s_b = 0 := by
          dsimp only [d] at hd0; exact (div_eq_zero_iff.mp hd0).resolve_right hden_d.ne'
        linarith
      -- From `s_b = mobiusChordSInv r_mid (R_supp⁻¹ • v) ∈ (0, a)`:
      obtain ⟨hs0, hsa, _⟩ := mobiusChordSInv_bounds hcol_pos hcol_lt_rs hrs_lt_mid hrmid_lt1 hsc_v
      have ht_ioo : t ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne ht_b.1 fun h => by
          have : s_b = 0 := by dsimp only [s_b]; rw [← h, zero_mul, mobiusASeq_zero]
          linarith,
          lt_of_le_of_ne ht_b.2 fun h => by
          have : s_b = a := by dsimp only [s_b]; rw [h, one_mul, hASeq_a]
          linarith⟩
      have ht_eq : t = invA (mobiusChordSInv r_mid (R_supp⁻¹ • v)) := by
        rw [← hsb_eq]; exact (hinvA_left t ht_ioo).symm
      have hu2_eq : u₂ = yPlus v := by
        have hc1 := congrArg (fun z : Euc 2 => z 1) hw0_eq
        simp only [w₀, w_pre, mobius2D, mobius2DDen, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] at hc1
        dsimp only [yPlus, mobiusChordYInv]
        rw [← hsb_eq]
        have h1 : R_supp⁻¹ * u₂ = ((R_supp⁻¹ • v) 1 * (1 - s_b ^ 2)) /
            ((1 + s_b * (R_supp⁻¹ • v) 0) ^ 2 + (s_b * (R_supp⁻¹ • v) 1) ^ 2) := by
          convert hc1 using 2 <;> ring
        calc u₂ = R_supp * (R_supp⁻¹ * u₂) := by rw [← mul_assoc, mul_inv_cancel₀ hRsupp_pos.ne', one_mul]
          _ = _ := by rw [h1]
      have hu1_abs : |u₁| ∈ Ioo s_lo s_hi := by
        refine ⟨lt_of_not_ge fun h => ?_, lt_of_not_ge fun h => ?_⟩
        · have : t = 1 := fingerFlatBump_eq_one hlo hlh h; linarith [ht_ioo.2]
        · have : t = 0 := fingerFlatBump_eq_zero hlo hlh h; linarith [ht_ioo.1]
      have habs_eq : |u₁| = x1Plus v := by
        dsimp only [x1Plus]; rw [← ht_eq]
        have hb_abs : fingerFlatBump s_lo s_hi |u₁| = t := by
          rcases le_or_gt 0 u₁ with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_neg h, fingerFlatBump_even]
        rw [← hb_abs]; exact (hinvB_left |u₁| hu1_abs).symm
      rcases le_or_gt 0 u₁ with h | h
      · left; exact ⟨v, hv_le, by rw [← abs_of_nonneg h, habs_eq], hu2_eq⟩
      · right; exact ⟨v, hv_le, by rw [← neg_neg u₁, ← abs_of_neg h, habs_eq], hu2_eq⟩
    · rintro (⟨v, hv, rfl, rfl⟩ | ⟨v, hv, rfl, rfl⟩)
      · rw [hSheet_param_aux true v (hv.trans hR_col)]
        simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hv
      · rw [hSheet_param_aux false v (hv.trans hR_col)]
        simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hv
  -- Verify `sheet_disj_wall` (`u₁ = 0` → `χ = 1`, `v₀ = -R_supp * r_star_m < -(1 + ε₁)` when `u₂ = 0`)!
  have hDisjWall : ∀ u₁ u₂ : ℝ,
      let z := Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u₁], WithLp.toLp 2 ![R_mid, u₂]))
      ¬ (z 1 = 0 ∧ z 3 = 0 ∧ -(1 + ε₁) ≤ z 2) := by
    intro u₁ u₂ z ⟨hz1, hz3, hz2⟩
    have hu1 : u₁ = 0 := by
      have hp := congrArg (fun q : Euc 2 => q 1) (by
        dsimp only [z]; rw [hΦ_apply]
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4] : euc4FstCLM z = WithLp.toLp 2 ![0, u₁])
      simpa [euc4FstCLM, euc4ToEuc2Prod] using hz1.symm.trans hp
    subst hu1
    have hu2 : u₂ = 0 := by
      have hz3' : (R_supp • (stepFib (1 * ε_star))^[N] (R_supp⁻¹ • WithLp.toLp 2 ![R_mid, u₂])) 1 = 0 := by
        dsimp only [z] at hz3; rw [hΦ_apply] at hz3
        have h1 : euc4FstCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![R_mid, u₂])) =
            WithLp.toLp 2 ![0, 0] := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have h2 : euc4SndCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![R_mid, u₂])) =
            WithLp.toLp 2 ![R_mid, u₂] := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [h1, h2, hχ_sheet, fingerFlatBump_eq_one hlo hlh (by simp; linarith)] at hz3
        simpa [euc2ProdToEuc4] using hz3
      have h0 : ((stepFib (1 * ε_star))^[N] (R_supp⁻¹ • WithLp.toLp 2 ![R_mid, u₂])) 1 = 0 := by
        simp only [PiLp.smul_apply, smul_eq_mul] at hz3'
        exact (mul_eq_zero.mp hz3').resolve_left hRsupp_pos.ne'
      rw [hStepN_v1_zero (1 * ε_star) (by linarith) (by linarith) N] at h0
      simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, Matrix.cons_val_one] at h0
      exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hRsupp_pos.ne')
    subst hu2
    -- Now compute `z 2 = -R_supp * r_star_m < -(1 + ε₁)`!
    have hz2_eq : z 2 = -(R_supp * r_star_m) := by
      dsimp only [z]; rw [hΦ_apply]
      have h1 : euc4FstCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![R_mid, 0])) =
          WithLp.toLp 2 ![0, 0] := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h2 : euc4SndCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![R_mid, 0])) =
          WithLp.toLp 2 ![R_mid, 0] := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [h1, h2, hχ_sheet, fingerFlatBump_eq_one hlo hlh (by simp; linarith)]
      have hvec : R_supp⁻¹ • (WithLp.toLp 2 ![R_mid, (0 : ℝ)] : Euc 2) = WithLp.toLp 2 ![r_mid, 0] := by
        ext i; fin_cases i
        · simp [R_mid, inv_mul_cancel_left₀ hRsupp_pos.ne']
        · simp
      have hnorm_m : ‖(WithLp.toLp 2 ![r_mid, (0 : ℝ)] : Euc 2)‖ ≤ r_in := by
        have hsq := euc2_norm_sq (WithLp.toLp 2 ![r_mid, (0 : ℝ)])
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsq
        nlinarith [norm_nonneg (WithLp.toLp 2 ![r_mid, (0 : ℝ)] : Euc 2)]
      rw [hvec, hStep_exact 1 zero_le_one le_rfl N le_rfl _ hnorm_m, one_mul, hASeq_a]
      simp only [euc2ProdToEuc4, WithLp.ofLp_toLp, Matrix.cons_val_two, PiLp.smul_apply,
        smul_eq_mul, mobius2D, mobius2DDen, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sub_zero]
      have h1ar : 1 - a * r_mid ≠ 0 := by nlinarith
      have h1_rm : 1 - r_mid ^ 2 ≠ 0 := by nlinarith
      have h1_sr : 1 + r_star_m * r_mid ≠ 0 := by positivity
      dsimp only [a] at h1ar ⊢
      field_simp [h1ar, h1_rm, h1_sr]; ring
    have hlt : R_supp * r₁ < R_supp * r_star_m := mul_lt_mul_of_pos_left hr₁_lt_rs hRsupp_pos
    have hr1_eq : R_supp * r₁ = 1 + ε₁ := mul_div_cancel₀ _ hRsupp_pos.ne'
    linarith
  -- Verify exact core hits `sheet_core_hits_iff`!
  have hCoreHits : ∀ u₁ u₂ : ℝ,
      euc4SndCLM (Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u₁], WithLp.toLp 2 ![R_mid, u₂]))) = 0 ↔
        (u₁ = r_star ∧ u₂ = 0) ∨ (u₁ = -r_star ∧ u₂ = 0) := by
    intro u₁ u₂
    constructor
    · intro h0
      have hle : ‖euc4SndCLM (Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u₁], WithLp.toLp 2 ![R_mid, u₂])))‖ ≤ R_col := by
        rw [h0, norm_zero]; positivity
      rcases (hPre_iff R_col (mul_pos hRsupp_pos hcol_pos) le_rfl u₁ u₂).mp hle with
        ⟨v, hv, rfl, rfl⟩ | ⟨v, hv, rfl, rfl⟩
      · rw [hSheet_param_aux true v hv] at h0
        have hv0 : v = 0 := by simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using h0
        subst hv0
        left; exact ⟨by simp [x1Plus, r_star, mobiusChordSInv_zero hrmid_pos hrmid_lt1],
          by simp [yPlus, mobiusChordYInv_zero]⟩
      · rw [hSheet_param_aux false v hv] at h0
        have hv0 : v = 0 := by simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using h0
        subst hv0
        right; exact ⟨by simp [x1Plus, r_star, mobiusChordSInv_zero hrmid_pos hrmid_lt1],
          by simp [yPlus, mobiusChordYInv_zero]⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · have h := hSheet_param_aux true 0 (by rw [norm_zero]; positivity)
        have h1 : x1Plus 0 = r_star := by simp [x1Plus, r_star, mobiusChordSInv_zero hrmid_pos hrmid_lt1]
        have h2 : yPlus 0 = 0 := by simp [yPlus, mobiusChordYInv_zero]
        rw [h1, h2] at h; rw [h]; simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      · have h := hSheet_param_aux false 0 (by rw [norm_zero]; positivity)
        have h1 : x1Plus 0 = r_star := by simp [x1Plus, r_star, mobiusChordSInv_zero hrmid_pos hrmid_lt1]
        have h2 : yPlus 0 = 0 := by simp [yPlus, mobiusChordYInv_zero]
        rw [h1, h2] at h; rw [h]; simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  -- Exact diagonal opposite-sign transverse derivatives at `(±r_star, 0)`!
  have hTransv : ∀ (sgn : Bool),
      let u0 : ℝ := if sgn then r_star else -r_star
      let c₁ : ℝ := R_supp * (-(1 - r_mid ^ 2)⁻¹) * deriv fA (invA r_mid) * deriv (fingerFlatBump s_lo s_hi) u0
      let c₂ : ℝ := (1 - r_mid ^ 2)⁻¹
      HasFDerivAt
        (fun u : Euc 2 => euc4SndCLM (Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u 0], WithLp.toLp 2 ![R_mid, u 1]))))
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ) |>.symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi ![c₁ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2),
            c₂ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)]))
        (WithLp.toLp 2 ![u0, 0]) := by
    intro sgn u0 c₁ c₂
    let G_sh : Euc 2 → Euc 2 := fun u =>
      R_supp • mobius2D (fA (fingerFlatBump s_lo s_hi (u 0))) (WithLp.toLp 2 ![r_mid, R_supp⁻¹ * u 1])
    have hev : (fun u : Euc 2 => euc4SndCLM (Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u 0], WithLp.toLp 2 ![R_mid, u 1])))) =ᶠ[𝓝 (WithLp.toLp 2 ![u0, 0])] G_sh := by
      let δ_n : ℝ := R_supp * (r_in - r_mid) / 2
      have hδn : 0 < δ_n := by dsimp only [δ_n]; exact div_pos (mul_pos hRsupp_pos (sub_pos.mpr hrmid_lt_in)) two_pos
      have hopen : IsOpen {u : Euc 2 | |u 1| < δ_n} :=
        isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const
      filter_upwards [hopen.mem_nhds (by simp [hδn] : |(WithLp.toLp 2 ![u0, (0 : ℝ)] : Euc 2) 1| < δ_n)] with u hu
      rw [hΦ_apply]
      have h1 : euc4FstCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![(0 : ℝ), u 0], WithLp.toLp 2 ![R_mid, u 1])) =
          WithLp.toLp 2 ![0, u 0] := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h2 : euc4SndCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![(0 : ℝ), u 0], WithLp.toLp 2 ![R_mid, u 1])) =
          WithLp.toLp 2 ![R_mid, u 1] := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h3 : euc4SndCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![(0 : ℝ), u 0],
          R_supp • ((stepFib (χ (WithLp.toLp 2 ![0, u 0]) * ε_star))^[N] (R_supp⁻¹ • WithLp.toLp 2 ![R_mid, u 1])))) =
          R_supp • ((stepFib (χ (WithLp.toLp 2 ![0, u 0]) * ε_star))^[N] (R_supp⁻¹ • WithLp.toLp 2 ![R_mid, u 1])) := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [h1, h2, h3, hχ_sheet]
      have hvec : R_supp⁻¹ • (WithLp.toLp 2 ![R_mid, u 1] : Euc 2) = WithLp.toLp 2 ![r_mid, R_supp⁻¹ * u 1] := by
        ext i; fin_cases i
        · simp [R_mid, inv_mul_cancel_left₀ hRsupp_pos.ne']
        · simp
      have hnorm_in : ‖(WithLp.toLp 2 ![r_mid, R_supp⁻¹ * u 1] : Euc 2)‖ ≤ r_in := by
        have hsq := euc2_norm_sq (WithLp.toLp 2 ![r_mid, R_supp⁻¹ * u 1])
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
        have hru : |R_supp⁻¹ * u 1| < (r_in - r_mid) / 2 := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hRsupp_pos)]
          have : |u 1| < R_supp * ((r_in - r_mid) / 2) := by dsimp only [δ_n] at hu; linarith
          rwa [inv_mul_lt_iff₀ hRsupp_pos]
        have hru_sq : (R_supp⁻¹ * u 1) ^ 2 < ((r_in - r_mid) / 2) ^ 2 := by
          nlinarith [sq_abs (R_supp⁻¹ * u 1), abs_nonneg (R_supp⁻¹ * u 1)]
        nlinarith [norm_nonneg (WithLp.toLp 2 ![r_mid, R_supp⁻¹ * u 1] : Euc 2)]
      have hb := fingerFlatBump_bounds s_lo s_hi (u 0)
      rw [hvec, hStep_exact _ hb.1 hb.2 N le_rfl _ hnorm_in]
    refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
    -- Compute `HasFDerivAt G_sh` coordinatewise at `p₀ := (u0, 0)`!
    let p₀ : Euc 2 := WithLp.toLp 2 ![u0, 0]
    let p0L : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let p1L : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    have hb_u0 : fingerFlatBump s_lo s_hi u0 = invA r_mid := by
      cases sgn
      · dsimp only [u0]; rw [if_neg Bool.false_ne_true, fingerFlatBump_even]
        exact (hinvB_prop _ ht_star).2
      · dsimp only [u0]; rw [if_pos rfl]; exact (hinvB_prop _ ht_star).2
    have hfa_u0 : fA (fingerFlatBump s_lo s_hi u0) = r_mid := by
      rw [hb_u0]; exact (hinvA_prop r_mid ⟨hrmid_pos, hrmid_lt_a⟩).2
    have hs_fderiv : HasFDerivAt (fun u : Euc 2 => fA (fingerFlatBump s_lo s_hi (u 0)))
        ((deriv fA (invA r_mid) * deriv (fingerFlatBump s_lo s_hi) u0) • p0L) p₀ := by
      have h1 : HasDerivAt (fingerFlatBump s_lo s_hi) (deriv (fingerFlatBump s_lo s_hi) u0) u0 :=
        ((fingerFlatBump_contDiff s_lo s_hi).differentiable (by simp) u0).hasDerivAt
      have h2 : HasDerivAt fA (deriv fA (invA r_mid)) (fingerFlatBump s_lo s_hi u0) := by
        rw [hb_u0]
        exact ((hfA_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [ht_star.1], by linarith [ht_star.2]⟩)).differentiableAt (by simp)).hasDerivAt
      have hp0 : p0L p₀ = u0 := by simp [p0L, p₀]
      have h3 := (h2.comp u0 h1).hasFDerivAt.comp_of_eq p0L.hasFDerivAt hp0
      convert h3 using 1; ext v; simp [p0L]; ring
    have hy_fderiv : HasFDerivAt (fun u : Euc 2 => R_supp⁻¹ * u 1) (R_supp⁻¹ • p1L) p₀ := by
      simpa [p1L] using (p1L.hasFDerivAt (x := p₀)).const_mul R_supp⁻¹
    have h1rm_ne : (1 - r_mid ^ 2) ≠ 0 := by nlinarith
    have hden_val : (1 - r_mid * r_mid) ^ 2 + (r_mid * 0) ^ 2 = (1 - r_mid ^ 2) ^ 2 := by ring
    have hden_ne : (1 - r_mid ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 h1rm_ne
    -- Coordinate 0 of `G_sh`:
    have hc0_fd : HasFDerivAt (fun u : Euc 2 => (G_sh u) 0) (c₁ • p0L) p₀ := by
      let S : Euc 2 → ℝ := fun u => fA (fingerFlatBump s_lo s_hi (u 0))
      let Y : Euc 2 → ℝ := fun u => R_supp⁻¹ * u 1
      have hS0 : S p₀ = r_mid := hfa_u0
      have hY0 : Y p₀ = 0 := by simp [Y, p₀]
      have hnum_fd : HasFDerivAt (fun u => (r_mid - S u) * (1 - S u * r_mid) - S u * (Y u) ^ 2)
          ((-(1 - r_mid ^ 2) * (deriv fA (invA r_mid) * deriv (fingerFlatBump s_lo s_hi) u0)) • p0L) p₀ := by
        have hA := (hasFDerivAt_const r_mid p₀).sub hs_fderiv
        have hB := (hasFDerivAt_const (1 : ℝ) p₀).sub (hs_fderiv.mul_const r_mid)
        have hY2 := hy_fderiv.pow 2
        have hC := hs_fderiv.mul hY2
        have htot := (hA.mul hB).sub hC
        convert htot using 1; ext v
        simp [hS0, hY0, p0L, p1L]
        ring
      have hden_fd : HasFDerivAt (fun u => (1 - S u * r_mid) ^ 2 + (S u * Y u) ^ 2)
          ((-2 * r_mid * (1 - r_mid ^ 2) * (deriv fA (invA r_mid) * deriv (fingerFlatBump s_lo s_hi) u0)) • p0L) p₀ := by
        have h1 := ((hasFDerivAt_const (1 : ℝ) p₀).sub (hs_fderiv.mul_const r_mid)).pow 2
        have h2 := (hs_fderiv.mul hy_fderiv).pow 2
        have htot := h1.add h2
        convert htot using 1; ext v
        simp [hS0, hY0, p0L, p1L]
        ring
      have hdiv_fd := (hnum_fd.div hden_fd (by simp [hS0, hY0, hden_val, hden_ne])).const_mul R_supp
      convert hdiv_fd using 1
      · funext u; simp [G_sh, mobius2D, mobius2DDen, S, Y]
      · ext v; simp [hS0, hY0, p0L, c₁]
        field_simp [h1rm_ne]; ring
    -- Coordinate 1 of `G_sh`:
    have hc1_fd : HasFDerivAt (fun u : Euc 2 => (G_sh u) 1) (c₂ • p1L) p₀ := by
      let S : Euc 2 → ℝ := fun u => fA (fingerFlatBump s_lo s_hi (u 0))
      let Y : Euc 2 → ℝ := fun u => R_supp⁻¹ * u 1
      have hS0 : S p₀ = r_mid := hfa_u0
      have hY0 : Y p₀ = 0 := by simp [Y, p₀]
      have hnum_fd : HasFDerivAt (fun u => Y u * (1 - (S u) ^ 2))
          (((1 - r_mid ^ 2) * R_supp⁻¹) • p1L) p₀ := by
        have htot := hy_fderiv.mul ((hasFDerivAt_const (1 : ℝ) p₀).sub (hs_fderiv.pow 2))
        convert htot using 1; ext v
        simp [hS0, hY0, p0L, p1L]
        ring
      have hden_fd : HasFDerivAt (fun u => (1 - S u * r_mid) ^ 2 + (S u * Y u) ^ 2)
          ((-2 * r_mid * (1 - r_mid ^ 2) * (deriv fA (invA r_mid) * deriv (fingerFlatBump s_lo s_hi) u0)) • p0L) p₀ := by
        have h1 := ((hasFDerivAt_const (1 : ℝ) p₀).sub (hs_fderiv.mul_const r_mid)).pow 2
        have h2 := (hs_fderiv.mul hy_fderiv).pow 2
        have htot := h1.add h2
        convert htot using 1; ext v
        simp [hS0, hY0, p0L, p1L]
        ring
      have hdiv_fd := (hnum_fd.div hden_fd (by simp [hS0, hY0, hden_val, hden_ne])).const_mul R_supp
      convert hdiv_fd using 1
      · funext u; simp [G_sh, mobius2D, mobius2DDen, S, Y]
      · ext v; simp [hS0, hY0, p1L, c₂]
        field_simp [h1rm_ne, hRsupp_pos.ne']; ring
    have hpi_fd : HasFDerivAt (fun u : Euc 2 => fun i : Fin 2 => (G_sh u) i)
        (ContinuousLinearMap.pi ![c₁ • p0L, c₂ • p1L]) p₀ :=
      hasFDerivAt_pi.mpr fun i => by fin_cases i; exacts [by simpa using hc0_fd, by simpa using hc1_fd]
    exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp p₀ hpi_fd
  -- Sign of `deriv (fingerFlatBump s_lo s_hi) (±r_star)`:
  have hderiv_pos_sign : deriv (fingerFlatBump s_lo s_hi) r_star < 0 :=
    fingerFlatBump_deriv_neg hlo hlh hr_star_mem
  have hderiv_neg_sign : 0 < deriv (fingerFlatBump s_lo s_hi) (-r_star) := by
    have hev : (fun s => fingerFlatBump s_lo s_hi (-s)) = fingerFlatBump s_lo s_hi :=
      funext (fingerFlatBump_even s_lo s_hi)
    have h1 := ((fingerFlatBump_contDiff s_lo s_hi).differentiable (by simp) (-r_star)).hasDerivAt.comp
      r_star (hasDerivAt_neg r_star)
    rw [show (fun x => fingerFlatBump s_lo s_hi (-x)) = fingerFlatBump s_lo s_hi from hev] at h1
    have h2 : deriv (fingerFlatBump s_lo s_hi) r_star = -(deriv (fingerFlatBump s_lo s_hi) (-r_star)) := by
      simpa using h1.deriv.symm
    linarith
  have hfa_dpos : 0 < deriv fA (invA r_mid) := hfA_deriv _ ht_star
  -- Assemble the complete structure!
  refine ⟨{
    R_mid := R_mid
    R_col := R_col
    R_supp := R_supp
    r_star := r_star
    hR_bounds := ⟨by
      have : R_supp * r₁ < R_supp * r_col := mul_lt_mul_of_pos_left hr₁_lt_col hRsupp_pos
      rwa [mul_div_cancel₀ _ hRsupp_pos.ne'] at this,
      mul_lt_mul_of_pos_left (hcol_lt_rs.trans hrs_lt_mid) hRsupp_pos,
      by dsimp only [R_mid]; nlinarith, hRsupp_lt_ext⟩
    hr_star := hr_star_mem
    Φ := Φ
    supp_x0 := fun z hz => by
      rw [hΦ_apply]
      have hχ0 : χ (euc4FstCLM z) = 0 := by
        dsimp only [χ]
        rw [fingerFlatBump_eq_zero (by linarith) (by linarith) (by simpa [euc4FstCLM, euc4ToEuc2Prod] using hz), zero_mul]
      rw [hχ0, zero_mul]
      have hid : ∀ k : ℕ, (stepFib 0)^[k] (R_supp⁻¹ • euc4SndCLM z) = R_supp⁻¹ • euc4SndCLM z := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih]; simp [stepFib, mobiusStepDisp_zero]
      rw [hid N, smul_smul, mul_inv_cancel₀ hRsupp_pos.ne', one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod z
    supp_x1 := fun z hz => by
      rw [hΦ_apply]
      have hχ0 : χ (euc4FstCLM z) = 0 := by
        dsimp only [χ]
        rw [fingerFlatBump_eq_zero hlo hlh (by simpa [euc4FstCLM, euc4ToEuc2Prod] using hz), mul_zero]
      rw [hχ0, zero_mul]
      have hid : ∀ k : ℕ, (stepFib 0)^[k] (R_supp⁻¹ • euc4SndCLM z) = R_supp⁻¹ • euc4SndCLM z := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih]; simp [stepFib, mobiusStepDisp_zero]
      rw [hid N, smul_smul, mul_inv_cancel₀ hRsupp_pos.ne', one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod z
    supp_v := fun z hz => by
      rw [hΦ_apply]
      have hw1 : 1 ≤ ‖R_supp⁻¹ • euc4SndCLM z‖ := by
        rw [hnorm_sc]; exact (le_inv_mul_iff₀ hRsupp_pos).mpr (by linarith)
      have hid : ∀ k : ℕ, (stepFib (χ (euc4FstCLM z) * ε_star))^[k] (R_supp⁻¹ • euc4SndCLM z) =
          R_supp⁻¹ • euc4SndCLM z := fun k => by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', ih]
          simp [stepFib, mobiusStepDisp_eq_zero_of_ge_one hrcut_pos hrcut_lt1 _ hw1]
      rw [hid N, smul_smul, mul_inv_cancel₀ hRsupp_pos.ne', one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod z
    preserves_base := fun z => by
      rw [hΦ_apply]
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    preserves_v1_zero := fun z => by
      rw [hΦ_apply]
      have hb := hχ_bounds (euc4FstCLM z)
      have h0 : 0 ≤ χ (euc4FstCLM z) * ε_star := mul_nonneg hb.1 hεst0.le
      have hl : χ (euc4FstCLM z) * ε_star ≤ ε_star := mul_le_of_le_one_left hεst0.le hb.2
      simp only [euc2ProdToEuc4, WithLp.ofLp_toLp, Matrix.cons_val_three, PiLp.smul_apply, smul_eq_mul]
      rw [mul_eq_zero, or_iff_right hRsupp_pos.ne', hStepN_v1_zero _ h0 hl N]
      simp only [PiLp.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right (inv_ne_zero hRsupp_pos.ne')]
      rfl
    sheet_disj_wall := hDisjWall
    sheet_core_hits_iff := hCoreHits
    sheet_core_transv_pos := ⟨_, _, by
      have h1 : 0 < (1 - r_mid ^ 2)⁻¹ := inv_pos.mpr (by nlinarith)
      have h2 : 0 < -(deriv (fingerFlatBump s_lo s_hi) r_star) := by linarith
      have : R_supp * -(1 - r_mid ^ 2)⁻¹ * deriv fA (invA r_mid) * deriv (fingerFlatBump s_lo s_hi) r_star =
          R_supp * (1 - r_mid ^ 2)⁻¹ * deriv fA (invA r_mid) * (-(deriv (fingerFlatBump s_lo s_hi) r_star)) := by ring
      rw [this]; positivity, inv_pos.mpr (by nlinarith), hTransv true⟩
    sheet_core_transv_neg := ⟨_, _, by
      have h1 : 0 < (1 - r_mid ^ 2)⁻¹ := inv_pos.mpr (by nlinarith)
      have : R_supp * -(1 - r_mid ^ 2)⁻¹ * deriv fA (invA r_mid) * deriv (fingerFlatBump s_lo s_hi) (-r_star) =
          -(R_supp * (1 - r_mid ^ 2)⁻¹ * deriv fA (invA r_mid) * deriv (fingerFlatBump s_lo s_hi) (-r_star)) := by ring
      rw [this]; linarith [show 0 < R_supp * (1 - r_mid ^ 2)⁻¹ * deriv fA (invA r_mid) *
        deriv (fingerFlatBump s_lo s_hi) (-r_star) by positivity],
      inv_pos.mpr (by nlinarith), hTransv false⟩
    x1Plus := x1Plus
    yPlus := yPlus
    hx1Plus_cd := hx1Plus_cd
    hyPlus_cd := hyPlus_cd
    hx1Plus_band := hx1Plus_band
    hSheet_paramPlus := fun v hv => hSheet_param_aux true v hv
    hSheet_paramMinus := fun v hv => hSheet_param_aux false v hv
    sheet_preimage_le_iff := hPre_iff
  }⟩

/-- Linear reflection `(x₀, x₁, v₀, v₁) ↦ (x₀, x₁, -v₀, v₁)` conjugating `isB = false` (`v₀ ≥ 1`)
to `isB = true` (`v₀ ≤ -1`)! -/
def childALead07_reflectV0 : SmoothEucDiffeo 4 where
  toEquiv :=
    { toFun := fun z => WithLp.toLp 2 ![z 0, z 1, -(z 2), z 3]
      invFun := fun z => WithLp.toLp 2 ![z 0, z 1, -(z 2), z 3]
      left_inv := fun z => by ext i; fin_cases i <;> simp
      right_inv := fun z => by ext i; fin_cases i <;> simp }
  contDiff_toFun := by
    have hc : ∀ i : Fin 4, ContDiff ℝ ∞ (fun z : Euc 4 => z i) := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_pi.mpr fun i => by fin_cases i; exacts [hc 0, hc 1, (hc 2).neg, hc 3])
  contDiff_invFun := by
    have hc : ∀ i : Fin 4, ContDiff ℝ ∞ (fun z : Euc 4 => z i) := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_pi.mpr fun i => by fin_cases i; exacts [hc 0, hc 1, (hc 2).neg, hc 3])

/-- **`isB = true` Twin**: Conjugates `ChildALead07FingerMoveModelData` by `v₀ ↦ -v₀` so that the
initial sheet sits at `v₀ = -R_mid`, avoids the B-wall `{x₁ = 0 ∧ v₁ = 0 ∧ v₀ ≤ 1 + ε₁}` (hence
`Wall_y = {x₁ = 0, v₁ = 0, v₀ ≤ -1}`), and produces the exact two disjoint smooth graph discs over
`closedBall 0 R_col` in `s_lo < |x₁| < s_hi`! -/
theorem childALead07_exists_fingerMoveModel4D_isB {ε₁ ε_ext r_x0 s_lo s_hi : ℝ}
    (hε₁ : 0 < ε₁) (hε : ε₁ < ε_ext) (hrx : 0 < r_x0) (hlo : 0 < s_lo) (hlh : s_lo < s_hi) :
    ∃ (D : ChildALead07FingerMoveModelData ε₁ ε_ext r_x0 s_lo s_hi) (Φ_B : SmoothEucDiffeo 4),
      Φ_B = (childALead07_reflectV0.trans D.Φ).trans childALead07_reflectV0 ∧
      (∀ z : Euc 4, r_x0 ≤ |z 0| → Φ_B.toEquiv z = z) ∧
      (∀ z : Euc 4, s_hi ≤ |z 1| → Φ_B.toEquiv z = z) ∧
      (∀ z : Euc 4, D.R_supp ≤ ‖euc4SndCLM z‖ → Φ_B.toEquiv z = z) ∧
      (∀ z : Euc 4, euc4FstCLM (Φ_B.toEquiv z) = euc4FstCLM z) ∧
      (∀ u₁ u₂ : ℝ,
        let z := Φ_B.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u₁], WithLp.toLp 2 ![-D.R_mid, u₂]))
        ¬ (z 1 = 0 ∧ z 3 = 0 ∧ z 2 ≤ 1 + ε₁)) ∧
      (∀ u₁ u₂ : ℝ,
        euc4SndCLM (Φ_B.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u₁], WithLp.toLp 2 ![-D.R_mid, u₂]))) = 0 ↔
          (u₁ = D.r_star ∧ u₂ = 0) ∨ (u₁ = -D.r_star ∧ u₂ = 0)) ∧
      (∀ v : Euc 2, ‖v‖ ≤ D.R_col →
        let v_ref : Euc 2 := WithLp.toLp 2 ![-(v 0), v 1]
        Φ_B.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, D.x1Plus v_ref], WithLp.toLp 2 ![-D.R_mid, D.yPlus v_ref])) =
          euc2ProdToEuc4 (WithLp.toLp 2 ![0, D.x1Plus v_ref], v) ∧
        Φ_B.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, -D.x1Plus v_ref], WithLp.toLp 2 ![-D.R_mid, D.yPlus v_ref])) =
          euc2ProdToEuc4 (WithLp.toLp 2 ![0, -D.x1Plus v_ref], v)) := by
  obtain ⟨D⟩ := childALead07_exists_fingerMoveModel4D hε₁ hε hrx hlo hlh
  let R := childALead07_reflectV0
  let Φ_B : SmoothEucDiffeo 4 := (R.trans D.Φ).trans R
  have hR_norm : ∀ z : Euc 4, ‖euc4SndCLM (R.toEquiv z)‖ = ‖euc4SndCLM z‖ := fun z => by
    have h1 := euc2_norm_sq (euc4SndCLM (R.toEquiv z))
    have h2 := euc2_norm_sq (euc4SndCLM z)
    simp only [R, childALead07_reflectV0, euc4SndCLM, euc4ToEuc2Prod, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, neg_sq] at h1 h2
    nlinarith [norm_nonneg (euc4SndCLM (R.toEquiv z)), norm_nonneg (euc4SndCLM z)]
  have hR_sheet : ∀ u₁ u₂ : ℝ,
      R.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u₁], WithLp.toLp 2 ![-D.R_mid, u₂])) =
        euc2ProdToEuc4 (WithLp.toLp 2 ![0, u₁], WithLp.toLp 2 ![D.R_mid, u₂]) := fun u₁ u₂ => by
    ext i; fin_cases i <;> simp [R, childALead07_reflectV0, euc2ProdToEuc4]
  have hR_inv : ∀ z : Euc 4, R.toEquiv (R.toEquiv z) = z := fun z => by
    ext i; fin_cases i <;> simp [R, childALead07_reflectV0]
  refine ⟨D, Φ_B, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    change R.toEquiv (D.Φ.toEquiv (R.toEquiv z)) = z
    rw [D.supp_x0 (R.toEquiv z) (by simpa [R, childALead07_reflectV0] using hz), hR_inv]
  · intro z hz
    change R.toEquiv (D.Φ.toEquiv (R.toEquiv z)) = z
    rw [D.supp_x1 (R.toEquiv z) (by simpa [R, childALead07_reflectV0] using hz), hR_inv]
  · intro z hz
    change R.toEquiv (D.Φ.toEquiv (R.toEquiv z)) = z
    rw [D.supp_v (R.toEquiv z) (by rw [hR_norm]; exact hz), hR_inv]
  · intro z
    change euc4FstCLM (R.toEquiv (D.Φ.toEquiv (R.toEquiv z))) = euc4FstCLM z
    have hRfst : ∀ w : Euc 4, euc4FstCLM (R.toEquiv w) = euc4FstCLM w := fun w => by
      ext i; fin_cases i <;> simp [R, childALead07_reflectV0, euc4FstCLM, euc4ToEuc2Prod]
    rw [hRfst, D.preserves_base, hRfst]
  · intro u₁ u₂ z ⟨hz1, hz3, hz2⟩
    apply D.sheet_disj_wall u₁ u₂
    change (D.Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u₁], WithLp.toLp 2 ![D.R_mid, u₂]))) 1 = 0 ∧
      (D.Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u₁], WithLp.toLp 2 ![D.R_mid, u₂]))) 3 = 0 ∧
      -(1 + ε₁) ≤ (D.Φ.toEquiv (euc2ProdToEuc4 (WithLp.toLp 2 ![0, u₁], WithLp.toLp 2 ![D.R_mid, u₂]))) 2
    dsimp only [z] at hz1 hz3 hz2
    change (R.toEquiv (D.Φ.toEquiv (R.toEquiv _))) 1 = 0 at hz1
    change (R.toEquiv (D.Φ.toEquiv (R.toEquiv _))) 3 = 0 at hz3
    change (R.toEquiv (D.Φ.toEquiv (R.toEquiv _))) 2 ≤ 1 + ε₁ at hz2
    rw [hR_sheet] at hz1 hz3 hz2
    simp only [R, childALead07_reflectV0, WithLp.ofLp_toLp, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] at hz1 hz3 hz2
    exact ⟨hz1, hz3, by linarith⟩
  · intro u₁ u₂
    change euc4SndCLM (R.toEquiv (D.Φ.toEquiv (R.toEquiv _))) = 0 ↔ _
    rw [hR_sheet, ← D.sheet_core_hits_iff u₁ u₂]
    constructor <;> intro h
    · ext i; fin_cases i
      · have h0 := congrArg (fun w : Euc 2 => w 0) h
        simp only [R, childALead07_reflectV0, euc4SndCLM, euc4ToEuc2Prod, WithLp.ofLp_toLp,
          Matrix.cons_val_zero, Matrix.cons_val_two, PiLp.zero_apply, neg_eq_zero] at h0 ⊢; exact h0
      · have h1 := congrArg (fun w : Euc 2 => w 1) h
        simpa [R, childALead07_reflectV0, euc4SndCLM, euc4ToEuc2Prod] using h1
    · ext i; fin_cases i
      · have h0 := congrArg (fun w : Euc 2 => w 0) h
        simp only [R, childALead07_reflectV0, euc4SndCLM, euc4ToEuc2Prod, WithLp.ofLp_toLp,
          Matrix.cons_val_zero, Matrix.cons_val_two, PiLp.zero_apply, neg_eq_zero] at h0 ⊢; exact h0
      · have h1 := congrArg (fun w : Euc 2 => w 1) h
        simpa [R, childALead07_reflectV0, euc4SndCLM, euc4ToEuc2Prod] using h1
  · intro v hv v_ref
    have hvref : ‖v_ref‖ ≤ D.R_col := by
      have h1 := euc2_norm_sq v_ref; have h2 := euc2_norm_sq v
      simp only [v_ref, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq] at h1
      nlinarith [norm_nonneg v_ref, norm_nonneg v]
    constructor
    · change R.toEquiv (D.Φ.toEquiv (R.toEquiv _)) = _
      rw [hR_sheet, D.hSheet_paramPlus v_ref hvref]
      ext i; fin_cases i <;> simp [R, childALead07_reflectV0, euc2ProdToEuc4, v_ref]
    · change R.toEquiv (D.Φ.toEquiv (R.toEquiv _)) = _
      rw [hR_sheet, D.hSheet_paramMinus v_ref hvref]
      ext i; fin_cases i <;> simp [R, childALead07_reflectV0, euc2ProdToEuc4, v_ref]

/-- **Global Manifold Lift of `ChildALead07FingerMoveModelData`**:
Lifts any `SmoothEucDiffeo 4` supported in `(-r_x0, r_x0) × (-s_hi, s_hi) × B(0, R_supp)` through
any smooth regular injective 4D chart `E : U → M` covering `closedBall 0 R_chart`
(`√(r_x0² + s_hi² + R_supp²) < R_chart`) to a global `SmoothDiffeo4D M` equal to `id` outside
`E '' ball 0 R_chart`. -/
theorem childALead07_exists_manifold_fingerMoveDiffeo
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U : Set Euc4} {E : Euc4 → M} {ε₁ ε_ext r_x0 s_lo s_hi R_chart : ℝ}
    (D : ChildALead07FingerMoveModelData ε₁ ε_ext r_x0 s_lo s_hi)
    (hε₁ : 0 < ε₁)
    (hR_pos : 0 < R_chart) (hBox_in_ball : r_x0 ^ 2 + s_hi ^ 2 + D.R_supp ^ 2 ≤ R_chart ^ 2)
    (hU_open : IsOpen U) (hBall_U : Metric.closedBall (0 : Euc4) R_chart ⊆ U)
    (hE_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E U)
    (hE_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z))
    (hE_inj : Set.InjOn E U) :
    ∃ Ψ : SmoothDiffeo4D M,
      (∀ z ∈ Metric.closedBall (0 : Euc4) R_chart, Ψ (E z) = E (D.Φ.toEquiv z)) ∧
      (∀ x : M, x ∉ E '' Metric.ball (0 : Euc4) R_chart → Ψ x = x) ∧
      MapsTo Ψ (E '' Metric.ball (0 : Euc4) R_chart) (E '' Metric.ball (0 : Euc4) R_chart) := by
  refine exists_smoothDiffeo4D_of_chart_supported hR_pos hU_open hBall_U hE_cd hE_bij hE_inj D.Φ ?_
  intro z hz
  have hge : R_chart ≤ ‖z‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hz)
  have hsq : R_chart ^ 2 ≤ (z 0) ^ 2 + (z 1) ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
    have h4 := norm_sq_euc4 z
    have h2 := euc2_norm_sq (euc4SndCLM z)
    simp only [euc4SndCLM, euc4ToEuc2Prod, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    nlinarith [norm_nonneg z]
  by_cases h0 : r_x0 ≤ |z 0|
  · exact D.supp_x0 z h0
  · by_cases h1 : s_hi ≤ |z 1|
    · exact D.supp_x1 z h1
    · push Not at h0 h1
      have h0sq : (z 0) ^ 2 < r_x0 ^ 2 := by nlinarith [sq_abs (z 0), abs_nonneg (z 0)]
      have h1sq : (z 1) ^ 2 < s_hi ^ 2 := by nlinarith [sq_abs (z 1), abs_nonneg (z 1)]
      have hRsupp_pos : 0 < D.R_supp := by
        obtain ⟨h1, h2, h3, _⟩ := D.hR_bounds; linarith
      have hv : D.R_supp ≤ ‖euc4SndCLM z‖ := by
        nlinarith [norm_nonneg (euc4SndCLM z)]
      exact D.supp_v z hv

end FingerMoveModel4D

#print axioms Poincare4DModern.Core.childALead07_exists_fingerMoveModel4D
#print axioms Poincare4DModern.Core.childALead07_exists_fingerMoveModel4D_isB
#print axioms Poincare4DModern.Core.childALead07_exists_manifold_fingerMoveDiffeo

end Poincare4DModern.Core
