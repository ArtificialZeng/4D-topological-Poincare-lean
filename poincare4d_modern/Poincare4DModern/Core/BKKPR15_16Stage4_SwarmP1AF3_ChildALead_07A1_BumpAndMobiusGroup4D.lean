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
lemma childALead07_exists_smooth_inv_Ioo_inc {f : ℝ → ℝ} {a b c d : ℝ}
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
    dsimp only [g]; split_ifs; exact Classical.choose_spec (hsurj y hy)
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
      have hL_eq : (L : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.toSpanSingleton ℝ (deriv f x) := by
        ext; simp [L, ContinuousLinearEquiv.unitsEquivAut]
      rw [hL_eq]; exact hd1.hasFDerivAt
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
      calc g z = g (f (ph.symm z)) := congrArg g hfz.symm
        _ = ph.symm z := hg_left (ph.symm z) hz_ab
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
    refine ⟨div_pos (by nlinarith [hs.1, hlo]) hden, (div_lt_one hden).mpr (by nlinarith [hs.1, hs.2, hlo])⟩
  have hq_deriv : HasDerivAt q (2 * s / (s_hi ^ 2 - s_lo ^ 2)) s := by
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 - s_lo ^ 2) (2 * s) s := by
      simpa using ((hasDerivAt_pow 2 s).sub_const (s_lo ^ 2))
    exact h1.div_const (s_hi ^ 2 - s_lo ^ 2)
  have hst_deriv := childALead07_hasDerivAt_smoothTransition_of_mem_Ioo hqs_mem
  have hcomp : HasDerivAt (fingerFlatBump s_lo s_hi)
      (-((Real.exp (-(q s)⁻¹) * (q s)⁻¹ ^ 2 * expNegInvGlue (1 - q s) +
          expNegInvGlue (q s) * (Real.exp (-(1 - q s)⁻¹) * (1 - q s)⁻¹ ^ 2)) /
        (expNegInvGlue (q s) + expNegInvGlue (1 - q s)) ^ 2 * (2 * s / (s_hi ^ 2 - s_lo ^ 2)))) s :=
    (hst_deriv.comp s hq_deriv).const_sub (1 : ℝ)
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

lemma childALead07_euc2_norm_sq (w : Euc 2) : ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 := by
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
  rw [childALead07_euc2_norm_sq]
  change (((w 0 - s) * (1 - s * w 0) - s * (w 1) ^ 2) / mobius2DDen s w) ^ 2 +
      ((w 1 * (1 - s ^ 2)) / mobius2DDen s w) ^ 2 = _
  have hd : mobius2DDen s w ≠ 0 := hden.ne'
  rw [div_pow, div_pow, ← add_div, div_eq_div_iff (pow_ne_zero 2 hd) hd]
  unfold mobius2DDen
  ring

lemma mobius2D_one_sub_norm_sq {s : ℝ} {w : Euc 2} (hden : 0 < mobius2DDen s w) :
    1 - ‖mobius2D s w‖ ^ 2 = (1 - s ^ 2) * (1 - ‖w‖ ^ 2) / mobius2DDen s w := by
  rw [mobius2D_norm_sq hden, childALead07_euc2_norm_sq]
  have hd : mobius2DDen s w ≠ 0 := hden.ne'
  rw [one_sub_div hd]
  congr 1
  unfold mobius2DDen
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
    have hw_sq := childALead07_euc2_norm_sq w
    have hw0 : |w 0| ≤ ‖w‖ := by
      have := PiLp.norm_apply_le w 0; simpa [Real.norm_eq_abs] using this
    have hsu : -(|s| * ‖w‖) ≤ s * w 0 := by
      have habs : |s * w 0| ≤ |s| * ‖w‖ := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hw0 (abs_nonneg s)
      exact (abs_le.mp habs).1
    have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith [sq_abs s, abs_nonneg s]
    have h1r : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have hdiff : ((‖w‖ + |s|) ^ 2 * mobius2DDen s w) -
        (((w 0 - s) ^ 2 + (w 1) ^ 2) * (1 + |s| * ‖w‖) ^ 2) =
        2 * (|s| * ‖w‖ + s * w 0) * (1 - ‖w‖ ^ 2) * (1 - s ^ 2) := by
      unfold mobius2DDen
      have hsq_s : |s| ^ 2 = s ^ 2 := sq_abs s
      have hy2 : (w 1) ^ 2 = ‖w‖ ^ 2 - (w 0) ^ 2 := by linarith
      rw [mul_pow, hy2]
      calc ((‖w‖ + |s|) ^ 2 * ((1 - s * w 0) ^ 2 + s ^ 2 * (‖w‖ ^ 2 - (w 0) ^ 2))) -
            (((w 0 - s) ^ 2 + (‖w‖ ^ 2 - (w 0) ^ 2)) * (1 + |s| * ‖w‖) ^ 2)
          = ((‖w‖ + |s|) ^ 2 * (1 - 2 * s * w 0 + |s| ^ 2 * ‖w‖ ^ 2)) -
            ((‖w‖ ^ 2 - 2 * s * w 0 + |s| ^ 2) * (1 + |s| * ‖w‖) ^ 2) := by rw [hsq_s]; ring
        _ = 2 * (|s| * ‖w‖ + s * w 0) * (1 - ‖w‖ ^ 2) * (1 - |s| ^ 2) := by ring
        _ = 2 * (|s| * ‖w‖ + s * w 0) * (1 - ‖w‖ ^ 2) * (1 - s ^ 2) := by rw [hsq_s]
    have hnn : 0 ≤ 2 * (|s| * ‖w‖ + s * w 0) * (1 - ‖w‖ ^ 2) * (1 - s ^ 2) := by
      have : 0 ≤ |s| * ‖w‖ + s * w 0 := by linarith
      positivity
    linarith
  have hrhs_nn : 0 ≤ (‖w‖ + |s|) / (1 + |s| * ‖w‖) := by positivity
  nlinarith [norm_nonneg (mobius2D s w)]

private def euc2ToComplex (w : Euc 2) : ℂ := ⟨w 0, w 1⟩

private lemma euc2ToComplex_inj : Function.Injective euc2ToComplex := fun a b h => by
  ext i; fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

private lemma mobius2D_toComplex {s : ℝ} {w : Euc 2} :
    euc2ToComplex (mobius2D s w) = (euc2ToComplex w - (s : ℂ)) / (1 - (s : ℂ) * euc2ToComplex w) := by
  have hns : Complex.normSq (1 - (s : ℂ) * euc2ToComplex w) = mobius2DDen s w := by
    simp [Complex.normSq_apply, euc2ToComplex, mobius2DDen]; ring
  apply Complex.ext
  · rw [Complex.div_re, hns]
    change ((w 0 - s) * (1 - s * w 0) - s * (w 1) ^ 2) / mobius2DDen s w = _
    simp only [euc2ToComplex, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · rw [Complex.div_im, hns]
    change (w 1 * (1 - s ^ 2)) / mobius2DDen s w = _
    simp only [euc2ToComplex, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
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
  rw [mobius2D_toComplex, mobius2D_toComplex, mobius2D_toComplex]
  rw [mobius2D_toComplex] at hc1
  push_cast at hc12 ⊢
  set z : ℂ := euc2ToComplex w
  set a₁ : ℂ := (s₁ : ℂ)
  set a₂ : ℂ := (s₂ : ℂ)
  have hL : ((z - a₂) / (1 - a₂ * z) - a₁) / (1 - a₁ * ((z - a₂) / (1 - a₂ * z))) =
      ((z - a₂) - a₁ * (1 - a₂ * z)) / ((1 - a₂ * z) - a₁ * (z - a₂)) := by
    have hnum : (z - a₂) / (1 - a₂ * z) - a₁ = ((z - a₂) - a₁ * (1 - a₂ * z)) / (1 - a₂ * z) := by
      rw [eq_div_iff hc2, sub_mul, div_mul_cancel₀ _ hc2]
    have hden' : 1 - a₁ * ((z - a₂) / (1 - a₂ * z)) = ((1 - a₂ * z) - a₁ * (z - a₂)) / (1 - a₂ * z) := by
      rw [eq_div_iff hc2, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hc2]
    rw [hnum, hden', div_div_div_cancel_right₀ hc2]
  have hR : (z - (a₁ + a₂) / (1 + a₁ * a₂)) / (1 - (a₁ + a₂) / (1 + a₁ * a₂) * z) =
      (z * (1 + a₁ * a₂) - (a₁ + a₂)) / ((1 + a₁ * a₂) - (a₁ + a₂) * z) := by
    have hnum : z - (a₁ + a₂) / (1 + a₁ * a₂) = (z * (1 + a₁ * a₂) - (a₁ + a₂)) / (1 + a₁ * a₂) := by
      rw [eq_div_iff h12c, sub_mul, div_mul_cancel₀ _ h12c]
    have hden' : 1 - (a₁ + a₂) / (1 + a₁ * a₂) * z = ((1 + a₁ * a₂) - (a₁ + a₂) * z) / (1 + a₁ * a₂) := by
      rw [eq_div_iff h12c, sub_mul, one_mul, mul_right_comm, div_mul_cancel₀ _ h12c]
    rw [hnum, hden', div_div_div_cancel_right₀ h12c]
  rw [hL, hR]
  congr 1 <;> ring

lemma mobius2D_chord_norm_ge {s r_mid y : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hrm0 : 0 < r_mid) (hrm1 : r_mid < 1) (hge : r_mid ≤ s) :
    (s - r_mid) / (1 - s * r_mid) ≤ ‖mobius2D s (WithLp.toLp 2 ![r_mid, y])‖ := by
  have h1sr : 0 < 1 - s * r_mid := by nlinarith
  have hden : 0 < mobius2DDen s (WithLp.toLp 2 ![r_mid, y]) := by
    unfold mobius2DDen; simp; nlinarith [sq_nonneg (s * y)]
  have hsq : ((s - r_mid) / (1 - s * r_mid)) ^ 2 ≤ ‖mobius2D s (WithLp.toLp 2 ![r_mid, y])‖ ^ 2 := by
    rw [mobius2D_norm_sq hden, div_pow, div_le_div_iff₀ (pow_pos h1sr 2) hden]
    simp only [mobius2DDen, Matrix.cons_val_zero, Matrix.cons_val_one]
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
  have hsq : (mobiusASeq k s) ^ 2 ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hsq hs0]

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
      have hm := (hasDerivAt_id s).fun_mul ha_diff.hasDerivAt
      convert (hasDerivAt_const s (1 : ℝ)).fun_add hm using 1
      · funext x; rfl
      · rw [id_eq]; ring
    have hq := hnum_d.fun_div hden_d hden.ne'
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
          have h1a : 0 < 1 - a ^ 2 := by nlinarith
          have hcmp : 1 - a ^ 2 ≤ 1 - (mobiusASeq k ε) ^ 2 := by nlinarith
          have hprod : 0 ≤ ε * (1 - a ^ 2) := mul_nonneg hε0.le h1a.le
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
  have hwsq := childALead07_euc2_norm_sq w
  have hw0 : |w 0| ≤ ‖w‖ := by
    have := PiLp.norm_apply_le w 0; simpa [Real.norm_eq_abs] using this
  have hprod : r_mid * w 0 ≤ ‖w‖ := by
    have : r_mid * w 0 ≤ r_mid * |w 0| := mul_le_mul_of_nonneg_left (le_abs_self _) hrm0.le
    nlinarith [abs_nonneg (w 0)]
  nlinarith [sq_nonneg (1 - ‖w‖)]

lemma mobiusChordDelta_pos {r_mid : ℝ} {w : Euc 2} (hrm0 : 0 ≤ r_mid) (hrm1 : r_mid < 1) (hw : ‖w‖ < 1) :
    0 < mobiusChordDelta r_mid w := by
  unfold mobiusChordDelta
  have hwsq := childALead07_euc2_norm_sq w
  have h1 : 0 < 1 - ((w 0) ^ 2 + (w 1) ^ 2) := by nlinarith [norm_nonneg w]
  have h2 : 0 ≤ 4 * (1 - r_mid ^ 2) * (w 1) ^ 2 := by
    have : 0 ≤ 1 - r_mid ^ 2 := by nlinarith
    positivity
  nlinarith

lemma mobiusChordSInv_bounds {r_col r_star r_mid : ℝ} {w : Euc 2}
    (hrc0 : 0 < r_col) (hrc_rs : r_col < r_star) (hrs_rm : r_star < r_mid) (hrm1 : r_mid < 1)
    (hw : ‖w‖ ≤ r_col) :
    0 < mobiusChordSInv r_mid w ∧
    mobiusChordSInv r_mid w < (r_star + r_mid) / (1 + r_star * r_mid) ∧
    mobius2D (mobiusChordSInv r_mid w) (WithLp.toLp 2 ![r_mid, mobiusChordYInv r_mid w]) = w := by
  have hw1 : ‖w‖ < 1 := hw.trans_lt (hrc_rs.trans (hrs_rm.trans hrm1))
  have hrs0 : 0 < r_star := hrc0.trans hrc_rs
  have hrm0 : 0 < r_mid := hrs0.trans hrs_rm
  have hB : 0 < mobiusChordB r_mid w := mobiusChordB_pos hrm0 hrm1 hw1
  have hΔ : 0 < mobiusChordDelta r_mid w := mobiusChordDelta_pos hrm0.le hrm1 hw1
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
    · change ((w 0 - -s) * (1 - -s * w 0) - -s * (w 1) ^ 2) / ((1 - -s * w 0) ^ 2 + (-s * w 1) ^ 2) = r_mid
      have hd : (1 - -s * w 0) ^ 2 + (-s * w 1) ^ 2 ≠ 0 := by
        simpa [mobius2DDen] using hden_ns.ne'
      rw [div_eq_iff hd]
      unfold mobiusChordB at hquad_zero
      nlinarith [hquad_zero]
    · change (w 1 * (1 - (-s) ^ 2)) / ((1 - -s * w 0) ^ 2 + (-s * w 1) ^ 2) = mobiusChordYInv r_mid w
      unfold mobiusChordYInv
      change (w 1 * (1 - (-s) ^ 2)) / ((1 - -s * w 0) ^ 2 + (-s * w 1) ^ 2) =
        (w 1 * (1 - s ^ 2)) / ((1 + s * w 0) ^ 2 + (s * w 1) ^ 2)
      ring_nf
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
    have hnorm_ge := mobius2D_chord_norm_ge (y := mobiusChordYInv r_mid w) hs_pos.le hs_lt1 hrm0 hrm1 (ha_gt_rm.le.trans hge)
    rw [hmob_eq] at hnorm_ge
    have hmono_frac : r_star ≤ (s - r_mid) / (1 - s * r_mid) := by
      have h1sr : 0 < 1 - s * r_mid := by nlinarith
      have h1_sr : 0 < 1 + r_star * r_mid := by positivity
      have h1ar_eq : 1 - a * r_mid = (1 - r_mid ^ 2) / (1 + r_star * r_mid) := by
        dsimp only [a]
        calc 1 - (r_star + r_mid) / (1 + r_star * r_mid) * r_mid
            = (1 + r_star * r_mid) / (1 + r_star * r_mid) -
                (r_star + r_mid) * r_mid / (1 + r_star * r_mid) := by
              rw [div_self h1_sr.ne', div_mul_eq_mul_div]
          _ = ((1 + r_star * r_mid) - (r_star + r_mid) * r_mid) / (1 + r_star * r_mid) :=
              (sub_div _ _ _).symm
          _ = (1 - r_mid ^ 2) / (1 + r_star * r_mid) := by congr 1; ring
      have h1ar : 0 < 1 - a * r_mid := by rw [h1ar_eq]; exact div_pos (by nlinarith) h1_sr
      have ha_eq : (a - r_mid) / (1 - a * r_mid) = r_star := by
        have h2 : 0 < 1 - r_mid ^ 2 := by nlinarith
        have hnum : a - r_mid = r_star * (1 - r_mid ^ 2) / (1 + r_star * r_mid) := by
          dsimp only [a]
          calc (r_star + r_mid) / (1 + r_star * r_mid) - r_mid
              = (r_star + r_mid) / (1 + r_star * r_mid) -
                  r_mid * (1 + r_star * r_mid) / (1 + r_star * r_mid) := by
                rw [mul_div_cancel_right₀ r_mid h1_sr.ne']
            _ = ((r_star + r_mid) - r_mid * (1 + r_star * r_mid)) / (1 + r_star * r_mid) :=
                (sub_div _ _ _).symm
            _ = r_star * (1 - r_mid ^ 2) / (1 + r_star * r_mid) := by congr 1; ring
        rw [hnum, h1ar_eq, div_div_div_cancel_right₀ h1_sr.ne', mul_div_cancel_right₀ _ h2.ne']
      rw [← ha_eq, div_le_div_iff₀ h1ar h1sr]
      have : 0 ≤ (s - a) * (1 - r_mid ^ 2) := by
        have : 0 ≤ s - a := sub_nonneg.mpr hge
        have : 0 < 1 - r_mid ^ 2 := by nlinarith
        positivity
      linarith
    linarith
  exact ⟨hs_pos, hs_lt_a, hmob_eq⟩

lemma mobiusChordSInv_zero {r_mid : ℝ} :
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
    fun w hw => (hΔ_cd.contDiffAt.sqrt (mobiusChordDelta_pos hrm0.le hrm1 (mem_ball_zero_iff.mp hw)).ne').contDiffWithinAt
  refine (contDiff_const.mul (contDiff_const.sub hc0)).contDiffOn.div (hB_cd.contDiffOn.add hsq_cd) ?_
  intro w hw
  have h1 := mobiusChordB_pos hrm0 hrm1 (mem_ball_zero_iff.mp hw)
  have h2 := Real.sqrt_pos.mpr (mobiusChordDelta_pos hrm0.le hrm1 (mem_ball_zero_iff.mp hw))
  linarith

lemma mobiusChordYInv_contDiffOn {r_col r_star r_mid : ℝ}
    (hrc0 : 0 < r_col) (hrc_rs : r_col < r_star) (hrs_rm : r_star < r_mid) (hrm1 : r_mid < 1) :
    ContDiffOn ℝ ∞ (mobiusChordYInv r_mid) (Metric.closedBall (0 : Euc 2) r_col) := by
  have hrs0 : 0 < r_star := hrc0.trans hrc_rs
  have hrm0 : 0 < r_mid := hrs0.trans hrs_rm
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


#print axioms Poincare4DModern.Core.childALead07_smoothEucDiffeo4_of_bijective
#print axioms Poincare4DModern.Core.fingerFlatBump_exists_smooth_inv
#print axioms Poincare4DModern.Core.mobius2D_comp
#print axioms Poincare4DModern.Core.mobiusASeq_reaches
#print axioms Poincare4DModern.Core.mobiusChordSInv_bounds
#print axioms Poincare4DModern.Core.mobiusChordYInv_contDiffOn

end Poincare4DModern.Core
