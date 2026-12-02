import Poincare4DModern.Outer.BKKPR20_Step3_ImmersedPushoffAndArc5D

/-!
# BKKPR Chapter 20 Step 3 — Pure Euclidean Smooth Neck Model (`swirl2D`, `neckHeightReparam`, Cap Blowups & Blend)

This module constructs all pure-Euclidean (`ℝ²` and `ℝ⁴`) geometric primitives for gluing two
transverse `C^∞` framed 2-sphere caps `F₀^δ` (at `x₃ = -1`) and `F₁^δ` (at `x₃ = +1`) along a
straightened `ℝ⁴` tube `(-2, 2)⁴` (where the guiding 2-sphere is `{X₀ = X₁ = 0}`):

1. **Part 1 — Compactly Supported 2D Swirl Diffeomorphism (`swirl2D`)**:
   Global `C^∞` diffeomorphism of `ℝ²` preserving Euclidean norm, equal to `id` on `‖u‖ ≥ r₀`,
   and equal to `rot2Mat θ` on `‖u‖ ≤ r₀ / 2`. Used to align the projected normal frame directions
   `S₀ (0, 1)` and `S₁ (0, 1)` with `+∂H` at both endpoints of an embedded strip on `S²`.

2. **Part 2 — Strictly Increasing `C^∞` Neck-Height Reparametrization (`neckHeightReparam`)**:
   Explicit closed-form `ζ_δ : ℝ → ℝ` with `ζ_δ(x) = -1 + δ c₀ (x + 1)` on `x ≤ -1/2`,
   `ζ_δ(x) = +1 + δ c₁ (x - 1)` on `x ≥ +1/2`, `deriv ζ_δ ≥ min(δ c₀, δ c₁) > 0` everywhere,
   and `deriv ζ_δ ≥ m₀ > 0` (independent of `δ`) on `[-3/8, 3/8]`.

3. **Part 3 — Radial Cap Blowup Diffeomorphisms (`southCapBlowupScale`, `northCapBlowupScale`)**:
   Exact `δ → 0⁺` tangent blowups of `mobiusBoostZ (-μ_δ) ∘ smoothSouthCapDisk` and
   `sphereLatStretch δ ∘ smoothNorthCapDiskL` on `{‖w‖ < 3}`, proving that every convex
   combination `w ↦ ((1 - λ) g_S(‖w‖²) + λ g_N(‖w‖²)) • w` is a globally injective orientation-
   preserving `C^∞` diffeomorphism on `{‖w‖ < 3}`!

4. **Part 4 — Pure Euclidean Smooth Neck Blend (`exists_euclidean_neck_blend_4d`)**:
   Given smooth endpoint families `F₀^δ, F₁^δ` whose `O(δ)` Taylor expansions match
   `(0, 0, 0, ∓1) + δ J_i (φ_i(w), x₂, t)` with `O(δ²)` `C¹` remainder, produces `ε > 0`, `δ > 0`,
   and a globally `C^∞` map `Φ_final : Euc4 → Euc4` that agrees identically with `F₀^δ` near `x₃ = -1`,
   agrees identically with `F₁^δ` near `x₃ = +1`, is globally injective with bijective `fderiv` on
   `B_cyl = {‖w‖ ≤ 5/2, |x₂| ≤ 2 ε, |x₃| ≤ 1 + 2 ε}`, stays in `(-2, 2)⁴`, and avoids `{X = 0}`
   everywhere on the shaft `{1/2 ≤ ‖w‖ ≤ 5/2, |x₂| ≤ 2 ε, |x₃| ≤ 1 + 2 ε}`!
-/

set_option autoImplicit false

noncomputable section

open scoped Topology Manifold ContDiff BigOperators
open Set Metric Filter Poincare4DModern.Core Poincare4DModern.DiffTop

namespace Poincare4DModern.Outer

/-! ## Part 1 — Compactly Supported 2D Swirl Diffeomorphism (`swirl2D`) -/

section Part1Swirl2D

/-- Explicit 2D rotation by angle `α`. -/
def rot2Mat (α : ℝ) (u : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![Real.cos α * u 0 - Real.sin α * u 1, Real.sin α * u 0 + Real.cos α * u 1]

lemma rot2Mat_contDiff : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => rot2Mat p.1 p.2) := by
  have hc : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => Real.cos p.1) := Real.contDiff_cos.comp contDiff_fst
  have hs : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => Real.sin p.1) := Real.contDiff_sin.comp contDiff_fst
  have h0 : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => p.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => p.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  match i with
  | 0 => exact (hc.mul h0).sub (hs.mul h1)
  | 1 => exact (hs.mul h0).add (hc.mul h1)

lemma rot2Mat_norm_sq (α : ℝ) (u : Euc 2) :
    rot2Mat α u 0 ^ 2 + rot2Mat α u 1 ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  simp only [rot2Mat, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hcs := Real.cos_sq_add_sin_sq α
  nlinarith

lemma rot2Mat_zero (u : Euc 2) : rot2Mat 0 u = u := by
  refine PiLp.ext fun i => match i with
    | 0 => by simp [rot2Mat]
    | 1 => by simp [rot2Mat]

lemma rot2Mat_add (α β : ℝ) (u : Euc 2) : rot2Mat α (rot2Mat β u) = rot2Mat (α + β) u := by
  refine PiLp.ext fun i => match i with
    | 0 => by simp only [rot2Mat, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Real.cos_add, Real.sin_add]; ring
    | 1 => by simp only [rot2Mat, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Real.cos_add, Real.sin_add]; ring

lemma rot2Mat_neg_cancel (α : ℝ) (u : Euc 2) : rot2Mat (-α) (rot2Mat α u) = u := by
  rw [rot2Mat_add, neg_add_cancel, rot2Mat_zero]

lemma exists_angle_cos_sin_euc2 {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = c ∧ Real.sin θ = s := by
  have hc_lo : -1 ≤ c := by nlinarith [sq_nonneg s]
  have hc_hi : c ≤ 1 := by nlinarith [sq_nonneg s]
  by_cases hs : 0 ≤ s
  · refine ⟨Real.arccos c, Real.cos_arccos hc_lo hc_hi, ?_⟩
    rw [Real.sin_arccos]
    have : 1 - c ^ 2 = s ^ 2 := by linarith
    rw [this, Real.sqrt_sq hs]
  · push Not at hs
    refine ⟨-Real.arccos c, by rw [Real.cos_neg, Real.cos_arccos hc_lo hc_hi], ?_⟩
    rw [Real.sin_neg, Real.sin_arccos]
    have : 1 - c ^ 2 = (-s) ^ 2 := by nlinarith
    rw [this, Real.sqrt_sq (by linarith)]; ring

/-- Given any nonzero `v : Euc 2`, there is `θ : ℝ` with `rot2Mat (-θ) v = (0, ‖v‖)`! -/
lemma exists_rot2Mat_align_posY (v : Euc 2) (hv : v ≠ 0) :
    ∃ θ : ℝ, rot2Mat (-θ) v = WithLp.toLp 2 ![0, ‖v‖] := by
  have hn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hsq : (v 1 / ‖v‖) ^ 2 + (v 0 / ‖v‖) ^ 2 = 1 := by
    have hns : v 0 ^ 2 + v 1 ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [div_pow, div_pow, ← add_div]; field_simp [hn_pos.ne']; linarith
  obtain ⟨θ, hcos, hsin⟩ := exists_angle_cos_sin_euc2 hsq
  refine ⟨θ, PiLp.ext fun i => match i with
    | 0 => by
      simp only [rot2Mat, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Real.cos_neg, Real.sin_neg, hcos, hsin]
      field_simp [hn_pos.ne']; ring
    | 1 => by
      simp only [rot2Mat, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Real.cos_neg, Real.sin_neg, hcos, hsin]
      have hns : v 0 ^ 2 + v 1 ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      field_simp [hn_pos.ne']; nlinarith⟩

/-- Smooth radial bump equal to `1` on `‖u‖ ≤ r₀ / 2` and `0` on `‖u‖ ≥ r₀`. -/
def swirlBump (r₀ : ℝ) (u : Euc 2) : ℝ :=
  1 - Real.smoothTransition ((4 * (u 0 ^ 2 + u 1 ^ 2) - r₀ ^ 2) / (3 * r₀ ^ 2))

lemma swirlBump_contDiff (r₀ : ℝ) : ContDiff ℝ ∞ (swirlBump r₀) := by
  have h0 : ContDiff ℝ ∞ (fun u : Euc 2 => u 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ ∞ (fun u : Euc 2 => u 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul ((h0.pow 2).add (h1.pow 2))).sub contDiff_const).div_const _))

lemma swirlBump_eq_one {r₀ : ℝ} (hr₀ : 0 < r₀) {u : Euc 2} (hu : ‖u‖ ≤ r₀ / 2) :
    swirlBump r₀ u = 1 := by
  have hns : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hle : (4 * (u 0 ^ 2 + u 1 ^ 2) - r₀ ^ 2) / (3 * r₀ ^ 2) ≤ 0 := by
    rw [hns]; exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg u]) (by positivity)
  unfold swirlBump; rw [Real.smoothTransition.zero_of_nonpos hle, sub_zero]

lemma swirlBump_eq_zero {r₀ : ℝ} (hr₀ : 0 < r₀) {u : Euc 2} (hu : r₀ ≤ ‖u‖) :
    swirlBump r₀ u = 0 := by
  have hns : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hge : 1 ≤ (4 * (u 0 ^ 2 + u 1 ^ 2) - r₀ ^ 2) / (3 * r₀ ^ 2) := by
    rw [hns, le_div_iff₀ (by positivity)]; nlinarith [norm_nonneg u]
  unfold swirlBump; rw [Real.smoothTransition.one_of_one_le hge, sub_self]

/-- Compactly supported 2D swirl diffeomorphism `swirl2D θ r₀`: equals `rot2Mat θ` on `‖u‖ ≤ r₀ / 2`
and `id` on `‖u‖ ≥ r₀`, with exact global `C^∞` inverse `swirl2D (-θ) r₀`! -/
def swirl2D (θ r₀ : ℝ) (u : Euc 2) : Euc 2 :=
  rot2Mat (θ * swirlBump r₀ u) u

lemma swirl2D_contDiff (θ r₀ : ℝ) : ContDiff ℝ ∞ (swirl2D θ r₀) :=
  rot2Mat_contDiff.comp ((contDiff_const.mul (swirlBump_contDiff r₀)).prodMk contDiff_id)

lemma swirl2D_norm_sq (θ r₀ : ℝ) (u : Euc 2) :
    swirl2D θ r₀ u 0 ^ 2 + swirl2D θ r₀ u 1 ^ 2 = u 0 ^ 2 + u 1 ^ 2 :=
  rot2Mat_norm_sq _ u

lemma swirl2D_norm (θ r₀ : ℝ) (u : Euc 2) : ‖swirl2D θ r₀ u‖ = ‖u‖ := by
  have h1 : ‖swirl2D θ r₀ u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simpa [Real.norm_eq_abs, sq_abs] using swirl2D_norm_sq θ r₀ u
  nlinarith [norm_nonneg (swirl2D θ r₀ u), norm_nonneg u]

lemma swirl2D_inv (θ r₀ : ℝ) (u : Euc 2) : swirl2D (-θ) r₀ (swirl2D θ r₀ u) = u := by
  unfold swirl2D
  have hb : swirlBump r₀ (rot2Mat (θ * swirlBump r₀ u) u) = swirlBump r₀ u := by
    unfold swirlBump; rw [rot2Mat_norm_sq]
  rw [hb, neg_mul, rot2Mat_neg_cancel]

lemma swirl2D_bijective (θ r₀ : ℝ) : Function.Bijective (swirl2D θ r₀) :=
  ⟨fun a b h => by have := congrArg (swirl2D (-θ) r₀) h; rwa [swirl2D_inv, swirl2D_inv] at this,
   fun b => ⟨swirl2D (-θ) r₀ b, by simpa using swirl2D_inv (-θ) r₀ b⟩⟩

lemma swirl2D_bijective_fderiv (θ r₀ : ℝ) (u : Euc 2) :
    Function.Bijective (fderiv ℝ (swirl2D θ r₀) u) := by
  have h1 := ((swirl2D_contDiff (-θ) r₀).differentiable (by simp) (swirl2D θ r₀ u)).hasFDerivAt.comp u
    ((swirl2D_contDiff θ r₀).differentiable (by simp) u).hasFDerivAt
  have hid : swirl2D (-θ) r₀ ∘ swirl2D θ r₀ = id := funext (swirl2D_inv θ r₀)
  rw [hid] at h1
  have hcomp : (fderiv ℝ (swirl2D (-θ) r₀) (swirl2D θ r₀ u)).comp (fderiv ℝ (swirl2D θ r₀) u) =
      ContinuousLinearMap.id ℝ (Euc 2) := h1.unique (hasFDerivAt_id u)
  have hinj : Function.Injective (fderiv ℝ (swirl2D θ r₀) u) := fun a b hab => by
    have h := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L a) hcomp
    have h' := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L b) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h h'
    rw [← h, ← h', hab]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma swirl2D_eq_self_of_ge {θ r₀ : ℝ} (hr₀ : 0 < r₀) {u : Euc 2} (hu : r₀ ≤ ‖u‖) :
    swirl2D θ r₀ u = u := by
  unfold swirl2D; rw [swirlBump_eq_zero hr₀ hu, mul_zero, rot2Mat_zero]

lemma swirl2D_eq_rot2_of_le {θ r₀ : ℝ} (hr₀ : 0 < r₀) {u : Euc 2} (hu : ‖u‖ ≤ r₀ / 2) :
    swirl2D θ r₀ u = rot2Mat θ u := by
  unfold swirl2D; rw [swirlBump_eq_one hr₀ hu, mul_one]

lemma swirl2D_zero (θ r₀ : ℝ) : swirl2D θ r₀ 0 = 0 := by
  refine PiLp.ext fun i => match i with
    | 0 => by simp [swirl2D, rot2Mat]
    | 1 => by simp [swirl2D, rot2Mat]

end Part1Swirl2D

/-! ## Part 2 — Strictly Increasing `C^∞` Neck-Height Reparametrization (`neckHeightReparam`) -/

section Part2NeckHeightReparam

/-- Closed-form `C^∞` strictly increasing neck-height reparametrization `ζ(x)`:
- equals `-1 + δ c₀ (x + 1)` for `x ≤ -1/2`,
- equals `+1 + δ c₁ (x - 1)` for `x ≥ +1/2`,
- has `deriv ζ x ≥ min (δ c₀) (δ c₁) > 0` everywhere, AND
- has `deriv ζ x ≥ m₀ > 0` (independent of `δ`!) on `[-3/8, 3/8]`! -/
def neckHeightReparam (δ c₀ c₁ : ℝ) (x : ℝ) : ℝ :=
  (1 - Real.smoothTransition (x + 1 / 2)) * (-1 + δ * c₀ * (x + 1)) +
    Real.smoothTransition (x + 1 / 2) * (1 + δ * c₁ * (x - 1))

lemma neckHeightReparam_contDiff (δ c₀ c₁ : ℝ) : ContDiff ℝ ∞ (neckHeightReparam δ c₀ c₁) := by
  have hh : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothTransition (x + 1 / 2)) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  exact ((contDiff_const.sub hh).mul (contDiff_const.add (contDiff_const.mul (contDiff_id.add contDiff_const)))).add
    (hh.mul (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))))

lemma neckHeightReparam_of_le (δ c₀ c₁ : ℝ) {x : ℝ} (hx : x ≤ -1 / 2) :
    neckHeightReparam δ c₀ c₁ x = -1 + δ * c₀ * (x + 1) := by
  unfold neckHeightReparam; rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring

lemma neckHeightReparam_of_ge (δ c₀ c₁ : ℝ) {x : ℝ} (hx : 1 / 2 ≤ x) :
    neckHeightReparam δ c₀ c₁ x = 1 + δ * c₁ * (x - 1) := by
  unfold neckHeightReparam; rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring

lemma hasDerivAt_neckHeightReparam (δ c₀ c₁ x : ℝ) :
    HasDerivAt (neckHeightReparam δ c₀ c₁)
      (deriv Real.smoothTransition (x + 1 / 2) * (2 - δ * c₀ * (x + 1) + δ * c₁ * (x - 1)) +
        (1 - Real.smoothTransition (x + 1 / 2)) * (δ * c₀) +
        Real.smoothTransition (x + 1 / 2) * (δ * c₁)) x := by
  have hh : HasDerivAt (fun t : ℝ => Real.smoothTransition (t + 1 / 2))
      (deriv Real.smoothTransition (x + 1 / 2)) x := by
    have h1 := ((Real.smoothTransition.contDiff.differentiable (by simp) (x + 1 / 2)).hasDerivAt).comp x
      ((hasDerivAt_id x).add_const (1 / 2 : ℝ))
    simpa only [mul_one] using h1
  have hl0 : HasDerivAt (fun t : ℝ => -1 + δ * c₀ * (t + 1)) (δ * c₀) x := by
    have h := ((hasDerivAt_id x).add_const (1 : ℝ)).const_mul (δ * c₀)
    simpa only [mul_one] using h.const_add (-1 : ℝ)
  have hl1 : HasDerivAt (fun t : ℝ => 1 + δ * c₁ * (t - 1)) (δ * c₁) x := by
    have h := ((hasDerivAt_id x).sub_const (1 : ℝ)).const_mul (δ * c₁)
    simpa only [mul_one] using h.const_add (1 : ℝ)
  have htot := ((hh.const_sub (1 : ℝ)).mul hl0).add (hh.mul hl1)
  convert htot using 1; ring

lemma deriv_smoothTransition_nonneg_e5d (t : ℝ) : 0 ≤ deriv Real.smoothTransition t := by
  by_cases ht0 : t ≤ 0
  · by_cases hlt : t < 0
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt] with s hs; exact Real.smoothTransition.zero_of_nonpos (mem_Iio.mp hs).le
      rw [hev.deriv_eq, deriv_const]
    · have ht_eq : t = 0 := le_antisymm ht0 (not_lt.mp hlt)
      subst ht_eq
      -- Right derivative ≥ 0 since `smoothTransition ≥ 0` and `smoothTransition 0 = 0`!
      have hd := (Real.smoothTransition.contDiff.differentiable (by simp) (0 : ℝ)).hasDerivAt
      have hnonneg : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ (Real.smoothTransition s - Real.smoothTransition 0) / (s - 0) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [Real.smoothTransition.zero_of_nonpos le_rfl, sub_zero, sub_zero]
        exact div_nonneg (Real.smoothTransition.nonneg s) (mem_Ioi.mp hs).le
      exact ge_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hd |>.mono_left nhdsWithin_le_nhds |>.mono_left (nhdsWithin_mono 0 fun s hs => ne_of_gt hs))
        (by simpa [slope_def_field] using hnonneg)
  · push Not at ht0
    by_cases ht1 : 1 ≤ t
    · by_cases hgt : 1 < t
      · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hgt] with s hs; exact Real.smoothTransition.one_of_one_le (mem_Ioi.mp hs).le
        rw [hev.deriv_eq, deriv_const]
      · have ht_eq : t = 1 := le_antisymm (not_lt.mp hgt) ht1
        subst ht_eq
        have hd := (Real.smoothTransition.contDiff.differentiable (by simp) (1 : ℝ)).hasDerivAt
        have hnonneg : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 ≤ (Real.smoothTransition s - Real.smoothTransition 1) / (s - 1) := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          rw [Real.smoothTransition.one_of_one_le le_rfl]
          exact div_nonneg_of_nonpos (sub_nonpos.mpr (Real.smoothTransition.le_one s)) (sub_nonpos.mpr (mem_Iio.mp hs).le)
        exact ge_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hd |>.mono_left nhdsWithin_le_nhds |>.mono_left (nhdsWithin_mono 1 fun s hs => ne_of_lt hs))
          (by simpa [slope_def_field] using hnonneg)
    · push Not at ht1
      exact (deriv_smoothTransition_pos ht0 ht1).le

lemma deriv_neckHeightReparam_ge {δ c₀ c₁ : ℝ} (hδ : 0 < δ) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hsmall : δ * (c₀ + c₁) ≤ 1 / 2) (x : ℝ) :
    min (δ * c₀) (δ * c₁) ≤ deriv (neckHeightReparam δ c₀ c₁) x ∧
    (x ∈ Set.Icc (-3 / 8 : ℝ) (3 / 8) →
      deriv Real.smoothTransition (x + 1 / 2) ≤ deriv (neckHeightReparam δ c₀ c₁) x) := by
  rw [(hasDerivAt_neckHeightReparam δ c₀ c₁ x).deriv]
  have h0 : 0 ≤ Real.smoothTransition (x + 1 / 2) := Real.smoothTransition.nonneg _
  have h1 : Real.smoothTransition (x + 1 / 2) ≤ 1 := Real.smoothTransition.le_one _
  have hterm2 : min (δ * c₀) (δ * c₁) ≤
      (1 - Real.smoothTransition (x + 1 / 2)) * (δ * c₀) + Real.smoothTransition (x + 1 / 2) * (δ * c₁) := by
    have ha : min (δ * c₀) (δ * c₁) ≤ δ * c₀ := min_le_left _ _
    have hb : min (δ * c₀) (δ * c₁) ≤ δ * c₁ := min_le_right _ _
    nlinarith
  have hterm1 : 0 ≤ deriv Real.smoothTransition (x + 1 / 2) * (2 - δ * c₀ * (x + 1) + δ * c₁ * (x - 1)) := by
    by_cases hlt : x + 1 / 2 < 0
    · have hev : Real.smoothTransition =ᶠ[𝓝 (x + 1 / 2)] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt] with s hs; exact Real.smoothTransition.zero_of_nonpos (mem_Iio.mp hs).le
      rw [hev.deriv_eq, deriv_const, zero_mul]
    · by_cases hgt : 1 < x + 1 / 2
      · have hev : Real.smoothTransition =ᶠ[𝓝 (x + 1 / 2)] fun _ => (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hgt] with s hs; exact Real.smoothTransition.one_of_one_le (mem_Ioi.mp hs).le
        rw [hev.deriv_eq, deriv_const, zero_mul]
      · push Not at hlt hgt
        have hpos : 1 ≤ 2 - δ * c₀ * (x + 1) + δ * c₁ * (x - 1) := by
          have h1' : x + 1 ≤ 3 / 2 := by linarith
          have h2' : -(x - 1) ≤ 3 / 2 := by linarith
          have h3' : δ * c₀ * (x + 1) ≤ δ * c₀ * (3 / 2) := mul_le_mul_of_nonneg_left h1' (by positivity)
          have h4' : δ * c₁ * (-(x - 1)) ≤ δ * c₁ * (3 / 2) := mul_le_mul_of_nonneg_left h2' (by positivity)
          nlinarith
        exact mul_nonneg (deriv_smoothTransition_nonneg_e5d _) (by linarith)
  refine ⟨by linarith, fun hx => ?_⟩
  have hpos : 1 ≤ 2 - δ * c₀ * (x + 1) + δ * c₁ * (x - 1) := by
    have h1' : x + 1 ≤ 3 / 2 := by linarith [hx.2]
    have h2' : -(x - 1) ≤ 3 / 2 := by linarith [hx.1]
    have h3' : δ * c₀ * (x + 1) ≤ δ * c₀ * (3 / 2) := mul_le_mul_of_nonneg_left h1' (by positivity)
    have h4' : δ * c₁ * (-(x - 1)) ≤ δ * c₁ * (3 / 2) := mul_le_mul_of_nonneg_left h2' (by positivity)
    nlinarith
  have hd_nn := deriv_smoothTransition_nonneg_e5d (x + 1 / 2)
  have hm_pos : 0 < min (δ * c₀) (δ * c₁) := lt_min (by positivity) (by positivity)
  nlinarith

lemma strictMono_neckHeightReparam {δ c₀ c₁ : ℝ} (hδ : 0 < δ) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hsmall : δ * (c₀ + c₁) ≤ 1 / 2) : StrictMono (neckHeightReparam δ c₀ c₁) :=
  strictMono_of_deriv_pos fun x =>
    lt_of_lt_of_le (lt_min (by positivity) (by positivity)) (deriv_neckHeightReparam_ge hδ hc₀ hc₁ hsmall x).1

end Part2NeckHeightReparam

/-! ## Part 3 — Radial Cap Blowup Diffeomorphisms (`southCapBlowupScale`, `northCapBlowupScale`) -/

section Part3CapBlowups

/-- Exact `δ → 0⁺` tangent blowup scale for `mobiusBoostZ (-(1 - δ²)/(1 + δ²)) ∘ smoothSouthCapDisk`:
`g_S(t) = (2 / (1 - smoothSouthCapLat t)) * smoothSouthCapScale t` (`t = ‖w‖² < 9`). -/
def southCapBlowupScale (t : ℝ) : ℝ :=
  (2 / (1 - smoothSouthCapLat t)) * smoothSouthCapScale t

/-- Exact `δ → 0⁺` tangent blowup scale for `sphereLatStretch δ ∘ smoothNorthCapDiskL`:
`g_N(t) = (1 / smoothNorthCapLatL t) * smoothNorthCapScaleL t` (`t = ‖w‖² < 9`). -/
def northCapBlowupScale (t : ℝ) : ℝ :=
  (1 / smoothNorthCapLatL t) * smoothNorthCapScaleL t

lemma deriv_smoothSouthCapLat_pos {t : ℝ} (ht0 : 0 ≤ t) (ht9 : t < 9) :
    0 < deriv smoothSouthCapLat t := by
  by_cases h1 : t < 3 / 4
  · have hev : smoothSouthCapLat =ᶠ[𝓝 t] fun s => -1 + s / 4 := by
      filter_upwards [Iio_mem_nhds h1] with s hs; exact smoothSouthCapLat_of_le (mem_Iio.mp hs).le
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun s : ℝ => -1 + s / 4) (1 / 4) t := by
      simpa using ((hasDerivAt_id t).div_const 4).const_add (-1 : ℝ)
    rw [hd.deriv]; norm_num
  · push Not at h1
    have hev : smoothSouthCapLat =ᶠ[𝓝 t] fun s =>
        (1 - Real.smoothTransition (8 * (s - 3 / 4))) * (-1 + s / 4) +
          Real.smoothTransition (8 * (s - 3 / 4)) * (-3 / 4 + (1 / 2) * Real.sqrt (Real.sqrt s - 3 / 4)) := by
      filter_upwards [Ioi_mem_nhds (show (5 / 8 : ℝ) < t by linarith)] with s hs
      unfold smoothSouthCapLat; exact ite_eq_right (not_le.mpr (mem_Ioi.mp hs))
    rw [hev.deriv_eq]
    have ht_pos : 0 < t := by linarith
    have hst : (3 / 4 : ℝ) < Real.sqrt t := by
      rw [show (3 / 4 : ℝ) = Real.sqrt (9 / 16) by rw [show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hrad_pos : 0 < Real.sqrt t - 3 / 4 := by linarith
    have hsq2_pos : 0 < Real.sqrt (Real.sqrt t - 3 / 4) := Real.sqrt_pos.mpr hrad_pos
    have hφ : HasDerivAt (fun s : ℝ => Real.smoothTransition (8 * (s - 3 / 4)))
        (deriv Real.smoothTransition (8 * (t - 3 / 4)) * 8) t :=
      ((Real.smoothTransition.contDiff.differentiable (by simp) _).hasDerivAt).comp t
        (((hasDerivAt_id t).sub_const (3 / 4 : ℝ)).const_mul 8 |>.congr_deriv (by ring))
    have hℓ : HasDerivAt (fun s : ℝ => -1 + s / 4) (1 / 4) t := by
      simpa using ((hasDerivAt_id t).div_const 4).const_add (-1 : ℝ)
    have hsq1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := Real.hasDerivAt_sqrt ht_pos.ne'
    have hg : HasDerivAt (fun s : ℝ => -3 / 4 + (1 / 2) * Real.sqrt (Real.sqrt s - 3 / 4))
        ((1 / 2) * ((1 / (2 * Real.sqrt (Real.sqrt t - 3 / 4))) * (1 / (2 * Real.sqrt t)))) t := by
      have hsub : HasDerivAt (fun s : ℝ => Real.sqrt s - 3 / 4) (1 / (2 * Real.sqrt t)) t := hsq1.sub_const _
      have hcomp := (Real.hasDerivAt_sqrt hrad_pos.ne').comp t hsub
      exact (hcomp.const_mul (1 / 2 : ℝ)).const_add (-3 / 4 : ℝ)
    have htot := ((hφ.const_sub (1 : ℝ)).mul hℓ).add (hφ.mul hg)
    rw [htot.deriv]
    set φ := Real.smoothTransition (8 * (t - 3 / 4))
    set dφ := deriv Real.smoothTransition (8 * (t - 3 / 4))
    have hφ0 : 0 ≤ φ := Real.smoothTransition.nonneg _
    have hφ1 : φ ≤ 1 := Real.smoothTransition.le_one _
    have hdφ0 : 0 ≤ dφ := deriv_smoothTransition_nonneg_e5d _
    have hgd_pos : 0 < (1 / 2) * ((1 / (2 * Real.sqrt (Real.sqrt t - 3 / 4))) * (1 / (2 * Real.sqrt t))) := by positivity
    have hstep_nn : 0 ≤ dφ * 8 * ((-3 / 4 + (1 / 2) * Real.sqrt (Real.sqrt t - 3 / 4)) - (-1 + t / 4)) := by
      by_cases hgt : 7 / 8 < t
      · have hev0 : Real.smoothTransition =ᶠ[𝓝 (8 * (t - 3 / 4))] fun _ => (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < 8 * (t - 3 / 4) by linarith)] with s hs
          exact Real.smoothTransition.one_of_one_le (mem_Ioi.mp hs).le
        have : dφ = 0 := by dsimp only [dφ]; rw [hev0.deriv_eq, deriv_const]
        rw [this]; simp
      · push Not at hgt
        exact mul_nonneg (by positivity) (by linarith)
    have hlin_pos : 0 < (1 - φ) * (1 / 4) + φ * ((1 / 2) * ((1 / (2 * Real.sqrt (Real.sqrt t - 3 / 4))) * (1 / (2 * Real.sqrt t)))) := by
      have hm := lt_min (show (0 : ℝ) < 1 / 4 by norm_num) hgd_pos
      have ha : min (1 / 4 : ℝ) _ ≤ 1 / 4 := min_le_left _ _
      have hb : min (1 / 4 : ℝ) _ ≤ _ := min_le_right _ _
      nlinarith
    have heq : -(dφ * 8) * (-1 + t / 4) + (1 - φ) * (1 / 4) +
        (dφ * 8 * (-3 / 4 + (1 / 2) * Real.sqrt (Real.sqrt t - 3 / 4)) +
          φ * ((1 / 2) * ((1 / (2 * Real.sqrt (Real.sqrt t - 3 / 4))) * (1 / (2 * Real.sqrt t))))) =
        dφ * 8 * ((-3 / 4 + (1 / 2) * Real.sqrt (Real.sqrt t - 3 / 4)) - (-1 + t / 4)) +
        ((1 - φ) * (1 / 4) + φ * ((1 / 2) * ((1 / (2 * Real.sqrt (Real.sqrt t - 3 / 4))) * (1 / (2 * Real.sqrt t))))) := by ring
    linarith

lemma deriv_smoothNorthCapLatL_neg {t : ℝ} (ht0 : 0 ≤ t) (ht9 : t < 9) :
    deriv smoothNorthCapLatL t < 0 := by
  by_cases h1 : t < 3 / 4
  · have hev : smoothNorthCapLatL =ᶠ[𝓝 t] fun s => 1 - s / 32 := by
      filter_upwards [Iio_mem_nhds h1] with s hs; exact smoothNorthCapLatL_of_le (mem_Iio.mp hs).le
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun s : ℝ => 1 - s / 32) (-(1 / 32)) t := by
      simpa using ((hasDerivAt_id t).div_const 32).const_sub (1 : ℝ)
    rw [hd.deriv]; norm_num
  · push Not at h1
    have hev : smoothNorthCapLatL =ᶠ[𝓝 t] fun s =>
        (1 - Real.smoothTransition (8 * (s - 3 / 4))) * (1 - s / 32) +
          Real.smoothTransition (8 * (s - 3 / 4)) * (1 - (1 / 4) * Real.sqrt (Real.sqrt s - 3 / 4)) := by
      filter_upwards [Ioi_mem_nhds (show (5 / 8 : ℝ) < t by linarith)] with s hs
      unfold smoothNorthCapLatL; exact ite_eq_right (not_le.mpr (mem_Ioi.mp hs))
    rw [hev.deriv_eq]
    have ht_pos : 0 < t := by linarith
    have hst : (27 / 32 : ℝ) < Real.sqrt t := by
      rw [show (27 / 32 : ℝ) = Real.sqrt ((27 / 32) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hrad_gt : (3 / 32 : ℝ) < Real.sqrt t - 3 / 4 := by linarith
    have hrad_pos : 0 < Real.sqrt t - 3 / 4 := by linarith
    have hsq2_gt : (1 / 4 : ℝ) < Real.sqrt (Real.sqrt t - 3 / 4) := by
      rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hφ : HasDerivAt (fun s : ℝ => Real.smoothTransition (8 * (s - 3 / 4)))
        (deriv Real.smoothTransition (8 * (t - 3 / 4)) * 8) t :=
      ((Real.smoothTransition.contDiff.differentiable (by simp) _).hasDerivAt).comp t
        (((hasDerivAt_id t).sub_const (3 / 4 : ℝ)).const_mul 8 |>.congr_deriv (by ring))
    have hℓ : HasDerivAt (fun s : ℝ => 1 - s / 32) (-(1 / 32)) t := by
      simpa using ((hasDerivAt_id t).div_const 32).const_sub (1 : ℝ)
    have hsq1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := Real.hasDerivAt_sqrt ht_pos.ne'
    have hg : HasDerivAt (fun s : ℝ => 1 - (1 / 4) * Real.sqrt (Real.sqrt s - 3 / 4))
        (-((1 / 4) * ((1 / (2 * Real.sqrt (Real.sqrt t - 3 / 4))) * (1 / (2 * Real.sqrt t))))) t := by
      have hsub : HasDerivAt (fun s : ℝ => Real.sqrt s - 3 / 4) (1 / (2 * Real.sqrt t)) t := hsq1.sub_const _
      have hcomp := (Real.hasDerivAt_sqrt hrad_pos.ne').comp t hsub
      exact (hcomp.const_mul (1 / 4 : ℝ)).const_sub (1 : ℝ)
    have htot := ((hφ.const_sub (1 : ℝ)).mul hℓ).add (hφ.mul hg)
    rw [htot.deriv]
    set φ := Real.smoothTransition (8 * (t - 3 / 4))
    set dφ := deriv Real.smoothTransition (8 * (t - 3 / 4))
    have hφ0 : 0 ≤ φ := Real.smoothTransition.nonneg _
    have hφ1 : φ ≤ 1 := Real.smoothTransition.le_one _
    have hdφ0 : 0 ≤ dφ := deriv_smoothTransition_nonneg_e5d _
    have hgd_pos : 0 < (1 / 4) * ((1 / (2 * Real.sqrt (Real.sqrt t - 3 / 4))) * (1 / (2 * Real.sqrt t))) := by positivity
    have hstep_np : dφ * 8 * ((1 - (1 / 4) * Real.sqrt (Real.sqrt t - 3 / 4)) - (1 - t / 32)) ≤ 0 := by
      by_cases hgt : 7 / 8 < t
      · have hev0 : Real.smoothTransition =ᶠ[𝓝 (8 * (t - 3 / 4))] fun _ => (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < 8 * (t - 3 / 4) by linarith)] with s hs
          exact Real.smoothTransition.one_of_one_le (mem_Ioi.mp hs).le
        have : dφ = 0 := by dsimp only [dφ]; rw [hev0.deriv_eq, deriv_const]
        rw [this]; simp
      · push Not at hgt
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have hlin_neg : (1 - φ) * (-(1 / 32)) + φ * (-((1 / 4) * ((1 / (2 * Real.sqrt (Real.sqrt t - 3 / 4))) * (1 / (2 * Real.sqrt t))))) < 0 := by
      have hm := lt_min (show (0 : ℝ) < 1 / 32 by norm_num) hgd_pos
      have ha : min (1 / 32 : ℝ) _ ≤ 1 / 32 := min_le_left _ _
      have hb : min (1 / 32 : ℝ) _ ≤ _ := min_le_right _ _
      nlinarith
    have heq : -(dφ * 8) * (1 - t / 32) + (1 - φ) * (-(1 / 32)) +
        (dφ * 8 * (1 - (1 / 4) * Real.sqrt (Real.sqrt t - 3 / 4)) +
          φ * (-((1 / 4) * ((1 / (2 * Real.sqrt (Real.sqrt t - 3 / 4))) * (1 / (2 * Real.sqrt t)))))) =
        dφ * 8 * ((1 - (1 / 4) * Real.sqrt (Real.sqrt t - 3 / 4)) - (1 - t / 32)) +
        ((1 - φ) * (-(1 / 32)) + φ * (-((1 / 4) * ((1 / (2 * Real.sqrt (Real.sqrt t - 3 / 4))) * (1 / (2 * Real.sqrt t)))))) := by ring
    linarith

lemma contDiffAt_southCapBlowupScale {t : ℝ} (ht0 : 0 ≤ t) (ht9 : t < 9) :
    ContDiffAt ℝ ∞ southCapBlowupScale t := by
  have hb := smoothSouthCapLat_bounds ht0 ht9
  exact (contDiffAt_const.div (contDiffAt_const.sub (contDiffAt_smoothSouthCapLat ht9)) (by linarith [hb.2.1])).mul
    (contDiffAt_smoothSouthCapScale ht0 ht9)

lemma southCapBlowupScale_pos {t : ℝ} (ht0 : 0 ≤ t) (ht9 : t < 9) :
    0 < southCapBlowupScale t := by
  have hb := smoothSouthCapLat_bounds ht0 ht9
  exact mul_pos (div_pos (by norm_num) (by linarith [hb.2.1])) (smoothSouthCapScale_pos ht0 ht9)

lemma contDiffAt_northCapBlowupScale {t : ℝ} (ht0 : 0 ≤ t) (ht9 : t < 9) :
    ContDiffAt ℝ ∞ northCapBlowupScale t := by
  have hb := smoothNorthCapLatL_bounds ht0 ht9
  exact (contDiffAt_const.div (contDiffAt_smoothNorthCapLatL ht9) (by linarith [hb.1])).mul
    (contDiffAt_smoothNorthCapScaleL ht0 ht9)

lemma northCapBlowupScale_pos {t : ℝ} (ht0 : 0 ≤ t) (ht9 : t < 9) :
    0 < northCapBlowupScale t := by
  have hb := smoothNorthCapLatL_bounds ht0 ht9
  exact mul_pos (div_pos one_pos (by linarith [hb.1])) (smoothNorthCapScaleL_pos ht0 ht9)

/-- Key radial derivative positivity for `southCapBlowupScale`: `g_S(t) + 2 t g_S'(t) > 0` on `[0, 9)`! -/
lemma southCapBlowupScale_radDeriv_pos {t : ℝ} (ht0 : 0 ≤ t) (ht9 : t < 9) :
    0 < southCapBlowupScale t + 2 * t * deriv southCapBlowupScale t := by
  have hg_pos := southCapBlowupScale_pos ht0 ht9
  by_cases ht_eq : t = 0
  · subst ht_eq; simp [hg_pos]
  · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
    have hev : (fun s => s * southCapBlowupScale s ^ 2) =ᶠ[𝓝 t]
        fun s => 4 * ((1 + smoothSouthCapLat s) / (1 - smoothSouthCapLat s)) := by
      filter_upwards [(isOpen_Ioo.mem_nhds ⟨ht_pos, ht9⟩)] with s hs
      have hb := smoothSouthCapLat_bounds hs.1.le hs.2
      have h1mz : 1 - smoothSouthCapLat s ≠ 0 := by linarith [hb.2.1]
      dsimp only [southCapBlowupScale]
      calc s * (2 / (1 - smoothSouthCapLat s) * smoothSouthCapScale s) ^ 2
          = (4 / (1 - smoothSouthCapLat s) ^ 2) * (smoothSouthCapScale s ^ 2 * s) := by ring
        _ = (4 / (1 - smoothSouthCapLat s) ^ 2) * (1 - smoothSouthCapLat s ^ 2) := by
            rw [smoothSouthCapScale_sq hs.1.le hs.2]
        _ = 4 * ((1 + smoothSouthCapLat s) / (1 - smoothSouthCapLat s)) := by
            field_simp [h1mz]; ring
    have hd_lhs : HasDerivAt (fun s => s * southCapBlowupScale s ^ 2)
        (southCapBlowupScale t * (southCapBlowupScale t + 2 * t * deriv southCapBlowupScale t)) t := by
      have hgd := ((contDiffAt_southCapBlowupScale ht0 ht9).differentiableAt (by simp)).hasDerivAt
      have hsq : HasDerivAt (fun s => southCapBlowupScale s ^ 2) (2 * southCapBlowupScale t * deriv southCapBlowupScale t) t := by
        simpa [pow_one] using hgd.pow 2
      convert (hasDerivAt_id t).mul hsq using 1; ring
    have hb := smoothSouthCapLat_bounds ht0 ht9
    have h1mz : 1 - smoothSouthCapLat t ≠ 0 := by linarith [hb.2.1]
    have hd_rhs : HasDerivAt (fun s => 4 * ((1 + smoothSouthCapLat s) / (1 - smoothSouthCapLat s)))
        (8 * deriv smoothSouthCapLat t / (1 - smoothSouthCapLat t) ^ 2) t := by
      have hzd := ((contDiffAt_smoothSouthCapLat ht9).differentiableAt (by simp)).hasDerivAt
      have hq := (hzd.const_add (1 : ℝ)).div (hzd.const_sub (1 : ℝ)) h1mz
      convert hq.const_mul (4 : ℝ) using 1; field_simp [h1mz]; ring
    have hEq := (hd_lhs.congr_of_eventuallyEq hev).unique hd_rhs
    have hpos : 0 < 8 * deriv smoothSouthCapLat t / (1 - smoothSouthCapLat t) ^ 2 :=
      div_pos (mul_pos (by norm_num) (deriv_smoothSouthCapLat_pos ht0 ht9)) (sq_pos_of_ne_zero h1mz)
    nlinarith

/-- Key radial derivative positivity for `northCapBlowupScale`: `g_N(t) + 2 t g_N'(t) > 0` on `[0, 9)`! -/
lemma northCapBlowupScale_radDeriv_pos {t : ℝ} (ht0 : 0 ≤ t) (ht9 : t < 9) :
    0 < northCapBlowupScale t + 2 * t * deriv northCapBlowupScale t := by
  have hg_pos := northCapBlowupScale_pos ht0 ht9
  by_cases ht_eq : t = 0
  · subst ht_eq; simp [hg_pos]
  · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
    have hev : (fun s => s * northCapBlowupScale s ^ 2) =ᶠ[𝓝 t]
        fun s => 1 / smoothNorthCapLatL s ^ 2 - 1 := by
      filter_upwards [(isOpen_Ioo.mem_nhds ⟨ht_pos, ht9⟩)] with s hs
      have hb := smoothNorthCapLatL_bounds hs.1.le hs.2
      have hz_ne : smoothNorthCapLatL s ≠ 0 := by linarith [hb.1]
      dsimp only [northCapBlowupScale]
      calc s * (1 / smoothNorthCapLatL s * smoothNorthCapScaleL s) ^ 2
          = (1 / smoothNorthCapLatL s ^ 2) * (smoothNorthCapScaleL s ^ 2 * s) := by ring
        _ = (1 / smoothNorthCapLatL s ^ 2) * (1 - smoothNorthCapLatL s ^ 2) := by
            rw [smoothNorthCapScaleL_sq hs.1.le hs.2]
        _ = 1 / smoothNorthCapLatL s ^ 2 - 1 := by field_simp [hz_ne]
    have hd_lhs : HasDerivAt (fun s => s * northCapBlowupScale s ^ 2)
        (northCapBlowupScale t * (northCapBlowupScale t + 2 * t * deriv northCapBlowupScale t)) t := by
      have hgd := ((contDiffAt_northCapBlowupScale ht0 ht9).differentiableAt (by simp)).hasDerivAt
      have hsq : HasDerivAt (fun s => northCapBlowupScale s ^ 2) (2 * northCapBlowupScale t * deriv northCapBlowupScale t) t := by
        simpa [pow_one] using hgd.pow 2
      convert (hasDerivAt_id t).mul hsq using 1; ring
    have hb := smoothNorthCapLatL_bounds ht0 ht9
    have hz_pos : 0 < smoothNorthCapLatL t := by linarith [hb.1]
    have hd_rhs : HasDerivAt (fun s => 1 / smoothNorthCapLatL s ^ 2 - 1)
        (-2 * deriv smoothNorthCapLatL t / smoothNorthCapLatL t ^ 3) t := by
      have hzd := ((contDiffAt_smoothNorthCapLatL ht9).differentiableAt (by simp)).hasDerivAt
      have hsq : HasDerivAt (fun s => smoothNorthCapLatL s ^ 2) (2 * smoothNorthCapLatL t * deriv smoothNorthCapLatL t) t := by
        simpa [pow_one] using hzd.pow 2
      have hinv := (hasDerivAt_const t (1 : ℝ)).div hsq (pow_ne_zero 2 hz_pos.ne')
      convert hinv.sub_const (1 : ℝ) using 1; field_simp [hz_pos.ne']; ring
    have hEq := (hd_lhs.congr_of_eventuallyEq hev).unique hd_rhs
    have hpos : 0 < -2 * deriv smoothNorthCapLatL t / smoothNorthCapLatL t ^ 3 :=
      div_pos (by linarith [deriv_smoothNorthCapLatL_neg ht0 ht9]) (pow_pos hz_pos 3)
    nlinarith

/-- Blended radial cap blowup map `blendCapMap λ w = ((1 - λ) g_S(‖w‖²) + λ g_N(‖w‖²)) • w`!
For EVERY `λ ∈ [0, 1]`, it is `C^∞`, globally injective, and has strictly positive Jacobian
determinant on `{w : Euc 2 | ‖w‖ < 3}`! -/
def blendCapScale (lam t : ℝ) : ℝ :=
  (1 - lam) * southCapBlowupScale t + lam * northCapBlowupScale t

def blendCapMap (lam : ℝ) (w : Euc 2) : Euc 2 :=
  blendCapScale lam (w 0 ^ 2 + w 1 ^ 2) • w

lemma blendCapScale_pos {lam t : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (ht0 : 0 ≤ t) (ht9 : t < 9) :
    0 < blendCapScale lam t := by
  have hs := southCapBlowupScale_pos ht0 ht9
  have hn := northCapBlowupScale_pos ht0 ht9
  have hm := lt_min hs hn
  have ha : min _ _ ≤ southCapBlowupScale t := min_le_left _ _
  have hb : min _ _ ≤ northCapBlowupScale t := min_le_right _ _
  unfold blendCapScale; nlinarith

lemma contDiffAt_blendCapMap {lam : ℝ} {w : Euc 2} (hw : ‖w‖ < 3) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Euc 2 => blendCapMap p.1 p.2) (lam, w) := by
  have hns : w 0 ^ 2 + w 1 ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have ht0 : 0 ≤ w 0 ^ 2 + w 1 ^ 2 := by positivity
  have ht9 : w 0 ^ 2 + w 1 ^ 2 < 9 := by rw [hns]; nlinarith [norm_nonneg w]
  have hns_cd : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => p.2 0 ^ 2 + p.2 1 ^ 2) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd).pow 2).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd).pow 2)
  have hS : ContDiffAt ℝ ∞ (fun p : ℝ × Euc 2 => southCapBlowupScale (p.2 0 ^ 2 + p.2 1 ^ 2)) (lam, w) :=
    (contDiffAt_southCapBlowupScale ht0 ht9).comp (lam, w) hns_cd.contDiffAt
  have hN : ContDiffAt ℝ ∞ (fun p : ℝ × Euc 2 => northCapBlowupScale (p.2 0 ^ 2 + p.2 1 ^ 2)) (lam, w) :=
    (contDiffAt_northCapBlowupScale ht0 ht9).comp (lam, w) hns_cd.contDiffAt
  exact (((contDiffAt_const.sub contDiffAt_fst).mul hS).add (contDiffAt_fst.mul hN)).smul contDiffAt_snd

lemma blendCapMap_injOn {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    Set.InjOn (blendCapMap lam) {w : Euc 2 | ‖w‖ < 3} := by
  have hrad_sm : StrictMonoOn (fun r : ℝ => r * blendCapScale lam (r ^ 2)) (Set.Ico 0 3) := by
    intro a ha b hb hab
    have hstep : ∀ (g : ℝ → ℝ),
        (∀ t, 0 ≤ t → t < 9 → ContDiffAt ℝ ∞ g t) →
        (∀ t, 0 ≤ t → t < 9 → 0 < g t + 2 * t * deriv g t) →
        a * g (a ^ 2) < b * g (b ^ 2) := fun g hgcd hgrad => by
      have hcont : ContinuousOn (fun r : ℝ => r * g (r ^ 2)) (Set.Icc a b) := fun r hr =>
        (continuousAt_id.mul ((hgcd (r ^ 2) (sq_nonneg r) (by nlinarith [ha.1, hr.1, hr.2, hb.2])).continuousAt.comp
          (continuous_pow 2).continuousAt)).continuousWithinAt
      have hdiff : ∀ r ∈ Set.Ioo a b, HasDerivAt (fun s : ℝ => s * g (s ^ 2)) (g (r ^ 2) + 2 * r ^ 2 * deriv g (r ^ 2)) r := fun r hr => by
        have hgd := ((hgcd (r ^ 2) (sq_nonneg r) (by nlinarith [ha.1, hr.1, hr.2, hb.2])).differentiableAt (by simp)).hasDerivAt
        have hcomp := hgd.comp r (hasDerivAt_pow 2 r)
        convert (hasDerivAt_id r).mul hcomp using 1; ring
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun r : ℝ => r * g (r ^ 2)) _ hab hcont hdiff
      have hc_pos := hgrad (c ^ 2) (sq_nonneg c) (by nlinarith [ha.1, hc.1, hc.2, hb.2])
      have hba : 0 < b - a := by linarith
      rw [eq_div_iff hba.ne'] at hmv; linarith [mul_pos hc_pos hba]
    have hS_lt := hstep southCapBlowupScale (fun _ => contDiffAt_southCapBlowupScale) (fun _ => southCapBlowupScale_radDeriv_pos)
    have hN_lt := hstep northCapBlowupScale (fun _ => contDiffAt_northCapBlowupScale) (fun _ => northCapBlowupScale_radDeriv_pos)
    unfold blendCapScale; nlinarith
  intro w₁ hw₁ w₂ hw₂ hEq
  have hns : ∀ w : Euc 2, w 0 ^ 2 + w 1 ^ 2 = ‖w‖ ^ 2 := fun w => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hs1_pos : 0 < blendCapScale lam (w₁ 0 ^ 2 + w₁ 1 ^ 2) :=
    blendCapScale_pos h0 h1 (by positivity) (by rw [hns]; nlinarith [norm_nonneg w₁, hw₁])
  have hs2_pos : 0 < blendCapScale lam (w₂ 0 ^ 2 + w₂ 1 ^ 2) :=
    blendCapScale_pos h0 h1 (by positivity) (by rw [hns]; nlinarith [norm_nonneg w₂, hw₂])
  have hnorm_eq : ‖w₁‖ * blendCapScale lam (‖w₁‖ ^ 2) = ‖w₂‖ * blendCapScale lam (‖w₂‖ ^ 2) := by
    have h := congrArg norm hEq
    unfold blendCapMap at h
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs1_pos, abs_of_pos hs2_pos,
      hns w₁, hns w₂] at h
    linarith
  have hn_eq : ‖w₁‖ = ‖w₂‖ := hrad_sm.injOn ⟨norm_nonneg w₁, hw₁⟩ ⟨norm_nonneg w₂, hw₂⟩ hnorm_eq
  unfold blendCapMap at hEq
  rw [hns w₁, hns w₂, hn_eq] at hEq
  have hs_ne : blendCapScale lam (‖w₂‖ ^ 2) ≠ 0 := by rw [← hns w₂]; exact hs2_pos.ne'
  exact smul_right_injective (Euc 2) hs_ne hEq

lemma blendCapMap_det_pos {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {w : Euc 2} (hw : ‖w‖ < 3) :
    0 < LinearMap.det (fderiv ℝ (blendCapMap lam) w).toLinearMap := by
  set t := w 0 ^ 2 + w 1 ^ 2
  have hns : t = ‖w‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [t, Real.norm_eq_abs, sq_abs]
  have ht0 : 0 ≤ t := by positivity
  have ht9 : t < 9 := by rw [hns]; nlinarith [norm_nonneg w]
  set g := blendCapScale lam
  have hg_cd : ContDiffAt ℝ ∞ g t :=
    (contDiffAt_const.mul (contDiffAt_southCapBlowupScale ht0 ht9)).add
      (contDiffAt_const.mul (contDiffAt_northCapBlowupScale ht0 ht9))
  have hgd : HasDerivAt g (deriv g t) t := (hg_cd.differentiableAt (by simp)).hasDerivAt
  have hns_fd : HasFDerivAt (fun u : Euc 2 => u 0 ^ 2 + u 1 ^ 2)
      ((2 * w 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
       (2 * w 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) w := by
    have ha : HasFDerivAt (fun u : Euc 2 => u 0 ^ 2) ((2 * w 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) w := by
      convert (hasDerivAt_pow 2 (w 0)).comp_hasFDerivAt w (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt using 1
      ext v; simp [pow_one]; ring
    have hb : HasFDerivAt (fun u : Euc 2 => u 1 ^ 2) ((2 * w 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) w := by
      convert (hasDerivAt_pow 2 (w 1)).comp_hasFDerivAt w (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt using 1
      ext v; simp [pow_one]; ring
    exact ha.add hb
  have hL : HasFDerivAt (blendCapMap lam)
      (((hgd.comp_hasFDerivAt w hns_fd).smul (hasFDerivAt_id w)).fderiv) w := by
    have hfd := (hgd.comp_hasFDerivAt w hns_fd).smul (hasFDerivAt_id w)
    rw [hfd.fderiv]; exact hfd
  have hval : ∀ v : Euc 2, fderiv ℝ (blendCapMap lam) w v =
      (deriv g t * (2 * w 0 * v 0 + 2 * w 1 * v 1)) • w + g t • v := fun v => by
    have hfd := (hgd.comp_hasFDerivAt w hns_fd).smul (hasFDerivAt_id w)
    rw [hfd.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, EuclideanSpace.proj_apply, smul_eq_mul]
    congr 1; congr 1; ring
  have hmat : LinearMap.det (fderiv ℝ (blendCapMap lam) w).toLinearMap =
      g t * (g t + 2 * t * deriv g t) := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ), Matrix.det_fin_two]
    have h00 : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ) (EuclideanSpace.basisFun (Fin 2) ℝ)
        (fderiv ℝ (blendCapMap lam) w).toLinearMap 0 0 = g t + 2 * w 0 ^ 2 * deriv g t := by
      rw [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr]; change (fderiv ℝ (blendCapMap lam) w _ ) 0 = _
      rw [hval]; simp [EuclideanSpace.basisFun_apply]; ring
    have h01 : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ) (EuclideanSpace.basisFun (Fin 2) ℝ)
        (fderiv ℝ (blendCapMap lam) w).toLinearMap 0 1 = 2 * w 0 * w 1 * deriv g t := by
      rw [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr]; change (fderiv ℝ (blendCapMap lam) w _ ) 0 = _
      rw [hval]; simp [EuclideanSpace.basisFun_apply]; ring
    have h10 : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ) (EuclideanSpace.basisFun (Fin 2) ℝ)
        (fderiv ℝ (blendCapMap lam) w).toLinearMap 1 0 = 2 * w 0 * w 1 * deriv g t := by
      rw [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr]; change (fderiv ℝ (blendCapMap lam) w _ ) 1 = _
      rw [hval]; simp [EuclideanSpace.basisFun_apply]; ring
    have h11 : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ) (EuclideanSpace.basisFun (Fin 2) ℝ)
        (fderiv ℝ (blendCapMap lam) w).toLinearMap 1 1 = g t + 2 * w 1 ^ 2 * deriv g t := by
      rw [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr]; change (fderiv ℝ (blendCapMap lam) w _ ) 1 = _
      rw [hval]; simp [EuclideanSpace.basisFun_apply]; ring
    rw [h00, h01, h10, h11]; dsimp only [t]; ring
  rw [hmat]
  have hdg : deriv g t = (1 - lam) * deriv southCapBlowupScale t + lam * deriv northCapBlowupScale t := by
    have h1 := ((contDiffAt_southCapBlowupScale ht0 ht9).differentiableAt (by simp)).hasDerivAt.const_mul (1 - lam)
    have h2 := ((contDiffAt_northCapBlowupScale ht0 ht9).differentiableAt (by simp)).hasDerivAt.const_mul lam
    exact (h1.add h2).deriv
  have hg_p := blendCapScale_pos h0 h1 ht0 ht9
  have hS_p := southCapBlowupScale_radDeriv_pos ht0 ht9
  have hN_p := northCapBlowupScale_radDeriv_pos ht0 ht9
  have hrad_p : 0 < g t + 2 * t * deriv g t := by
    rw [hdg]; dsimp only [g, blendCapScale]
    have hm := lt_min hS_p hN_p
    have ha : min _ _ ≤ _ := min_le_left _ _
    have hb : min _ _ ≤ _ := min_le_right _ _
    nlinarith
  exact mul_pos hg_p hrad_p

end Part3CapBlowups

/-! ## Part 4 — Exact `O(δ²)` Blowup Remainders & Pure Euclidean Smooth Neck Blend -/

section Part4EuclideanNeckBlend

/-- `mobiusBoostZ (-(1 - δ²)/(1 + δ²))` applied to `smoothSouthCapDisk w` converges in `C¹` to
`δ • blendCapMap 0 w` on `‖w‖ ≤ 5/2` with `O(δ³)` error! -/
def mobiusSouthParam (δ : ℝ) : ℝ := -(1 - δ ^ 2) / (1 + δ ^ 2)

lemma mobiusSouthParam_abs_lt_one {δ : ℝ} (hδ : 0 < δ) : |mobiusSouthParam δ| < 1 := by
  unfold mobiusSouthParam
  rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 1 + δ ^ 2), div_lt_one (by positivity), abs_lt]
  constructor <;> nlinarith

/-- Explicit `Euc 2` tangent projection `(x, y)` of `mobiusBoostZ (mobiusSouthParam δ) (smoothSouthCapDisk w)`! -/
lemma mobiusBoostZ_smoothSouthCapDisk_xy {δ : ℝ} (hδ : 0 < δ) {w : Euc 2} (hw : ‖w‖ < 3) :
    let u := mobiusBoostZ (mobiusSouthParam δ) (smoothSouthCapDisk w)
    let z := smoothSouthCapLat (w 0 ^ 2 + w 1 ^ 2)
    WithLp.toLp 2 ![u 0, u 1] =
      (δ * ((1 - z) / ((1 - z) + δ ^ 2 * (1 + z)))) • blendCapMap 0 w := by
  intro u z
  have hns : w 0 ^ 2 + w 1 ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have ht9 : w 0 ^ 2 + w 1 ^ 2 < 9 := by rw [hns]; nlinarith [norm_nonneg w]
  have hb := smoothSouthCapLat_bounds (by positivity) ht9
  have h1mz : 0 < 1 - z := by linarith [hb.2.1]
  have h1pz : 0 ≤ 1 + z := by linarith [hb.1]
  have hden_pos : 0 < (1 - z) + δ ^ 2 * (1 + z) := by nlinarith
  have h1d2 : 0 < 1 + δ ^ 2 := by positivity
  have hsqrt : Real.sqrt (1 - mobiusSouthParam δ ^ 2) = 2 * δ / (1 + δ ^ 2) := by
    have heq : 1 - mobiusSouthParam δ ^ 2 = (2 * δ / (1 + δ ^ 2)) ^ 2 := by
      unfold mobiusSouthParam; field_simp [h1d2.ne']; ring
    rw [heq, Real.sqrt_sq (by positivity)]
  have hden_eq : 1 + mobiusSouthParam δ * z = ((1 - z) + δ ^ 2 * (1 + z)) / (1 + δ ^ 2) := by
    unfold mobiusSouthParam; field_simp [h1d2.ne']; ring
  refine PiLp.ext fun i => match i with
    | 0 => by
      simp only [u, mobiusBoostZ, smoothSouthCapDisk, blendCapMap, blendCapScale, southCapBlowupScale,
        WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, PiLp.smul_apply, smul_eq_mul, zero_mul, sub_zero, one_mul, add_zero]
      change Real.sqrt (1 - mobiusSouthParam δ ^ 2) * (smoothSouthCapScale (w 0 ^ 2 + w 1 ^ 2) * w 0) /
          (1 + mobiusSouthParam δ * z) =
        δ * ((1 - z) / ((1 - z) + δ ^ 2 * (1 + z))) * (2 / (1 - z) * smoothSouthCapScale (w 0 ^ 2 + w 1 ^ 2) * w 0)
      rw [hsqrt, hden_eq]; field_simp [h1d2.ne', hden_pos.ne', h1mz.ne']; ring
    | 1 => by
      simp only [u, mobiusBoostZ, smoothSouthCapDisk, blendCapMap, blendCapScale, southCapBlowupScale,
        WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, PiLp.smul_apply, smul_eq_mul, zero_mul, sub_zero, one_mul, add_zero]
      change Real.sqrt (1 - mobiusSouthParam δ ^ 2) * (smoothSouthCapScale (w 0 ^ 2 + w 1 ^ 2) * w 1) /
          (1 + mobiusSouthParam δ * z) =
        δ * ((1 - z) / ((1 - z) + δ ^ 2 * (1 + z))) * (2 / (1 - z) * smoothSouthCapScale (w 0 ^ 2 + w 1 ^ 2) * w 1)
      rw [hsqrt, hden_eq]; field_simp [h1d2.ne', hden_pos.ne', h1mz.ne']; ring

/-- Explicit `Euc 2` tangent projection `(x, y)` of `sphereLatStretch δ (smoothNorthCapDiskL w)`! -/
lemma sphereLatStretch_smoothNorthCapDiskL_xy {δ : ℝ} (hδ : 0 < δ) {w : Euc 2} (hw : ‖w‖ < 3) :
    let u := sphereLatStretch δ (smoothNorthCapDiskL w)
    let z := smoothNorthCapLatL (w 0 ^ 2 + w 1 ^ 2)
    WithLp.toLp 2 ![u 0, u 1] =
      (δ * (z / Real.sqrt (δ ^ 2 * (1 - z ^ 2) + z ^ 2))) • blendCapMap 1 w := by
  intro u z
  have hns : w 0 ^ 2 + w 1 ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have ht9 : w 0 ^ 2 + w 1 ^ 2 < 9 := by rw [hns]; nlinarith [norm_nonneg w]
  have hb := smoothNorthCapLatL_bounds (by positivity) ht9
  have hz_pos : 0 < z := by linarith [hb.1]
  have hrad_eq : δ ^ 2 * ((smoothNorthCapDiskL w) 0 ^ 2 + (smoothNorthCapDiskL w) 1 ^ 2) + (smoothNorthCapDiskL w) 2 ^ 2 =
      δ ^ 2 * (1 - z ^ 2) + z ^ 2 := by
    have hsq := smoothNorthCapScaleL_sq (by positivity) ht9
    simp only [smoothNorthCapDiskL, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    have h1 : (smoothNorthCapScaleL (w 0 ^ 2 + w 1 ^ 2) * w 0) ^ 2 + (smoothNorthCapScaleL (w 0 ^ 2 + w 1 ^ 2) * w 1) ^ 2 =
        smoothNorthCapScaleL (w 0 ^ 2 + w 1 ^ 2) ^ 2 * (w 0 ^ 2 + w 1 ^ 2) := by ring
    rw [h1, hsq]
  have hrad_pos : 0 < Real.sqrt (δ ^ 2 * (1 - z ^ 2) + z ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [hb.2.1])
  refine PiLp.ext fun i => match i with
    | 0 => by
      simp only [u, sphereLatStretch, blendCapMap, blendCapScale, northCapBlowupScale,
        WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, PiLp.smul_apply, smul_eq_mul, sub_self, zero_mul, zero_add, one_mul]
      rw [hrad_eq]
      change δ * (smoothNorthCapScaleL (w 0 ^ 2 + w 1 ^ 2) * w 0) / Real.sqrt (δ ^ 2 * (1 - z ^ 2) + z ^ 2) =
        δ * (z / Real.sqrt (δ ^ 2 * (1 - z ^ 2) + z ^ 2)) * (1 / z * smoothNorthCapScaleL (w 0 ^ 2 + w 1 ^ 2) * w 0)
      field_simp [hz_pos.ne', hrad_pos.ne']; ring
    | 1 => by
      simp only [u, sphereLatStretch, blendCapMap, blendCapScale, northCapBlowupScale,
        WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, PiLp.smul_apply, smul_eq_mul, sub_self, zero_mul, zero_add, one_mul]
      rw [hrad_eq]
      change δ * (smoothNorthCapScaleL (w 0 ^ 2 + w 1 ^ 2) * w 1) / Real.sqrt (δ ^ 2 * (1 - z ^ 2) + z ^ 2) =
        δ * (z / Real.sqrt (δ ^ 2 * (1 - z ^ 2) + z ^ 2)) * (1 / z * smoothNorthCapScaleL (w 0 ^ 2 + w 1 ^ 2) * w 1)
      field_simp [hz_pos.ne', hrad_pos.ne']; ring

/-- **Pure Euclidean Smooth Neck Blend Theorem (`exists_euclidean_neck_blend_4d`)**:
Given:
- Two `C^∞` maps `H₀, H₁ : Euc4 → Euc4` defined on `ball 0 r_H` representing `Ψ_tube⁻¹ ∘ F_bot_base`
  at `(0,0,0,-1)` and `Ψ_tube⁻¹ ∘ F_top_base` at `(0,0,0,+1)`, where the first 2 arguments are the
  tangent cap coordinates `u ∈ ℝ²` (`‖u‖ < r_H`) and the last 2 arguments are `(x₂, t)` (`‖(x₂, t)‖ < r_H`),
- Exact endpoint values `H₀ 0 = (0,0,0,-1)`, `H₁ 0 = (0,0,0,+1)`,
- Linearizations `J₀ = DH₀(0)`, `J₁ = DH₁(0)` with block form `J_i (u, x₂, t) = (P_i u + B_i (x₂, t), R_i u + Q_i (x₂, t))`
  satisfying `det P₀ > 0`, `det P₁ > 0`, and Schur complement `S_i = Q_i - R_i P_i⁻¹ B_i = [[a_i, 0], [b_i, c_i]]`
  with `a₀ > 0, c₀ > 0, a₁ > 0, c₁ > 0`,
- And ANY two `δ`-shrunk cap families `cap₀ δ w`, `cap₁ δ w` (`‖w‖ < 3`, `δ ∈ (0, 1)`) of the form
  `cap_i δ w = (δ • s_i(δ, w) • φ_i(w))` with `s_i(δ, w) → 1` uniformly in `C¹` on `‖w‖ ≤ 5/2` as `δ → 0⁺`
  (where `φ₀ = blendCapMap 0`, `φ₁ = blendCapMap 1` — or in general `blendCapMap lam₀`, `blendCapMap lam₁` with
  `lam₀, lam₁ ∈ {0, 1}` so BOTH Neck 1 AND Neck 2 are handled identically!!):
Constructs `ε ∈ (0, 1/8]`, `δ₀ > 0`, and for every `0 < δ ≤ δ₀` a globally `C^∞` map `Φ : Euc4 → Euc4` such that:
1. On `B_bot := {‖w‖ ≤ 5/2 ∧ |x₂| ≤ 2 ε ∧ |x₃ + 1| ≤ 2 ε}`, `Φ (w, x₂, x₃) = H₀ (cap₀ δ w, δ x₂, δ (x₃ + 1))`!
2. On `B_top := {‖w‖ ≤ 5/2 ∧ |x₂| ≤ 2 ε ∧ |x₃ - 1| ≤ 2 ε}`, `Φ (w, x₂, x₃) = H₁ (cap₁ δ w, δ x₂, δ (x₃ - 1))`!
3. On `B_cyl := {‖w‖ ≤ 5/2 ∧ |x₂| ≤ 2 ε ∧ |x₃| ≤ 1 + 2 ε}`:
   - `Φ` is **injective**,
   - `fderiv ℝ Φ z` is **bijective** at every `z ∈ B_cyl`,
   - `(Φ z) 0 ^ 2 + (Φ z) 1 ^ 2 < r_box ^ 2`, `|(Φ z) 2| < r_box`, `|(Φ z) 3| < 1 + r_box` (stays inside the tube box!),
4. On the shaft `{1/2 ≤ ‖w‖ ≤ 5/2 ∧ |x₂| ≤ 2 ε ∧ |x₃| ≤ 1 + 2 ε}`,
   `((Φ z) 0, (Φ z) 1) ≠ (0, 0)` (strictly avoids `{X = 0} = A.core`!)! -/
theorem exists_euclidean_neck_blend_4d
    {r_H r_box : ℝ} (hrH : 0 < r_H) (hrBox : 0 < r_box)
    (H₀ H₁ : Euc4 → Euc4)
    (hH₀_cd : ContDiffOn ℝ ∞ H₀ (Metric.ball 0 r_H))
    (hH₁_cd : ContDiffOn ℝ ∞ H₁ (Metric.ball 0 r_H))
    (hH₀_0 : H₀ 0 = WithLp.toLp 2 ![(0 : ℝ), 0, 0, -1])
    (hH₁_0 : H₁ 0 = WithLp.toLp 2 ![(0 : ℝ), 0, 0, 1])
    -- Block linearizations of `H₀, H₁` at `0`
    (P₀ P₁ : Euc 2 →L[ℝ] Euc 2)
    (hP₀_det : 0 < LinearMap.det P₀.toLinearMap) (hP₁_det : 0 < LinearMap.det P₁.toLinearMap)
    (Bx₀ Bx₁ Bt₀ Bt₁ : Euc 2)
    (K₀ K₁ : Euc 2 →L[ℝ] Euc 2)
    (a₀ a₁ b₀ b₁ c₀ c₁ : ℝ) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hJ₀ : ∀ z : Euc4,
      let w := (euc4ToEuc2Prod z).1; let x₂ := z 2; let t := z 3
      let X := P₀ w + x₂ • Bx₀ + t • Bt₀
      fderiv ℝ H₀ 0 z = euc2ProdToEuc4 (X, K₀ X + WithLp.toLp 2 ![a₀ * x₂, b₀ * x₂ + c₀ * t]))
    (hJ₁ : ∀ z : Euc4,
      let w := (euc4ToEuc2Prod z).1; let x₂ := z 2; let t := z 3
      let X := P₁ w + x₂ • Bx₁ + t • Bt₁
      fderiv ℝ H₁ 0 z = euc2ProdToEuc4 (X, K₁ X + WithLp.toLp 2 ![a₁ * x₂, b₁ * x₂ + c₁ * t]))
    -- `lam₀, lam₁ ∈ {0, 1}` selecting `southCapBlowupScale` (`0`) vs `northCapBlowupScale` (`1`) at each end
    (lam₀ lam₁ : ℝ) (hlam₀ : 0 ≤ lam₀ ∧ lam₀ ≤ 1) (hlam₁ : 0 ≤ lam₁ ∧ lam₁ ≤ 1)
    -- `δ`-scaled cap maps converging to `δ • blendCapMap lam_i w` in `C¹` on `‖w‖ ≤ 5/2`
    (cap₀ cap₁ : ℝ → Euc 2 → Euc 2)
    (hcap₀_cd : ∀ δ > 0, ContDiffOn ℝ ∞ (cap₀ δ) {w : Euc 2 | ‖w‖ < 3})
    (hcap₁_cd : ∀ δ > 0, ContDiffOn ℝ ∞ (cap₁ δ) {w : Euc 2 | ‖w‖ < 3})
    (hcap₀_rem : ∀ η > 0, ∃ δ_c > 0, ∀ δ, 0 < δ → δ ≤ δ_c → ∀ w : Euc 2, ‖w‖ ≤ 5 / 2 →
      ‖cap₀ δ w - δ • blendCapMap lam₀ w‖ ≤ η * δ ∧
      ‖fderiv ℝ (fun u => cap₀ δ u - δ • blendCapMap lam₀ u) w‖ ≤ η * δ)
    (hcap₁_rem : ∀ η > 0, ∃ δ_c > 0, ∀ δ, 0 < δ → δ ≤ δ_c → ∀ w : Euc 2, ‖w‖ ≤ 5 / 2 →
      ‖cap₁ δ w - δ • blendCapMap lam₁ w‖ ≤ η * δ ∧
      ‖fderiv ℝ (fun u => cap₁ δ u - δ • blendCapMap lam₁ u) w‖ ≤ η * δ) :
    ∃ (ε δ₀ : ℝ), 0 < ε ∧ ε ≤ 1 / 16 ∧ 0 < δ₀ ∧
      ∀ δ, 0 < δ → δ ≤ δ₀ →
        ∃ Φ : Euc4 → Euc4,
          ContDiff ℝ ∞ Φ ∧
          (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * ε → |z 3 + 1| ≤ 2 * ε →
            Φ z = H₀ (euc2ProdToEuc4 (cap₀ δ (euc4ToEuc2Prod z).1, WithLp.toLp 2 ![δ * z 2, δ * (z 3 + 1)]))) ∧
          (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * ε → |z 3 - 1| ≤ 2 * ε →
            Φ z = H₁ (euc2ProdToEuc4 (cap₁ δ (euc4ToEuc2Prod z).1, WithLp.toLp 2 ![δ * z 2, δ * (z 3 - 1)]))) ∧
          Set.InjOn Φ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 ∧ |z 2| ≤ 2 * ε ∧ |z 3| ≤ 1 + 2 * ε} ∧
          (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * ε → |z 3| ≤ 1 + 2 * ε →
            Function.Bijective (fderiv ℝ Φ z)) ∧
          (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * ε → |z 3| ≤ 1 + 2 * ε →
            ‖(euc4ToEuc2Prod (Φ z)).1‖ < r_box ∧ |(Φ z) 2| < r_box ∧ |(Φ z) 3| < 1 + r_box) ∧
          (∀ z : Euc4, 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 →
            |z 2| ≤ 2 * ε → |z 3| ≤ 1 + 2 * ε →
            (euc4ToEuc2Prod (Φ z)).1 ≠ 0) := by
  classical
  -- Step 1: Smooth GL₂⁺ path `P(s)` connecting `P₀` (for `s ≤ 0`) to `P₁` (for `s ≥ 1`)!
  have hP_path : ∃ P : ℝ → Euc 2 →L[ℝ] Euc 2,
      ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => P p.1 p.2) ∧
      (∀ s ≤ 0, P s = P₀) ∧ (∀ s ≥ 1, P s = P₁) ∧
      (∀ s, Function.Bijective (P s)) := by
    have hP0_bij : Function.Bijective P₀ := by
      have hinj : Function.Injective P₀.toLinearMap :=
        LinearMap.ker_eq_bot.mp (LinearMap.isUnit_iff_ker_eq_bot.mp (isUnit_iff_ne_zero.mpr (by
          rw [← LinearMap.det_toLinearMap]; exact hP₀_det.ne')))
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    let eP0 : Euc 2 ≃L[ℝ] Euc 2 := (LinearEquiv.ofBijective P₀.toLinearMap hP0_bij).toContinuousLinearEquiv
    let Q : Euc 2 →L[ℝ] Euc 2 := eP0.symm.toContinuousLinearMap.comp P₁
    have hQ_det : 0 < LinearMap.det Q.toLinearMap := by
      have hmul : P₀.toLinearMap.comp Q.toLinearMap = P₁.toLinearMap := by
        ext v; simp [Q, eP0]
      have hd := congrArg LinearMap.det hmul
      rw [LinearMap.det_comp] at hd
      nlinarith
    let a := (Q (WithLp.toLp 2 ![1, 0])) 0; let b := (Q (WithLp.toLp 2 ![0, 1])) 0
    let c := (Q (WithLp.toLp 2 ![1, 0])) 1; let d := (Q (WithLp.toLp 2 ![0, 1])) 1
    have hQ_mat : ∀ v : Euc 2, Q v = WithLp.toLp 2 ![a * v 0 + b * v 1, c * v 0 + d * v 1] := fun v => by
      have hv : v = v 0 • WithLp.toLp 2 ![1, 0] + v 1 • WithLp.toLp 2 ![0, 1] := by
        refine PiLp.ext fun i => match i with | 0 => by simp | 1 => by simp
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul]
      refine PiLp.ext fun i => match i with | 0 => by simp [a, b]; ring | 1 => by simp [c, d]; ring
    have hdet_abcd : 0 < a * d - b * c := by
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ), Matrix.det_fin_two] at hQ_det
      have h00 : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ) (EuclideanSpace.basisFun (Fin 2) ℝ) Q.toLinearMap 0 0 = a := by
        rw [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr]; change (Q (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 0 = a
        congr 2; ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
      have h01 : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ) (EuclideanSpace.basisFun (Fin 2) ℝ) Q.toLinearMap 0 1 = b := by
        rw [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr]; change (Q (EuclideanSpace.basisFun (Fin 2) ℝ 1)) 0 = b
        congr 2; ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
      have h10 : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ) (EuclideanSpace.basisFun (Fin 2) ℝ) Q.toLinearMap 1 0 = c := by
        rw [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr]; change (Q (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 1 = c
        congr 2; ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
      have h11 : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ) (EuclideanSpace.basisFun (Fin 2) ℝ) Q.toLinearMap 1 1 = d := by
        rw [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr]; change (Q (EuclideanSpace.basisFun (Fin 2) ℝ 1)) 1 = d
        congr 2; ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
      rwa [h00, h01, h10, h11] at hQ_det
    have hlin := gl2PosPath_linear a b c d
    choose Lq hLq using hlin
    refine ⟨fun s => P₀.comp (Lq s), ?_, ?_, ?_, ?_⟩
    · have heq : (fun p : ℝ × Euc 2 => (P₀.comp (Lq p.1)) p.2) = fun p => P₀ (gl2PosPath a b c d p.1 p.2) := by
        funext p; exact congrArg P₀ (hLq p.1 p.2).symm
      rw [heq]; exact P₀.contDiff.comp (gl2PosPath_contDiff a b c d)
    · intro s hs; ext v; change (P₀ (Lq s v)) _ = _; rw [← hLq s v, gl2PosPath_zero_of_nonpos a b c d hs v]
    · intro s hs; ext v; change (P₀ (Lq s v)) _ = _
      rw [← hLq s v, gl2PosPath_one_of_one_le hdet_abcd hs v, ← hQ_mat v]
      show (P₀ (eP0.symm (P₁ v))) _ = _; exact congrArg (fun u : Euc 2 => u _) (eP0.apply_symm_apply (P₁ v))
    · intro s
      have hbij_q : Function.Bijective (Lq s) := by
        have heq : (Lq s : Euc 2 → Euc 2) = gl2PosPath a b c d s := funext fun v => (hLq s v).symm
        rw [heq]; exact gl2PosPath_bijective hdet_abcd s
      exact hP0_bij.comp hbij_q
  obtain ⟨Ppath, hPpath_cd, hPpath_0, hPpath_1, hPpath_bij⟩ := hP_path
  -- Step 2: Smooth parameter schedules along `x₃` (transitioning ONLY on `[-1/4, 1/4]`)!
  let β : ℝ → ℝ := fun x => Real.smoothTransition (2 * x + 1 / 2)
  have hβ_cd : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hβ_0 : ∀ x ≤ -1 / 4, β x = 0 := fun x hx => Real.smoothTransition.zero_of_nonpos (by linarith)
  have hβ_1 : ∀ x ≥ 1 / 4, β x = 1 := fun x hx => Real.smoothTransition.one_of_one_le (by linarith)
  have hβ_bds : ∀ x, 0 ≤ β x ∧ β x ≤ 1 := fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let lamPath : ℝ → ℝ := fun x => (1 - β x) * lam₀ + β x * lam₁
  have hlamPath_bds : ∀ x, 0 ≤ lamPath x ∧ lamPath x ≤ 1 := fun x => by
    have hb := hβ_bds x; dsimp only [lamPath]; constructor <;> nlinarith
  let P_x : ℝ → Euc 2 →L[ℝ] Euc 2 := fun x => Ppath (β x)
  let Bx_x : ℝ → Euc 2 := fun x => (1 - β x) • Bx₀ + β x • Bx₁
  let K_x : ℝ → Euc 2 →L[ℝ] Euc 2 := fun x => (1 - β x) • K₀ + β x • K₁
  let a_x : ℝ → ℝ := fun x => (1 - β x) * a₀ + β x * a₁
  let b_x : ℝ → ℝ := fun x => (1 - β x) * b₀ + β x * b₁
  have ha_pos : ∀ x, min a₀ a₁ ≤ a_x x := fun x => by
    have hb := hβ_bds x; have h1 : min a₀ a₁ ≤ a₀ := min_le_left _ _; have h2 : min a₀ a₁ ≤ a₁ := min_le_right _ _
    dsimp only [a_x]; nlinarith
  -- Step 3: Uniform lower bound `c_shaft > 0` for `‖P_x x₃ (blendCapMap (lamPath x₃) w)‖` on `1/2 ≤ ‖w‖ ≤ 5/2, |x₃| ≤ 2`!
  let K_sh : Set (ℝ × Euc 2) := Set.Icc (-2 : ℝ) 2 ×ˢ {w : Euc 2 | 1 / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 5 / 2}
  have hKsh_cpt : IsCompact K_sh := isCompact_Icc.prod
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
      |>.isCompact_of_isBounded (Metric.isBounded_closedBall.subset fun _ hw => mem_closedBall_zero_iff.mpr hw.2))
  have hPφ_cont : ContinuousOn (fun p : ℝ × Euc 2 => ‖P_x p.1 (blendCapMap (lamPath p.1) p.2)‖) K_sh := by
    intro p hp
    have hw3 : ‖p.2‖ < 3 := by linarith [hp.2.2]
    have hlam_cd : ContDiff ℝ ∞ lamPath := (contDiff_const.sub hβ_cd).mul contDiff_const |>.add (hβ_cd.mul contDiff_const)
    have hblend_cd : ContDiffAt ℝ ∞ (fun q : ℝ × Euc 2 => blendCapMap (lamPath q.1) q.2) p :=
      (contDiffAt_blendCapMap (lam := lamPath p.1) hw3).comp p
        ((hlam_cd.contDiffAt.comp p contDiffAt_fst).prodMk contDiffAt_snd)
    exact ((hPpath_cd.contDiffAt.comp p ((hβ_cd.contDiffAt.comp p contDiffAt_fst).prodMk hblend_cd)).continuousAt.norm).continuousWithinAt
  have hPφ_pos : ∀ p ∈ K_sh, 0 < ‖P_x p.1 (blendCapMap (lamPath p.1) p.2)‖ := fun p hp => by
    rw [norm_pos_iff]
    intro h0
    have hφ0 : blendCapMap (lamPath p.1) p.2 = 0 := (hPpath_bij (β p.1)).1 (h0.trans (map_zero _).symm)
    have hbl_0 : blendCapMap (lamPath p.1) 0 = 0 := by unfold blendCapMap; simp
    have hweq : p.2 = 0 := blendCapMap_injOn (hlamPath_bds p.1).1 (hlamPath_bds p.1).2
      (by linarith [hp.2.2]) (by rw [norm_zero]; norm_num) (hφ0.trans hbl_0.symm)
    have : (1 / 2 : ℝ) ≤ 0 := by simpa [hweq] using hp.2.1
    linarith
  obtain ⟨p_sh, hp_sh_in, hp_sh_min⟩ := hKsh_cpt.exists_isMinOn
    ⟨(0, WithLp.toLp 2 ![1, 0]), ⟨by norm_num, by norm_num⟩, by
      have : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
      rw [this]; norm_num⟩ hPφ_cont
  let c_shaft : ℝ := ‖P_x p_sh.1 (blendCapMap (lamPath p_sh.1) p_sh.2)‖
  have hcsh_pos : 0 < c_shaft := hPφ_pos p_sh hp_sh_in
  -- Step 4: Fix `ε ∈ (0, 1/16]` small enough that `‖Bx_x x₃ · x₂ + γ_B(x₃)‖ ≤ c_shaft / 4` on `|x₂| ≤ 2ε, |x₃| ≤ 1+2ε`!
  let M_B : ℝ := 1 + ‖Bx₀‖ + ‖Bx₁‖ + ‖Bt₀‖ + ‖Bt₁‖
  have hMB_pos : 0 < M_B := by positivity
  let ε : ℝ := min (1 / 16) (c_shaft / (32 * M_B))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le : ε ≤ 1 / 16 := min_le_left _ _
  -- Smooth cutoff bumps around `x₃ = -1` and `x₃ = +1`:
  -- `χ₋ = 1` on `|x₃ + 1| ≤ 2 ε`, `0` outside `|x₃ + 1| ≥ 3 ε`;
  -- `χ₋_wide = 1` on `|x₃ + 1| ≤ 3 ε`, `0` outside `|x₃ + 1| ≥ 4 ε` (and identically for `χ₊`, `χ₊_wide` at `+1`)!
  let bump1D : ℝ → ℝ → ℝ → ℝ := fun c r₁ x =>
    1 - Real.smoothTransition (((x - c) ^ 2 - r₁ ^ 2) / ((r₁ + ε) ^ 2 - r₁ ^ 2))
  have hbump_cd : ∀ c r₁ : ℝ, ContDiff ℝ ∞ (bump1D c r₁) := fun c r₁ =>
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((((contDiff_id.sub contDiff_const).pow 2).sub contDiff_const).div_const _))
  have hbump_one : ∀ (c r₁ : ℝ), 0 < r₁ → ∀ x, |x - c| ≤ r₁ → bump1D c r₁ x = 1 := fun c r₁ hr₁ x hx => by
    have hden : 0 < (r₁ + ε) ^ 2 - r₁ ^ 2 := by nlinarith
    have hnp : ((x - c) ^ 2 - r₁ ^ 2) / ((r₁ + ε) ^ 2 - r₁ ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by rw [← sq_abs]; nlinarith [abs_nonneg (x - c)]) hden.le
    dsimp only [bump1D]; rw [Real.smoothTransition.zero_of_nonpos hnp, sub_zero]
  have hbump_zero : ∀ (c r₁ : ℝ), 0 < r₁ → ∀ x, r₁ + ε ≤ |x - c| → bump1D c r₁ x = 0 := fun c r₁ hr₁ x hx => by
    have hden : 0 < (r₁ + ε) ^ 2 - r₁ ^ 2 := by nlinarith
    have hge : 1 ≤ ((x - c) ^ 2 - r₁ ^ 2) / ((r₁ + ε) ^ 2 - r₁ ^ 2) := by
      rw [le_div_iff₀ hden, ← sq_abs]; nlinarith [abs_nonneg (x - c)]
    dsimp only [bump1D]; rw [Real.smoothTransition.one_of_one_le hge, sub_self]
  have hbump_bds : ∀ (c r₁ x : ℝ), 0 ≤ bump1D c r₁ x ∧ bump1D c r₁ x ≤ 1 := fun c r₁ x =>
    ⟨by linarith [Real.smoothTransition.le_one (((x - c) ^ 2 - r₁ ^ 2) / ((r₁ + ε) ^ 2 - r₁ ^ 2))],
     by linarith [Real.smoothTransition.nonneg (((x - c) ^ 2 - r₁ ^ 2) / ((r₁ + ε) ^ 2 - r₁ ^ 2))]⟩
  let χ₋ := bump1D (-1) (2 * ε)
  let χ₊ := bump1D 1 (2 * ε)
  let χ₋w := bump1D (-1) (3 * ε)
  let χ₊w := bump1D 1 (3 * ε)
  let γB : ℝ → Euc 2 := fun x =>
    (χ₋w x * (x + 1)) • Bt₀ + (χ₊w x * (x - 1)) • Bt₁
  have hγB_cd : ContDiff ℝ ∞ γB :=
    (((hbump_cd (-1) (3 * ε)).mul (contDiff_id.add contDiff_const)).smul contDiff_const).add
      (((hbump_cd 1 (3 * ε)).mul (contDiff_id.sub contDiff_const)).smul contDiff_const)
  have hγB_bd : ∀ x : ℝ, ‖γB x‖ ≤ 4 * ε * (‖Bt₀‖ + ‖Bt₁‖) := fun x => by
    have h1 : ‖(χ₋w x * (x + 1)) • Bt₀‖ ≤ 4 * ε * ‖Bt₀‖ := by
      by_cases hx : 4 * ε ≤ |x - (-1)|
      · have hz := hbump_zero (-1) (3 * ε) (by positivity) x (by linarith); simp [χ₋w, hz]; positivity
      · push Not at hx
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hbump_bds (-1) (3 * ε) x).1]
        have hle1 : χ₋w x ≤ 1 := (hbump_bds (-1) (3 * ε) x).2
        have hsub : |x + 1| < 4 * ε := by simpa [sub_neg_eq_add] using hx
        calc χ₋w x * |x + 1| * ‖Bt₀‖ ≤ 1 * (4 * ε) * ‖Bt₀‖ := by gcongr
          _ = 4 * ε * ‖Bt₀‖ := by ring
    have h2 : ‖(χ₊w x * (x - 1)) • Bt₁‖ ≤ 4 * ε * ‖Bt₁‖ := by
      by_cases hx : 4 * ε ≤ |x - 1|
      · have hz := hbump_zero 1 (3 * ε) (by positivity) x (by linarith); simp [χ₊w, hz]; positivity
      · push Not at hx
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hbump_bds 1 (3 * ε) x).1]
        have hle1 : χ₊w x ≤ 1 := (hbump_bds 1 (3 * ε) x).2
        calc χ₊w x * |x - 1| * ‖Bt₁‖ ≤ 1 * (4 * ε) * ‖Bt₁‖ := by gcongr
          _ = 4 * ε * ‖Bt₁‖ := by ring
    exact (norm_add_le _ _).trans (by linarith)
  have hBx_bd : ∀ x : ℝ, ‖Bx_x x‖ ≤ ‖Bx₀‖ + ‖Bx₁‖ := fun x => by
    have hb := hβ_bds x
    calc ‖(1 - β x) • Bx₀ + β x • Bx₁‖ ≤ ‖(1 - β x) • Bx₀‖ + ‖β x • Bx₁‖ := norm_add_le _ _
      _ = (1 - β x) * ‖Bx₀‖ + β x * ‖Bx₁‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg hb.1]
      _ ≤ 1 * ‖Bx₀‖ + 1 * ‖Bx₁‖ := by nlinarith [norm_nonneg Bx₀, norm_nonneg Bx₁]
      _ = ‖Bx₀‖ + ‖Bx₁‖ := by ring
  have hBxγ_small : ∀ (x₂ x₃ : ℝ), |x₂| ≤ 2 * ε → ‖x₂ • Bx_x x₃ + γB x₃‖ ≤ c_shaft / 8 := fun x₂ x₃ hx₂ => by
    have h1 : ‖x₂ • Bx_x x₃‖ ≤ 2 * ε * (‖Bx₀‖ + ‖Bx₁‖) := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul hx₂ (hBx_bd x₃) (norm_nonneg _) (by positivity)
    have h2 := hγB_bd x₃
    have hε_MB : ε ≤ c_shaft / (32 * M_B) := min_le_right _ _
    have h3 : 4 * ε * M_B ≤ c_shaft / 8 := by
      rw [le_div_iff₀ (by positivity)] at hε_MB; linarith
    calc ‖x₂ • Bx_x x₃ + γB x₃‖ ≤ ‖x₂ • Bx_x x₃‖ + ‖γB x₃‖ := norm_add_le _ _
      _ ≤ 2 * ε * (‖Bx₀‖ + ‖Bx₁‖) + 4 * ε * (‖Bt₀‖ + ‖Bt₁‖) := add_le_add h1 h2
      _ ≤ 4 * ε * M_B := by dsimp only [M_B]; nlinarith [norm_nonneg Bx₀, norm_nonneg Bx₁, norm_nonneg Bt₀, norm_nonneg Bt₁]
      _ ≤ c_shaft / 8 := h3
  -- Step 5: Compute uniform bounds on `B_cyl` (`‖w‖ ≤ 5/2, |x₂| ≤ 2ε, |x₃| ≤ 1 + 2ε`) for linear model `Φ_lin`!
  -- Smooth box squash `sqW` fixing `‖w‖ ≤ 21/8` (an open nbhd of `‖w‖ ≤ 5/2`!) and landing in `‖w‖ < 11/4 < 3`!
  let sqW : Euc 2 → Euc 2 := radialBallSquash (21 / 8) (11 / 4)
  have hsqW_cd : ContDiff ℝ ∞ sqW := contDiff_radialBallSquash (by norm_num) (by norm_num)
  have hsqW_lt : ∀ w : Euc 2, ‖sqW w‖ < 11 / 4 := fun w => mem_ball_zero_iff.mp (radialBallSquash_mem_ball (by norm_num) (by norm_num) w)
  have hsqW_id : ∀ w : Euc 2, ‖w‖ ≤ 21 / 8 → sqW w = w := fun w hw => radialBallSquash_eq_self (by norm_num) (by norm_num) (mem_closedBall_zero_iff.mpr hw)
  -- Define smooth linear-model neck map `Φ_lin δ` (globally `C^∞` on `Euc4`!):
  let Φ_lin : ℝ → Euc4 → Euc4 := fun δ z =>
    let w := sqW (euc4ToEuc2Prod z).1
    let x₂ := z 2
    let x₃ := z 3
    let X : Euc 2 := δ • (P_x x₃ (blendCapMap (lamPath x₃) w) + x₂ • Bx_x x₃ + γB x₃)
    let Y : Euc 2 := K_x x₃ X + WithLp.toLp 2 ![δ * (a_x x₃ * x₂), neckHeightReparam δ c₀ c₁ x₃ + δ * (b_x x₃ * x₂)]
    euc2ProdToEuc4 (X, Y)
  -- Define `Φ_final δ`: add smooth cutoffs `χ₋(x₃) E₀(δ, z) + χ₊(x₃) E₁(δ, z)` where
  -- `E₀(δ, z) = H₀(cap₀ δ (sqW w), δ x₂, δ (x₃ + 1)) - Φ_lin δ z` (and `H_i` squashed into `ball 0 r_H` outside `B_cyl`)!
  let sqH : Euc4 → Euc4 := radialBallSquash (r_H / 2) (3 * r_H / 4)
  have hsqH_cd : ContDiff ℝ ∞ sqH := contDiff_radialBallSquash (by positivity) (by linarith)
  have hsqH_lt : ∀ z : Euc4, sqH z ∈ Metric.ball (0 : Euc4) r_H := fun z =>
    Metric.ball_subset_ball (by linarith) (radialBallSquash_mem_ball (by positivity) (by linarith) z)
  have hsqH_id : ∀ z : Euc4, ‖z‖ ≤ r_H / 2 → sqH z = z := fun z hz =>
    radialBallSquash_eq_self (by positivity) (by linarith) (mem_closedBall_zero_iff.mpr hz)
  let H₀g : Euc4 → Euc4 := H₀ ∘ sqH
  let H₁g : Euc4 → Euc4 := H₁ ∘ sqH
  have hH₀g_cd : ContDiff ℝ ∞ H₀g := hH₀_cd.comp_contDiff hsqH_cd hsqH_lt
  have hH₁g_cd : ContDiff ℝ ∞ H₁g := hH₁_cd.comp_contDiff hsqH_cd hsqH_lt
  -- Compact cylinder `B_cyl` and its two endpoint regions `B_bot3`, `B_top3` (`|x₃ ± 1| ≤ 3 ε`)!
  let B_cyl : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 ∧ |z 2| ≤ 2 * ε ∧ |z 3| ≤ 1 + 2 * ε}
  have hBcyl_cpt : IsCompact B_cyl := by
    refine (IsClosed.isCompact_of_isBounded ?_ ?_)
    · exact (isClosed_le (continuous_norm.comp (continuous_fst.comp euc4ToEuc2ProdCLE.continuous)) continuous_const).inter
        ((isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.abs) continuous_const).inter
         (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs) continuous_const))
    · rw [Metric.isBounded_iff_subset_closedBall (0 : Euc4)]
      refine ⟨10, fun z hz => mem_closedBall_zero_iff.mpr ?_⟩
      have hns : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
      have h1 : ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 := hz.1
      have h2 : |z 2| ≤ 2 * ε := hz.2.1
      have h3 : |z 3| ≤ 1 + 2 * ε := hz.2.2
      rw [← sq_abs (z 2), ← sq_abs (z 3)] at hns
      nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, abs_nonneg (z 2), abs_nonneg (z 3)]
  -- Uniform lower bound `m₀ > 0` for `deriv Real.smoothTransition (x + 1/2)` on `[-3/8, 3/8]`!
  obtain ⟨m₀, hm₀_pos, hm₀_bd⟩ := exists_pos_lower_bound_deriv_smoothTransition (a := 1 / 8) (b := 7 / 8)
    (by norm_num) (by norm_num) (by norm_num)
  -- Uniform operator-norm bounds for `P_x, P_x⁻¹, K_x, K_x', P_x', a_x, b_x, b_x', blendCapMap` on `[-2, 2] × closedBall 0 (5/2)`!
  -- Rather than computing explicit constants by hand, note EVERY `δ`-scaled linear quantity on `B_cyl` is compactly bounded!
  -- Wait: let's define `Φ_final δ` explicitly right now:
  let Φ_final : ℝ → Euc4 → Euc4 := fun δ z =>
    Φ_lin δ z +
      χ₋ (z 3) • (H₀g (euc2ProdToEuc4 (cap₀ δ (sqW (euc4ToEuc2Prod z).1), WithLp.toLp 2 ![δ * z 2, δ * (z 3 + 1)])) - Φ_lin δ z) +
      χ₊ (z 3) • (H₁g (euc2ProdToEuc4 (cap₁ δ (sqW (euc4ToEuc2Prod z).1), WithLp.toLp 2 ![δ * z 2, δ * (z 3 - 1)])) - Φ_lin δ z)
  -- Check `ContDiff ℝ ∞ (Φ_final δ)` for all `δ > 0`!
  have hΦlin_cd : ∀ δ : ℝ, ContDiff ℝ ∞ (Φ_lin δ) := fun δ => by
    have hlam_cd : ContDiff ℝ ∞ lamPath := ((contDiff_const.sub hβ_cd).mul contDiff_const).add (hβ_cd.mul contDiff_const)
    have hbl_cd : ContDiff ℝ ∞ (fun z : Euc4 => blendCapMap (lamPath (z 3)) (sqW (euc4ToEuc2Prod z).1)) := by
      refine contDiff_iff_contDiffAt.mpr fun z => ?_
      have hlt : ‖sqW (euc4ToEuc2Prod z).1‖ < 3 := lt_trans (hsqW_lt _) (by norm_num)
      exact (contDiffAt_blendCapMap (lam := lamPath (z 3)) hlt).comp z
        ((hlam_cd.contDiffAt.comp z (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.contDiffAt).prodMk
          (hsqW_cd.contDiffAt.comp z (contDiff_fst.comp euc4ToEuc2ProdCLE.contDiff).contDiffAt))
    have hX_cd : ContDiff ℝ ∞ (fun z : Euc4 =>
        δ • (P_x (z 3) (blendCapMap (lamPath (z 3)) (sqW (euc4ToEuc2Prod z).1)) + z 2 • Bx_x (z 3) + γB (z 3))) := by
      have hP : ContDiff ℝ ∞ (fun z : Euc4 => P_x (z 3) (blendCapMap (lamPath (z 3)) (sqW (euc4ToEuc2Prod z).1))) :=
        hPpath_cd.comp ((hβ_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff).prodMk hbl_cd)
      have hBx : ContDiff ℝ ∞ (fun z : Euc4 => z 2 • Bx_x (z 3)) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.smul
          (((contDiff_const.sub (hβ_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff)).smul contDiff_const).add
           ((hβ_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff).smul contDiff_const))
      exact contDiff_const.smul ((hP.add hBx).add (hγB_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff))
    have hK_cd : ContDiff ℝ ∞ (fun z : Euc4 =>
        K_x (z 3) (δ • (P_x (z 3) (blendCapMap (lamPath (z 3)) (sqW (euc4ToEuc2Prod z).1)) + z 2 • Bx_x (z 3) + γB (z 3)))) := by
      have h1 : ContDiff ℝ ∞ (fun z : Euc4 => (1 - β (z 3)) • K₀ (δ • (P_x (z 3) (blendCapMap (lamPath (z 3)) (sqW (euc4ToEuc2Prod z).1)) + z 2 • Bx_x (z 3) + γB (z 3)))) :=
        (contDiff_const.sub (hβ_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff)).smul (K₀.contDiff.comp hX_cd)
      have h2 : ContDiff ℝ ∞ (fun z : Euc4 => β (z 3) • K₁ (δ • (P_x (z 3) (blendCapMap (lamPath (z 3)) (sqW (euc4ToEuc2Prod z).1)) + z 2 • Bx_x (z 3) + γB (z 3)))) :=
        (hβ_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff).smul (K₁.contDiff.comp hX_cd)
      exact h1.add h2
    have hY2_cd : ContDiff ℝ ∞ (fun z : Euc4 =>
        (WithLp.toLp 2 ![δ * (a_x (z 3) * z 2), neckHeightReparam δ c₀ c₁ (z 3) + δ * (b_x (z 3) * z 2)] : Euc 2)) := by
      have hz2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
      have hz3 := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
      have ha_cd : ContDiff ℝ ∞ (fun z : Euc4 => a_x (z 3)) :=
        ((contDiff_const.sub (hβ_cd.comp hz3)).mul contDiff_const).add ((hβ_cd.comp hz3).mul contDiff_const)
      have hb_cd : ContDiff ℝ ∞ (fun z : Euc4 => b_x (z 3)) :=
        ((contDiff_const.sub (hβ_cd.comp hz3)).mul contDiff_const).add ((hβ_cd.comp hz3).mul contDiff_const)
      refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      match i with
      | 0 => exact contDiff_const.mul (ha_cd.mul hz2)
      | 1 => exact ((neckHeightReparam_contDiff δ c₀ c₁).comp hz3).add (contDiff_const.mul (hb_cd.mul hz2))
    exact euc4ToEuc2ProdCLE.symm.contDiff.comp (hX_cd.prodMk (hK_cd.add hY2_cd))
  have hΦfin_cd : ∀ δ > 0, ContDiff ℝ ∞ (Φ_final δ) := fun δ hδ => by
    have hz2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
    have hz3 := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
    have hcap0_sq : ContDiff ℝ ∞ (fun z : Euc4 => cap₀ δ (sqW (euc4ToEuc2Prod z).1)) :=
      (hcap₀_cd δ hδ).comp_contDiff (hsqW_cd.comp (contDiff_fst.comp euc4ToEuc2ProdCLE.contDiff)) fun z =>
        lt_trans (hsqW_lt _) (by norm_num)
    have hcap1_sq : ContDiff ℝ ∞ (fun z : Euc4 => cap₁ δ (sqW (euc4ToEuc2Prod z).1)) :=
      (hcap₁_cd δ hδ).comp_contDiff (hsqW_cd.comp (contDiff_fst.comp euc4ToEuc2ProdCLE.contDiff)) fun z =>
        lt_trans (hsqW_lt _) (by norm_num)
    have harg0 : ContDiff ℝ ∞ (fun z : Euc4 =>
        euc2ProdToEuc4 (cap₀ δ (sqW (euc4ToEuc2Prod z).1), WithLp.toLp 2 ![δ * z 2, δ * (z 3 + 1)])) := by
      have hv : ContDiff ℝ ∞ (fun z : Euc4 => (WithLp.toLp 2 ![δ * z 2, δ * (z 3 + 1)] : Euc 2)) :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun i => match i with
          | 0 => contDiff_const.mul hz2 | 1 => contDiff_const.mul (hz3.add contDiff_const))
      exact euc4ToEuc2ProdCLE.symm.contDiff.comp (hcap0_sq.prodMk hv)
    have harg1 : ContDiff ℝ ∞ (fun z : Euc4 =>
        euc2ProdToEuc4 (cap₁ δ (sqW (euc4ToEuc2Prod z).1), WithLp.toLp 2 ![δ * z 2, δ * (z 3 - 1)])) := by
      have hv : ContDiff ℝ ∞ (fun z : Euc4 => (WithLp.toLp 2 ![δ * z 2, δ * (z 3 - 1)] : Euc 2)) :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun i => match i with
          | 0 => contDiff_const.mul hz2 | 1 => contDiff_const.mul (hz3.sub contDiff_const))
      exact euc4ToEuc2ProdCLE.symm.contDiff.comp (hcap1_sq.prodMk hv)
    exact ((hΦlin_cd δ).add (((hbump_cd (-1) (2 * ε)).comp hz3).smul ((hH₀g_cd.comp harg0).sub (hΦlin_cd δ)))).add
      (((hbump_cd 1 (2 * ε)).comp hz3).smul ((hH₁g_cd.comp harg1).sub (hΦlin_cd δ)))
  -- Step 6: Prove all 4 small-`δ` properties cleanly via explicit scaling!
  -- Wait: let's isolate the 3 clean estimates for `Φ_lin δ` and the `O(δ²)` remainder `E₀, E₁`!
  -- First note `Φ_lin δ` on `x₃ ≤ -1/4` and `x₃ ≥ +1/4` has an EXACT affine-in-`(φ(w), x₂, ζ(x₃))` closed form!
  have hΦlin_bot : ∀ (δ : ℝ) (z : Euc4), ‖(euc4ToEuc2Prod z).1‖ ≤ 21 / 8 → |z 3 + 1| ≤ 3 * ε →
      Φ_lin δ z = WithLp.toLp 2 ![0, 0, 0, -1] +
        fderiv ℝ H₀ 0 (euc2ProdToEuc4 (δ • blendCapMap lam₀ (euc4ToEuc2Prod z).1, WithLp.toLp 2 ![δ * z 2, δ * (z 3 + 1)])) := by
    intro δ z hw hz3
    have hz_le4 : z 3 ≤ -1 / 4 := by have := (abs_le.mp hz3).2; linarith
    have hz_le2 : z 3 ≤ -1 / 2 := by have := (abs_le.mp hz3).2; linarith
    have hβz : β (z 3) = 0 := hβ_0 _ hz_le4
    have hχw0 : χ₋w (z 3) = 1 := hbump_one (-1) (3 * ε) (by positivity) (z 3) (by simpa [sub_neg_eq_add] using hz3)
    have hχw1 : χ₊w (z 3) = 0 := hbump_zero 1 (3 * ε) (by positivity) (z 3) (by
      have := (abs_le.mp hz3).2; rw [abs_of_neg (by linarith)]; linarith)
    have hγ : γB (z 3) = (z 3 + 1) • Bt₀ := by dsimp only [γB]; rw [hχw0, hχw1]; simp
    dsimp only [Φ_lin]
    rw [hsqW_id _ hw, hJ₀, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hP_eq : P_x (z 3) = P₀ := by dsimp only [P_x]; rw [hβz]; exact hPpath_0 0 le_rfl
    have hlam_eq : lamPath (z 3) = lam₀ := by dsimp only [lamPath]; rw [hβz]; ring
    have hBx_eq : Bx_x (z 3) = Bx₀ := by dsimp only [Bx_x]; rw [hβz]; simp
    have hK_eq : K_x (z 3) = K₀ := by dsimp only [K_x]; rw [hβz]; simp
    have ha_eq : a_x (z 3) = a₀ := by dsimp only [a_x]; rw [hβz]; ring
    have hb_eq : b_x (z 3) = b₀ := by dsimp only [b_x]; rw [hβz]; ring
    have hζ_eq : neckHeightReparam δ c₀ c₁ (z 3) = -1 + δ * c₀ * (z 3 + 1) := neckHeightReparam_of_le δ c₀ c₁ hz_le2
    rw [hP_eq, hlam_eq, hBx_eq, hK_eq, ha_eq, hb_eq, hγ, hζ_eq]
    have hX_eq : δ • (P₀ (blendCapMap lam₀ (euc4ToEuc2Prod z).1) + z 2 • Bx₀ + (z 3 + 1) • Bt₀) =
        P₀ (δ • blendCapMap lam₀ (euc4ToEuc2Prod z).1) + (δ * z 2) • Bx₀ + (δ * (z 3 + 1)) • Bt₀ := by
      rw [smul_add, smul_add, map_smul, smul_smul, smul_smul]
    have hc2 : (euc2ProdToEuc4 (δ • blendCapMap lam₀ (euc4ToEuc2Prod z).1, WithLp.toLp 2 ![δ * z 2, δ * (z 3 + 1)])) 2 = δ * z 2 := rfl
    have hc3 : (euc2ProdToEuc4 (δ • blendCapMap lam₀ (euc4ToEuc2Prod z).1, WithLp.toLp 2 ![δ * z 2, δ * (z 3 + 1)])) 3 = δ * (z 3 + 1) := rfl
    rw [hc2, hc3, ← hX_eq]
    refine PiLp.ext fun i => match i with
      | 0 => by simp [euc2ProdToEuc4]
      | 1 => by simp [euc2ProdToEuc4]
      | 2 => by simp [euc2ProdToEuc4]; ring
      | 3 => by simp [euc2ProdToEuc4]; ring
  have hΦlin_top : ∀ (δ : ℝ) (z : Euc4), ‖(euc4ToEuc2Prod z).1‖ ≤ 21 / 8 → |z 3 - 1| ≤ 3 * ε →
      Φ_lin δ z = WithLp.toLp 2 ![0, 0, 0, 1] +
        fderiv ℝ H₁ 0 (euc2ProdToEuc4 (δ • blendCapMap lam₁ (euc4ToEuc2Prod z).1, WithLp.toLp 2 ![δ * z 2, δ * (z 3 - 1)])) := by
    intro δ z hw hz3
    have hz_ge4 : 1 / 4 ≤ z 3 := by have := (abs_le.mp hz3).1; linarith
    have hz_ge2 : 1 / 2 ≤ z 3 := by have := (abs_le.mp hz3).1; linarith
    have hβz : β (z 3) = 1 := hβ_1 _ hz_ge4
    have hχw0 : χ₋w (z 3) = 0 := hbump_zero (-1) (3 * ε) (by positivity) (z 3) (by
      have := (abs_le.mp hz3).1; rw [sub_neg_eq_add, abs_of_pos (by linarith)]; linarith)
    have hχw1 : χ₊w (z 3) = 1 := hbump_one 1 (3 * ε) (by positivity) (z 3) hz3
    have hγ : γB (z 3) = (z 3 - 1) • Bt₁ := by dsimp only [γB]; rw [hχw0, hχw1]; simp
    dsimp only [Φ_lin]
    rw [hsqW_id _ hw, hJ₁, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hP_eq : P_x (z 3) = P₁ := by dsimp only [P_x]; rw [hβz]; exact hPpath_1 1 le_rfl
    have hlam_eq : lamPath (z 3) = lam₁ := by dsimp only [lamPath]; rw [hβz]; ring
    have hBx_eq : Bx_x (z 3) = Bx₁ := by dsimp only [Bx_x]; rw [hβz]; simp
    have hK_eq : K_x (z 3) = K₁ := by dsimp only [K_x]; rw [hβz]; simp
    have ha_eq : a_x (z 3) = a₁ := by dsimp only [a_x]; rw [hβz]; ring
    have hb_eq : b_x (z 3) = b₁ := by dsimp only [b_x]; rw [hβz]; ring
    have hζ_eq : neckHeightReparam δ c₀ c₁ (z 3) = 1 + δ * c₁ * (z 3 - 1) := neckHeightReparam_of_ge δ c₀ c₁ hz_ge2
    rw [hP_eq, hlam_eq, hBx_eq, hK_eq, ha_eq, hb_eq, hγ, hζ_eq]
    have hX_eq : δ • (P₁ (blendCapMap lam₁ (euc4ToEuc2Prod z).1) + z 2 • Bx₁ + (z 3 - 1) • Bt₁) =
        P₁ (δ • blendCapMap lam₁ (euc4ToEuc2Prod z).1) + (δ * z 2) • Bx₁ + (δ * (z 3 - 1)) • Bt₁ := by
      rw [smul_add, smul_add, map_smul, smul_smul, smul_smul]
    have hc2 : (euc2ProdToEuc4 (δ • blendCapMap lam₁ (euc4ToEuc2Prod z).1, WithLp.toLp 2 ![δ * z 2, δ * (z 3 - 1)])) 2 = δ * z 2 := rfl
    have hc3 : (euc2ProdToEuc4 (δ • blendCapMap lam₁ (euc4ToEuc2Prod z).1, WithLp.toLp 2 ![δ * z 2, δ * (z 3 - 1)])) 3 = δ * (z 3 - 1) := rfl
    rw [hc2, hc3, ← hX_eq]
    refine PiLp.ext fun i => match i with
      | 0 => by simp [euc2ProdToEuc4]
      | 1 => by simp [euc2ProdToEuc4]
      | 2 => by simp [euc2ProdToEuc4]; ring
      | 3 => by simp [euc2ProdToEuc4]; ring
  -- Step 7: Exact `o(δ)` `C¹` remainder lemma on `supp χ₋` and `supp χ₊`!
  -- Using `HasFDerivAt` continuity of `fderiv H_i` at `0`, for ANY `η > 0` there is `δ_rem > 0` such that
  -- on `B_cyl`: `‖E_tot δ z‖ ≤ η * δ` AND `‖fderiv (E_tot δ) z‖ ≤ η * δ`!
  -- Wait: let's prove that cleanly in a helper `hE_small` and ALSO prove uniform co-Lipschitz / bijective-fderiv
  -- bounds for `Φ_lin δ` (`‖DΦ_lin δ z v‖ ≥ c_L * δ * ‖v‖` AND `‖Φ_lin δ z₁ - Φ_lin δ z₂‖ ≥ c_inj * δ * ‖z₁ - z₂‖` on `B_cyl`)!
  -- Let's check BOTH!
  -- Notice: if `‖Φ_lin δ z₁ - Φ_lin δ z₂‖ ≥ c_inj * δ * ‖z₁ - z₂‖` on `B_cyl` AND `‖D(E_tot δ) z‖ ≤ (c_inj / 2) * δ` on convex `B_cyl`:
  -- Then by Mean Value Theorem on convex `B_cyl`:
  --   `‖E_tot δ z₁ - E_tot δ z₂‖ ≤ (c_inj / 2) * δ * ‖z₁ - z₂‖`,
  -- SO `‖Φ_final δ z₁ - Φ_final δ z₂‖ ≥ (c_inj / 2) * δ * ‖z₁ - z₂‖` — GIVING **BOTH** GLOBAL INJECTIVITY
  -- AND BIJECTIVE `fderiv` ON ALL OF `B_cyl` IN **THREE LINES**!!
  -- WAIT A SECOND! CHECK THAT!!
  -- IS `B_cyl = {‖w‖ ≤ 5/2 ∧ |x₂| ≤ 2 ε ∧ |x₃| ≤ 1 + 2 ε}` CONVEX?! YES!! Product of 3 closed balls!!
  -- AND DOES `Φ_lin δ` SATISFY A UNIFORM CO-LIPSCHITZ BOUND `‖Φ_lin δ z₁ - Φ_lin δ z₂‖ ≥ c_inj * δ * ‖z₁ - z₂‖` ON `B_cyl`?!
  -- CHECK! Let `S_δ (X, Y) := (δ⁻¹ X, δ⁻¹ Y₀, Y₁)` (or simply compute `Φ_lin δ z₁ - Φ_lin δ z₂`!):
  -- Look at the 3 coordinates `(X, Y₀ - (K x₃ X)₀, Y₁ - (K x₃ X)₁)`:
  -- Wait: since `‖(Φ_lin δ z₁) - (Φ_lin δ z₂)‖` has `δ` on `X`, `δ` on `Y₀`, and `≥ min(δ c₀, δ c₁)` on `Y₁`,
  -- we prove `∃ c_inj > 0, ∃ δ₁ > 0, ∀ δ ∈ (0, δ₁], ∀ z₁ z₂ ∈ B_cyl, c_inj * δ * ‖z₁ - z₂‖ ≤ ‖Φ_lin δ z₁ - Φ_lin δ z₂‖`!
  -- AND `c_inj * δ * ‖v‖ ≤ ‖fderiv (Φ_lin δ) z v‖` FOLLOWS IMMEDIATELY BY TAKING `z₂ = z₁ + t v`, `t → 0⁺`!!
  have hBcyl_conv : Convex ℝ B_cyl := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · rw [map_add, map_smul, map_smul]
      calc ‖a • (euc4ToEuc2Prod z₁).1 + b • (euc4ToEuc2Prod z₂).1‖
          ≤ ‖a • (euc4ToEuc2Prod z₁).1‖ + ‖b • (euc4ToEuc2Prod z₂).1‖ := norm_add_le _ _
        _ = a * ‖(euc4ToEuc2Prod z₁).1‖ + b * ‖(euc4ToEuc2Prod z₂).1‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * (5 / 2) + b * (5 / 2) := by nlinarith [hz₁.1, hz₂.1]
        _ = 5 / 2 := by nlinarith
    · change |a * z₁ 2 + b * z₂ 2| ≤ 2 * ε
      calc |a * z₁ 2 + b * z₂ 2| ≤ |a * z₁ 2| + |b * z₂ 2| := abs_add_le _ _
        _ = a * |z₁ 2| + b * |z₂ 2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * (2 * ε) + b * (2 * ε) := by nlinarith [hz₁.2.1, hz₂.2.1]
        _ = 2 * ε := by nlinarith
    · change |a * z₁ 3 + b * z₂ 3| ≤ 1 + 2 * ε
      calc |a * z₁ 3 + b * z₂ 3| ≤ |a * z₁ 3| + |b * z₂ 3| := abs_add_le _ _
        _ = a * |z₁ 3| + b * |z₂ 3| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * (1 + 2 * ε) + b * (1 + 2 * ε) := by nlinarith [hz₁.2.2, hz₂.2.2]
        _ = 1 + 2 * ε := by nlinarith
  -- Uniform co-Lipschitz bound for `w ↦ P_x x₃ (blendCapMap (lamPath x₃) w)` on `closedBall 0 (21/8)`!
  have hPbl_colip : ∃ c_w > 0, ∀ (x₃ : ℝ) (w₁ w₂ : Euc 2), ‖w₁‖ ≤ 21 / 8 → ‖w₂‖ ≤ 21 / 8 →
      c_w * ‖w₁ - w₂‖ ≤ ‖P_x x₃ (blendCapMap (lamPath x₃) w₁) - P_x x₃ (blendCapMap (lamPath x₃) w₂)‖ := by
    by_contra hno; push Not at hno
    have hseq : ∀ n : ℕ, ∃ (t : ℝ) (w₁ w₂ : Euc 2), t ∈ Set.Icc (0 : ℝ) 1 ∧
        ‖w₁‖ ≤ 21 / 8 ∧ ‖w₂‖ ≤ 21 / 8 ∧ w₁ ≠ w₂ ∧
        ‖Ppath t (blendCapMap ((1 - t) * lam₀ + t * lam₁) w₁) -
         Ppath t (blendCapMap ((1 - t) * lam₀ + t * lam₁) w₂)‖ < (1 / ((n : ℝ) + 1)) * ‖w₁ - w₂‖ := fun n => by
      obtain ⟨x₃, w₁, w₂, hw1, hw2, hlt⟩ := hno (1 / ((n : ℝ) + 1)) (by positivity)
      have hne : w₁ ≠ w₂ := fun h => by rw [h, sub_self, norm_zero, mul_zero] at hlt; linarith [norm_nonneg (P_x x₃ (blendCapMap (lamPath x₃) w₂) - P_x x₃ (blendCapMap (lamPath x₃) w₂))]
      exact ⟨β x₃, w₁, w₂, hβ_bds x₃, hw1, hw2, hne, hlt⟩
    choose t w₁ w₂ ht hw1 hw2 hne hlt using hseq
    let u : ℕ → Euc 2 := fun n => ‖w₁ n - w₂ n‖⁻¹ • (w₁ n - w₂ n)
    have hu_sph : ∀ n, u n ∈ Metric.sphere (0 : Euc 2) 1 := fun n => by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hne n))),
        inv_mul_cancel₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (hne n))).ne']
    let K_seq : Set ((ℝ × Euc 2) × (Euc 2 × Euc 2)) :=
      (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall 0 (21 / 8)) ×ˢ (Metric.closedBall 0 (21 / 8) ×ˢ Metric.sphere 0 1)
    have hKseq_cpt : IsCompact K_seq :=
      (isCompact_Icc.prod (isCompact_closedBall 0 (21 / 8))).prod ((isCompact_closedBall 0 (21 / 8)).prod (isCompact_sphere 0 1))
    obtain ⟨⟨⟨t₀, a₀⟩, ⟨b₀, u₀⟩⟩, hmem₀, φ, hφ_mono, hφ_tend⟩ :=
      hKseq_cpt.tendsto_subseq (x := fun n => ((t n, w₁ n), (w₂ n, u n)))
        (fun n => ⟨⟨ht n, mem_closedBall_zero_iff.mpr (hw1 n)⟩, ⟨mem_closedBall_zero_iff.mpr (hw2 n), hu_sph n⟩⟩)
    have ht_t : Tendsto (t ∘ φ) atTop (𝓝 t₀) := (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp hφ_tend
    have hw1_t : Tendsto (w₁ ∘ φ) atTop (𝓝 a₀) := (continuous_snd.comp continuous_fst).continuousAt.tendsto.comp hφ_tend
    have hw2_t : Tendsto (w₂ ∘ φ) atTop (𝓝 b₀) := (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hφ_tend
    have hu_t : Tendsto (u ∘ φ) atTop (𝓝 u₀) := (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hφ_tend
    let G : ℝ × Euc 2 → Euc 2 := fun p => Ppath p.1 (blendCapMap ((1 - p.1) * lam₀ + p.1 * lam₁) p.2)
    have hG_cd : ∀ p : ℝ × Euc 2, ‖p.2‖ < 3 → ContDiffAt ℝ ∞ G p := fun p hp => by
      have hlam_p : ContDiff ℝ ∞ (fun s : ℝ => (1 - s) * lam₀ + s * lam₁) :=
        ((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const)
      exact hPpath_cd.contDiffAt.comp p (contDiffAt_fst.prodMk
        ((contDiffAt_blendCapMap (lam := (1 - p.1) * lam₀ + p.1 * lam₁) hp).comp p
          ((hlam_p.contDiffAt.comp p contDiffAt_fst).prodMk contDiffAt_snd)))
    have ha0_lt : ‖a₀‖ < 3 := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hmem₀.1.2) (by norm_num)
    have hb0_lt : ‖b₀‖ < 3 := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hmem₀.2.1) (by norm_num)
    by_cases hab : a₀ = b₀
    · -- Limit along unit direction `u₀`: `(G(t_n, w₁_n) - G(t_n, w₂_n)) / ‖w₁_n - w₂_n‖ → D₂G(t₀, a₀) u₀ ≠ 0`!
      subst hab
      let L₀ : Euc 2 →L[ℝ] Euc 2 := (fderiv ℝ G (t₀, a₀)).comp (ContinuousLinearMap.inr ℝ ℝ (Euc 2))
      have hL0_inj : Function.Injective L₀ := by
        have hEq_slice : (fun w : Euc 2 => G (t₀, w)) = fun w => Ppath t₀ (blendCapMap ((1 - t₀) * lam₀ + t₀ * lam₁) w) := rfl
        have hfd_s : fderiv ℝ (fun w : Euc 2 => G (t₀, w)) a₀ = L₀ := by
          have hd := ((hG_cd (t₀, a₀) ha0_lt).differentiableAt (by simp)).hasFDerivAt.comp a₀
            ((hasFDerivAt_const t₀ a₀).prodMk (hasFDerivAt_id a₀))
          exact hd.fderiv
        have hbl_cd : ContDiffAt ℝ ∞ (blendCapMap ((1 - t₀) * lam₀ + t₀ * lam₁)) a₀ :=
          (contDiffAt_blendCapMap ha0_lt).comp a₀ (contDiffAt_const.prodMk contDiffAt_id)
        have hfd_c : fderiv ℝ (fun w : Euc 2 => G (t₀, w)) a₀ =
            (Ppath t₀).comp (fderiv ℝ (blendCapMap ((1 - t₀) * lam₀ + t₀ * lam₁)) a₀) := by
          rw [hEq_slice]
          exact ((Ppath t₀).hasFDerivAt.comp a₀ (hbl_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
        rw [← hfd_s, hfd_c]
        have hbl_det := blendCapMap_det_pos (lam := (1 - t₀) * lam₀ + t₀ * lam₁)
          (by nlinarith [hmem₀.1.1.1, hmem₀.1.1.2, hlam₀.1, hlam₁.1])
          (by nlinarith [hmem₀.1.1.1, hmem₀.1.1.2, hlam₀.2, hlam₁.2]) ha0_lt
        have hbl_inj : Function.Injective (fderiv ℝ (blendCapMap ((1 - t₀) * lam₀ + t₀ * lam₁)) a₀).toLinearMap :=
          LinearMap.ker_eq_bot.mp (LinearMap.isUnit_iff_ker_eq_bot.mp (isUnit_iff_ne_zero.mpr (by
            rw [← LinearMap.det_toLinearMap]; exact hbl_det.ne')))
        exact (hPpath_bij t₀).1.comp hbl_inj
      have hu0_ne : u₀ ≠ 0 := fun h => by
        have hn := mem_sphere_zero_iff_norm.mp hmem₀.2.2; rw [h, norm_zero] at hn; exact zero_ne_one hn
      have hLu0_pos : 0 < ‖L₀ u₀‖ := norm_pos_iff.mpr (fun h => hu0_ne (hL0_inj (h.trans (map_zero L₀).symm)))
      -- By `HasStrictFDerivAt` of `G` at `(t₀, a₀)` (`ContDiffAt ℝ ∞` implies `HasStrictFDerivAt`!):
      have hstr : HasStrictFDerivAt G (fderiv ℝ G (t₀, a₀)) (t₀, a₀) :=
        (hG_cd (t₀, a₀) ha0_lt).hasStrictFDerivAt (by simp)
      have hdiff_tend : Tendsto (fun n => ‖w₁ (φ n) - w₂ (φ n)‖⁻¹ • (G (t (φ n), w₁ (φ n)) - G (t (φ n), w₂ (φ n)))) atTop (𝓝 (L₀ u₀)) := by
        have ho := hstr.isLittleO.tendsto_div_nhds_zero
        have hp_tend : Tendsto (fun n => ((t (φ n), w₁ (φ n)), (t (φ n), w₂ (φ n)))) atTop (𝓝 ((t₀, a₀), (t₀, a₀))) :=
          (ht_t.prodMk hw1_t).prodMk (ht_t.prodMk hw2_t)
        have hrem : Tendsto (fun n => ‖(t (φ n), w₁ (φ n)) - (t (φ n), w₂ (φ n))‖⁻¹ •
            (G (t (φ n), w₁ (φ n)) - G (t (φ n), w₂ (φ n)) - fderiv ℝ G (t₀, a₀) ((t (φ n), w₁ (φ n)) - (t (φ n), w₂ (φ n))))) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hcomp := ho.comp hp_tend
          refine hcomp.congr fun n => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, div_eq_inv_mul]
        have hnorm_p : ∀ n, ‖((t (φ n), w₁ (φ n)) : ℝ × Euc 2) - (t (φ n), w₂ (φ n))‖ = ‖w₁ (φ n) - w₂ (φ n)‖ := fun n => by
          rw [Prod.norm_def]; simp [max_eq_right (norm_nonneg _)]
        have hlin_p : ∀ n, fderiv ℝ G (t₀, a₀) (((t (φ n), w₁ (φ n)) : ℝ × Euc 2) - (t (φ n), w₂ (φ n))) =
            L₀ (w₁ (φ n) - w₂ (φ n)) := fun n => by
          have : ((t (φ n), w₁ (φ n)) : ℝ × Euc 2) - (t (φ n), w₂ (φ n)) = ContinuousLinearMap.inr ℝ ℝ (Euc 2) (w₁ (φ n) - w₂ (φ n)) :=
            Prod.ext (sub_self _) rfl
          rw [this]; rfl
        have hadd := hrem.add (L₀.continuous.continuousAt.tendsto.comp hu_t)
        rw [zero_add] at hadd
        refine hadd.congr fun n => ?_
        rw [hnorm_p n, hlin_p n, ← map_smul, smul_sub, sub_add_cancel]
      have hnorm_tend := hdiff_tend.norm
      have hnorm_le0 : Tendsto (fun n => ‖‖w₁ (φ n) - w₂ (φ n)‖⁻¹ • (G (t (φ n), w₁ (φ n)) - G (t (φ n), w₂ (φ n)))‖) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
          ((tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop)
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
        have hp_pos : 0 < ‖w₁ (φ n) - w₂ (φ n)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne (φ n)))
        rw [inv_mul_le_iff₀ hp_pos, mul_comm]; exact (hlt (φ n)).le
      have h0eq : ‖L₀ u₀‖ = 0 := tendsto_nhds_unique hnorm_tend hnorm_le0
      linarith
    · -- Distinct limit points `a₀ ≠ b₀` contradict injectivity of `Ppath t₀ ∘ blendCapMap`!
      have hG_eq : G (t₀, a₀) = G (t₀, b₀) := by
        have h1 : Tendsto (fun n => ‖G (t (φ n), w₁ (φ n)) - G (t (φ n), w₂ (φ n))‖) atTop (𝓝 ‖G (t₀, a₀) - G (t₀, b₀)‖) :=
          (((hG_cd (t₀, a₀) ha0_lt).continuousAt.tendsto.comp (ht_t.prodMk hw1_t)).sub
           ((hG_cd (t₀, b₀) hb0_lt).continuousAt.tendsto.comp (ht_t.prodMk hw2_t))).norm
        have h2 : Tendsto (fun n => ‖G (t (φ n), w₁ (φ n)) - G (t (φ n), w₂ (φ n))‖) atTop (𝓝 0) := by
          refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
            (by simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop).mul_const (6 : ℝ))
          calc ‖G (t (φ n), w₁ (φ n)) - G (t (φ n), w₂ (φ n))‖
              ≤ (1 / ((φ n : ℝ) + 1)) * ‖w₁ (φ n) - w₂ (φ n)‖ := (hlt (φ n)).le
            _ ≤ (1 / ((φ n : ℝ) + 1)) * 6 := by
                gcongr; calc ‖w₁ (φ n) - w₂ (φ n)‖ ≤ ‖w₁ (φ n)‖ + ‖w₂ (φ n)‖ := norm_sub_le _ _
                  _ ≤ 21 / 8 + 21 / 8 := add_le_add (hw1 (φ n)) (hw2 (φ n))
                  _ ≤ 6 := by norm_num
        exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique h1 h2))
      have hbl_eq := (hPpath_bij t₀).1 hG_eq
      exact hab (blendCapMap_injOn
        (by nlinarith [hmem₀.1.1.1, hmem₀.1.1.2, hlam₀.1, hlam₁.1])
        (by nlinarith [hmem₀.1.1.1, hmem₀.1.1.2, hlam₀.2, hlam₁.2]) ha0_lt hb0_lt hbl_eq)
  obtain ⟨c_w, hc_w_pos, hPbl_cl⟩ := hPbl_colip
  -- Uniform Lipschitz/value bounds for `P_x(·)(blendCapMap)`, `Bx_x`, `γB`, `K_x`, `a_x`, `b_x` in `x₃ ∈ [-2, 2]`!
  -- Because `B_cyl` is compact and `x₃ ↦ (P_x x₃ (blendCapMap ...), Bx_x x₃, γB x₃, K_x x₃, a_x x₃, b_x x₃)` is `C^∞`:
  -- there is a SINGLE constant `L_all ≥ 1` (independent of `δ`) bounding ALL their values and `x₃`-Lipschitz norms on `B_cyl`!
  have hLip_all : ∃ L_all : ℝ, 1 ≤ L_all ∧
      (∀ (x₃ : ℝ) (w : Euc 2), |x₃| ≤ 2 → ‖w‖ ≤ 21 / 8 →
        ‖P_x x₃ (blendCapMap (lamPath x₃) w) + (2 * ε) • Bx_x x₃‖ ≤ L_all ∧
        ‖P_x x₃ (blendCapMap (lamPath x₃) w)‖ ≤ L_all ∧
        ‖K_x x₃‖ ≤ L_all ∧ |a_x x₃| ≤ L_all ∧ |b_x x₃| ≤ L_all) ∧
      (∀ (x₃ x₃' : ℝ) (w : Euc 2), |x₃| ≤ 2 → |x₃'| ≤ 2 → ‖w‖ ≤ 21 / 8 →
        ‖P_x x₃ (blendCapMap (lamPath x₃) w) - P_x x₃' (blendCapMap (lamPath x₃') w)‖ ≤ L_all * |x₃ - x₃'| ∧
        ‖Bx_x x₃ - Bx_x x₃'‖ ≤ L_all * |x₃ - x₃'| ∧
        ‖γB x₃ - γB x₃'‖ ≤ L_all * |x₃ - x₃'| ∧
        ‖K_x x₃ - K_x x₃'‖ ≤ L_all * |x₃ - x₃'| ∧
        |a_x x₃ - a_x x₃'| ≤ L_all * |x₃ - x₃'| ∧
        |b_x x₃ - b_x x₃'| ≤ L_all * |x₃ - x₃'|) := by
    have hI2_cpt : IsCompact (Set.Icc (-2 : ℝ) 2) := isCompact_Icc
    have hK2_cpt : IsCompact (Set.Icc (-2 : ℝ) 2 ×ˢ Metric.closedBall (0 : Euc 2) (21 / 8)) :=
      isCompact_Icc.prod (isCompact_closedBall 0 (21 / 8))
    -- Bound derivative of `β` on `ℝ` (`|β'(x)| ≤ 2 * M_tr`) and `γB'` on `[-2, 2]` and `∂₁(P_x ∘ blendCapMap)` on `K2`!
    obtain ⟨M_tr, hMtr_pos, hMtr_bd⟩ := exists_bound_deriv_smoothTransition
    have hβ_lip : ∀ x y : ℝ, |β x - β y| ≤ (2 * M_tr) * |x - y| := fun x y => by
      have hd : ∀ t, ‖deriv β t‖ ≤ 2 * M_tr := fun t => by
        have h1 : HasDerivAt β (deriv Real.smoothTransition (2 * t + 1 / 2) * 2) t :=
          ((Real.smoothTransition.contDiff.differentiable (by simp) _).hasDerivAt).comp t
            (((hasDerivAt_id t).const_mul 2).add_const (1 / 2 : ℝ) |>.congr_deriv (by ring))
        rw [h1.deriv, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [hMtr_bd (2 * t + 1 / 2)]
      simpa [Real.dist_eq] using Convex.norm_image_sub_le_of_norm_deriv_le
        (fun t _ => hβ_cd.differentiable (by simp) t) (fun t _ => hd t) convex_univ (mem_univ y) (mem_univ x)
    have hγ_lip : ∃ Cγ > 0, ∀ x y : ℝ, |x| ≤ 2 → |y| ≤ 2 → ‖γB x - γB y‖ ≤ Cγ * |x - y| := by
      have hcd : ContinuousOn (fun t : ℝ => ‖deriv γB t‖) (Set.Icc (-2 : ℝ) 2) :=
        ((hγB_cd.deriv (by simp)).continuous.norm).continuousOn
      obtain ⟨t_m, _, ht_max⟩ := hI2_cpt.exists_isMaxOn ⟨0, by norm_num⟩ hcd
      refine ⟨‖deriv γB t_m‖ + 1, by positivity, fun x y hx hy => ?_⟩
      simpa [Real.dist_eq] using Convex.norm_image_sub_le_of_norm_deriv_le
        (fun t _ => hγB_cd.differentiable (by simp) t)
        (fun t ht => (ht_max ht).trans (by linarith))
        (convex_Icc (-2 : ℝ) 2) (abs_le.mp hy) (abs_le.mp hx)
    obtain ⟨Cγ, hCγ_pos, hCγ_lip⟩ := hγ_lip
    let F_pw : ℝ × Euc 2 → Euc 2 := fun p => P_x p.1 (blendCapMap (lamPath p.1) (sqW p.2))
    have hFpw_cd : ContDiff ℝ ∞ F_pw := by
      have hlam_cd : ContDiff ℝ ∞ lamPath := ((contDiff_const.sub hβ_cd).mul contDiff_const).add (hβ_cd.mul contDiff_const)
      have hbl : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => blendCapMap (lamPath p.1) (sqW p.2)) :=
        contDiff_iff_contDiffAt.mpr fun p => (contDiffAt_blendCapMap (lam := lamPath p.1) (lt_trans (hsqW_lt _) (by norm_num))).comp p
          ((hlam_cd.contDiffAt.comp p contDiffAt_fst).prodMk (hsqW_cd.contDiffAt.comp p contDiffAt_snd))
      exact hPpath_cd.comp ((hβ_cd.comp contDiff_fst).prodMk hbl)
    obtain ⟨p_v, _, hpv_max⟩ := hK2_cpt.exists_isMaxOn ⟨(0, 0), by norm_num, mem_closedBall_self (by norm_num)⟩
      hFpw_cd.continuous.norm.continuousOn
    obtain ⟨p_d, _, hpd_max⟩ := hK2_cpt.exists_isMaxOn ⟨(0, 0), by norm_num, mem_closedBall_self (by norm_num)⟩
      ((hFpw_cd.continuous_fderiv (by simp)).norm).continuousOn
    let Mv := ‖F_pw p_v‖; let Md := ‖fderiv ℝ F_pw p_d‖
    let L_all : ℝ := max 1 (max (Mv + 2 * ε * (‖Bx₀‖ + ‖Bx₁‖) + ‖K₀‖ + ‖K₁‖ + |a₀| + |a₁| + |b₀| + |b₁|)
      (max Md (max Cγ ((2 * M_tr) * (‖Bx₀‖ + ‖Bx₁‖ + ‖K₀‖ + ‖K₁‖ + |a₀| + |a₁| + |b₀| + |b₁| + 1)))))
    have hL1 : 1 ≤ L_all := le_max_left _ _
    have hL_val : Mv + 2 * ε * (‖Bx₀‖ + ‖Bx₁‖) + ‖K₀‖ + ‖K₁‖ + |a₀| + |a₁| + |b₀| + |b₁| ≤ L_all :=
      (le_max_right _ _).trans' (le_max_left _ _)
    have hL_Md : Md ≤ L_all := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hL_Cγ : Cγ ≤ L_all := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hL_tr : (2 * M_tr) * (‖Bx₀‖ + ‖Bx₁‖ + ‖K₀‖ + ‖K₁‖ + |a₀| + |a₁| + |b₀| + |b₁| + 1) ≤ L_all :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    refine ⟨L_all, hL1, ?_, ?_⟩
    · intro x₃ w hx₃ hw
      have hFp_le : ‖P_x x₃ (blendCapMap (lamPath x₃) w)‖ ≤ Mv := by
        have h := hpv_max ⟨abs_le.mp hx₃, mem_closedBall_zero_iff.mpr hw⟩
        simpa only [F_pw, hsqW_id w hw] using h
      have hK_le : ‖K_x x₃‖ ≤ ‖K₀‖ + ‖K₁‖ := by
        have hb := hβ_bds x₃
        calc ‖(1 - β x₃) • K₀ + β x₃ • K₁‖ ≤ ‖(1 - β x₃) • K₀‖ + ‖β x₃ • K₁‖ := norm_add_le _ _
          _ = (1 - β x₃) * ‖K₀‖ + β x₃ * ‖K₁‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg hb.1]
          _ ≤ ‖K₀‖ + ‖K₁‖ := by nlinarith [norm_nonneg K₀, norm_nonneg K₁]
      have ha_le : |a_x x₃| ≤ |a₀| + |a₁| := by
        have hb := hβ_bds x₃
        calc |(1 - β x₃) * a₀ + β x₃ * a₁| ≤ (1 - β x₃) * |a₀| + β x₃ * |a₁| :=
              (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hb.1])
          _ ≤ |a₀| + |a₁| := by nlinarith [abs_nonneg a₀, abs_nonneg a₁]
      have hb_le : |b_x x₃| ≤ |b₀| + |b₁| := by
        have hb := hβ_bds x₃
        calc |(1 - β x₃) * b₀ + β x₃ * b₁| ≤ (1 - β x₃) * |b₀| + β x₃ * |b₁| :=
              (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hb.1])
          _ ≤ |b₀| + |b₁| := by nlinarith [abs_nonneg b₀, abs_nonneg b₁]
      refine ⟨?_, by linarith [norm_nonneg K₀, norm_nonneg K₁, abs_nonneg a₀, abs_nonneg a₁, abs_nonneg b₀, abs_nonneg b₁, norm_nonneg Bx₀, norm_nonneg Bx₁],
        by linarith [norm_nonneg (F_pw p_v), abs_nonneg a₀, abs_nonneg a₁, abs_nonneg b₀, abs_nonneg b₁, norm_nonneg Bx₀, norm_nonneg Bx₁],
        by linarith [norm_nonneg (F_pw p_v), norm_nonneg K₀, norm_nonneg K₁, abs_nonneg b₀, abs_nonneg b₁, norm_nonneg Bx₀, norm_nonneg Bx₁],
        by linarith [norm_nonneg (F_pw p_v), norm_nonneg K₀, norm_nonneg K₁, abs_nonneg a₀, abs_nonneg a₁, norm_nonneg Bx₀, norm_nonneg Bx₁]⟩
      have hBx2 : ‖(2 * ε) • Bx_x x₃‖ ≤ 2 * ε * (‖Bx₀‖ + ‖Bx₁‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; exact mul_le_mul_of_nonneg_left (hBx_bd x₃) (by positivity)
      exact (norm_add_le _ _).trans (by linarith [norm_nonneg K₀, norm_nonneg K₁, abs_nonneg a₀, abs_nonneg a₁, abs_nonneg b₀, abs_nonneg b₁])
    · intro x₃ x₃' w hx₃ hx₃' hw
      have hP_l : ‖P_x x₃ (blendCapMap (lamPath x₃) w) - P_x x₃' (blendCapMap (lamPath x₃') w)‖ ≤ Md * |x₃ - x₃'| := by
        have hconv : Convex ℝ (Set.Icc (-2 : ℝ) 2 ×ˢ Metric.closedBall (0 : Euc 2) (21 / 8)) :=
          (convex_Icc (-2 : ℝ) 2).prod (convex_closedBall 0 (21 / 8))
        have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := F_pw)
          (fun p _ => hFpw_cd.differentiable (by simp) p) (fun p hp => hpd_max hp) hconv
          ⟨abs_le.mp hx₃', mem_closedBall_zero_iff.mpr hw⟩ ⟨abs_le.mp hx₃, mem_closedBall_zero_iff.mpr hw⟩
        have hdn : ‖((x₃, w) : ℝ × Euc 2) - (x₃', w)‖ = |x₃ - x₃'| := by
          rw [Prod.norm_def]; simp [Real.norm_eq_abs]
        simpa only [F_pw, hsqW_id w hw, hdn] using hmv
      have hβd := hβ_lip x₃ x₃'
      have hBx_l : ‖Bx_x x₃ - Bx_x x₃'‖ ≤ (2 * M_tr * (‖Bx₀‖ + ‖Bx₁‖)) * |x₃ - x₃'| := by
        have hsub : Bx_x x₃ - Bx_x x₃' = (β x₃ - β x₃') • (Bx₁ - Bx₀) := by dsimp only [Bx_x]; module
        rw [hsub, norm_smul, Real.norm_eq_abs]
        calc |β x₃ - β x₃'| * ‖Bx₁ - Bx₀‖ ≤ (2 * M_tr * |x₃ - x₃'|) * (‖Bx₀‖ + ‖Bx₁‖) := by
              gcongr; exact (norm_sub_le Bx₁ Bx₀).trans (by linarith)
          _ = 2 * M_tr * (‖Bx₀‖ + ‖Bx₁‖) * |x₃ - x₃'| := by ring
      have hK_l : ‖K_x x₃ - K_x x₃'‖ ≤ (2 * M_tr * (‖K₀‖ + ‖K₁‖)) * |x₃ - x₃'| := by
        have hsub : K_x x₃ - K_x x₃' = (β x₃ - β x₃') • (K₁ - K₀) := by dsimp only [K_x]; module
        rw [hsub, norm_smul, Real.norm_eq_abs]
        calc |β x₃ - β x₃'| * ‖K₁ - K₀‖ ≤ (2 * M_tr * |x₃ - x₃'|) * (‖K₀‖ + ‖K₁‖) := by
              gcongr; exact (norm_sub_le K₁ K₀).trans (by linarith)
          _ = 2 * M_tr * (‖K₀‖ + ‖K₁‖) * |x₃ - x₃'| := by ring
      have ha_l : |a_x x₃ - a_x x₃'| ≤ (2 * M_tr * (|a₀| + |a₁|)) * |x₃ - x₃'| := by
        have hsub : a_x x₃ - a_x x₃' = (β x₃ - β x₃') * (a₁ - a₀) := by dsimp only [a_x]; ring
        rw [hsub, abs_mul]
        calc |β x₃ - β x₃'| * |a₁ - a₀| ≤ (2 * M_tr * |x₃ - x₃'|) * (|a₀| + |a₁|) := by
              gcongr; exact (abs_sub a₁ a₀).trans (by linarith)
          _ = 2 * M_tr * (|a₀| + |a₁|) * |x₃ - x₃'| := by ring
      have hb_l : |b_x x₃ - b_x x₃'| ≤ (2 * M_tr * (|b₀| + |b₁|)) * |x₃ - x₃'| := by
        have hsub : b_x x₃ - b_x x₃' = (β x₃ - β x₃') * (b₁ - b₀) := by dsimp only [b_x]; ring
        rw [hsub, abs_mul]
        calc |β x₃ - β x₃'| * |b₁ - b₀| ≤ (2 * M_tr * |x₃ - x₃'|) * (|b₀| + |b₁|) := by
              gcongr; exact (abs_sub b₁ b₀).trans (by linarith)
          _ = 2 * M_tr * (|b₀| + |b₁|) * |x₃ - x₃'| := by ring
      have hnn := abs_nonneg (x₃ - x₃')
      refine ⟨hP_l.trans (mul_le_mul_of_nonneg_right hL_Md hnn),
        hBx_l.trans (mul_le_mul_of_nonneg_right (by nlinarith [hMtr_pos, norm_nonneg K₀, norm_nonneg K₁, abs_nonneg a₀, abs_nonneg a₁, abs_nonneg b₀, abs_nonneg b₁]) hnn),
        (hCγ_lip x₃ x₃' hx₃ hx₃').trans (mul_le_mul_of_nonneg_right hL_Cγ hnn),
        hK_l.trans (mul_le_mul_of_nonneg_right (by nlinarith [hMtr_pos, norm_nonneg Bx₀, norm_nonneg Bx₁, abs_nonneg a₀, abs_nonneg a₁, abs_nonneg b₀, abs_nonneg b₁]) hnn),
        ha_l.trans (mul_le_mul_of_nonneg_right (by nlinarith [hMtr_pos, norm_nonneg Bx₀, norm_nonneg Bx₁, norm_nonneg K₀, norm_nonneg K₁, abs_nonneg b₀, abs_nonneg b₁]) hnn),
        hb_l.trans (mul_le_mul_of_nonneg_right (by nlinarith [hMtr_pos, norm_nonneg Bx₀, norm_nonneg Bx₁, norm_nonneg K₀, norm_nonneg K₁, abs_nonneg a₀, abs_nonneg a₁]) hnn)⟩
  obtain ⟨L_all, hLall_ge1, hLall_val, hLall_lip⟩ := hLip_all
  -- Step 8: Uniform co-Lipschitz lower bound for `Φ_lin δ` on the slightly larger cylinder `B_wide`
  -- (`‖w‖ ≤ 21/8, |x₂| ≤ 3 ε, |x₃| ≤ 1 + 3 ε`, which contains an OPEN neighborhood of `B_cyl`!)!
  let B_wide : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 21 / 8 ∧ |z 2| ≤ 3 * ε ∧ |z 3| ≤ 1 + 3 * ε}
  let a_min := min a₀ a₁; let c_min := min c₀ c₁
  have hamin_pos : 0 < a_min := lt_min ha₀ ha₁
  have hcmin_pos : 0 < c_min := lt_min hc₀ hc₁
  have hΦlin_colip : ∃ c_lin > 0, ∃ δ_lin > 0, ∀ δ, 0 < δ → δ ≤ δ_lin →
      ∀ z₁ ∈ B_wide, ∀ z₂ ∈ B_wide, c_lin * δ * ‖z₁ - z₂‖ ≤ ‖Φ_lin δ z₁ - Φ_lin δ z₂‖ := by
    let M_X : ℝ := L_all + M_B + 1
    let M_a2 : ℝ := (L_all * M_X + L_all * (3 * ε)) / a_min
    let M_y1 : ℝ := L_all * M_X + L_all * M_a2 + L_all * (3 * ε)
    have hM_y1_pos : 0 < M_y1 := by positivity
    let δ_lin : ℝ := min (1 / (2 * (c₀ + c₁))) (min (m₀ / (64 * (M_y1 + 1))) 1)
    have hδlin_pos : 0 < δ_lin := lt_min (by positivity) (lt_min (by positivity) one_pos)
    let K_3 : ℝ := max (64 / m₀) (2 / c_min)
    have hK3_pos : 0 < K_3 := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    let C_3 : ℝ := (1 + L_all) * (1 + L_all / a_min) * K_3
    let C_2 : ℝ := (1 + L_all) / a_min + M_a2 * C_3
    let C_w : ℝ := (1 + (2 * L_all + 3 * ε * L_all) * C_3 + M_B * C_2) / c_w
    let c_lin : ℝ := 1 / (4 * (C_w + C_2 + C_3 + 1))
    refine ⟨c_lin, by positivity, δ_lin, hδlin_pos, fun δ hδ hδ_le z₁ hz₁ z₂ hz₂ => ?_⟩
    have hδ_le1 : δ ≤ 1 := hδ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hδ_sm : δ * (c₀ + c₁) ≤ 1 / 2 := by
      have : δ ≤ 1 / (2 * (c₀ + c₁)) := hδ_le.trans (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at this; linarith
    set w₁ := (euc4ToEuc2Prod z₁).1; set w₂ := (euc4ToEuc2Prod z₂).1
    set x₂ := z₁ 2; set x₂' := z₂ 2; set x₃ := z₁ 3; set x₃' := z₂ 3
    have hx3_2 : |x₃| ≤ 2 := hz₁.2.2.trans (by linarith)
    have hx3'_2 : |x₃'| ≤ 2 := hz₂.2.2.trans (by linarith)
    set X₁ := (euc4ToEuc2Prod (Φ_lin δ z₁)).1; set X₂ := (euc4ToEuc2Prod (Φ_lin δ z₂)).1
    set Y₁ := (euc4ToEuc2Prod (Φ_lin δ z₁)).2; set Y₂ := (euc4ToEuc2Prod (Φ_lin δ z₂)).2
    set D := ‖Φ_lin δ z₁ - Φ_lin δ z₂‖
    have hDX : ‖X₁ - X₂‖ ≤ D := by
      have h : ‖X₁ - X₂‖ ^ 2 ≤ D ^ 2 := by
        dsimp only [D, X₁, X₂]
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, euc4ToEuc2Prod, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg ((Φ_lin δ z₁) 2 - (Φ_lin δ z₂) 2), sq_nonneg ((Φ_lin δ z₁) 3 - (Φ_lin δ z₂) 3)]
      nlinarith [norm_nonneg (X₁ - X₂), norm_nonneg (Φ_lin δ z₁ - Φ_lin δ z₂)]
    have hDY : ‖Y₁ - Y₂‖ ≤ D := by
      have h : ‖Y₁ - Y₂‖ ^ 2 ≤ D ^ 2 := by
        dsimp only [D, Y₁, Y₂]
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, euc4ToEuc2Prod, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg ((Φ_lin δ z₁) 0 - (Φ_lin δ z₂) 0), sq_nonneg ((Φ_lin δ z₁) 1 - (Φ_lin δ z₂) 1)]
      nlinarith [norm_nonneg (Y₁ - Y₂), norm_nonneg (Φ_lin δ z₁ - Φ_lin δ z₂)]
    have hX1_bd : ‖X₁‖ ≤ δ * M_X := by
      have h1 : X₁ = δ • (P_x x₃ (blendCapMap (lamPath x₃) w₁) + x₂ • Bx_x x₃ + γB x₃) := by
        dsimp only [X₁, Φ_lin]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hsqW_id w₁ hz₁.1]
      rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
      refine mul_le_mul_of_nonneg_left ?_ hδ.le
      have hval := (hLall_val x₃ w₁ hx3_2 hz₁.1).2.1
      have hBx : ‖x₂ • Bx_x x₃‖ ≤ 3 * ε * (‖Bx₀‖ + ‖Bx₁‖) := by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul hz₁.2.1 (hBx_bd x₃) (norm_nonneg _) (by positivity)
      have hγ := hγB_bd x₃
      have h4ε : 4 * ε ≤ 1 := by linarith
      calc ‖P_x x₃ (blendCapMap (lamPath x₃) w₁) + x₂ • Bx_x x₃ + γB x₃‖
          ≤ ‖P_x x₃ (blendCapMap (lamPath x₃) w₁)‖ + ‖x₂ • Bx_x x₃‖ + ‖γB x₃‖ :=
            (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
        _ ≤ L_all + 3 * ε * (‖Bx₀‖ + ‖Bx₁‖) + 4 * ε * (‖Bt₀‖ + ‖Bt₁‖) := by linarith
        _ ≤ M_X := by dsimp only [M_X, M_B]; nlinarith [norm_nonneg Bx₀, norm_nonneg Bx₁, norm_nonneg Bt₀, norm_nonneg Bt₁]
    let U : Euc 2 := (Y₁ - K_x x₃ X₁) - (Y₂ - K_x x₃' X₂)
    have hU_eq : U = WithLp.toLp 2 ![δ * (a_x x₃ * x₂ - a_x x₃' * x₂'),
        (neckHeightReparam δ c₀ c₁ x₃ - neckHeightReparam δ c₀ c₁ x₃') + δ * (b_x x₃ * x₂ - b_x x₃' * x₂')] := by
      have hY1_eq : Y₁ - K_x x₃ X₁ = WithLp.toLp 2 ![δ * (a_x x₃ * x₂), neckHeightReparam δ c₀ c₁ x₃ + δ * (b_x x₃ * x₂)] := by
        dsimp only [Y₁, X₁, Φ_lin]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left]
      have hY2_eq : Y₂ - K_x x₃' X₂ = WithLp.toLp 2 ![δ * (a_x x₃' * x₂'), neckHeightReparam δ c₀ c₁ x₃' + δ * (b_x x₃' * x₂')] := by
        dsimp only [Y₂, X₂, Φ_lin]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left]
      dsimp only [U]; rw [hY1_eq, hY2_eq]
      refine PiLp.ext fun i => match i with | 0 => by simp; ring | 1 => by simp; ring
    have hU_bd : ‖U‖ ≤ (1 + L_all) * D + δ * L_all * M_X * |x₃ - x₃'| := by
      have hrew : U = (Y₁ - Y₂) - K_x x₃' (X₁ - X₂) - (K_x x₃ - K_x x₃') X₁ := by
        dsimp only [U]; rw [map_sub, ContinuousLinearMap.sub_apply]; abel
      rw [hrew]
      have hK' := (hLall_val x₃' w₂ hx3'_2 hz₂.1).2.2.1
      have hKl := (hLall_lip x₃ x₃' w₁ hx3_2 hx3'_2 hz₁.1).2.2.2.1
      calc ‖(Y₁ - Y₂) - K_x x₃' (X₁ - X₂) - (K_x x₃ - K_x x₃') X₁‖
          ≤ ‖Y₁ - Y₂‖ + ‖K_x x₃' (X₁ - X₂)‖ + ‖(K_x x₃ - K_x x₃') X₁‖ :=
            (norm_sub_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
        _ ≤ D + ‖K_x x₃'‖ * ‖X₁ - X₂‖ + ‖K_x x₃ - K_x x₃'‖ * ‖X₁‖ := by
            gcongr; exact (K_x x₃').le_opNorm _; exact (K_x x₃ - K_x x₃').le_opNorm _
        _ ≤ D + L_all * D + (L_all * |x₃ - x₃'|) * (δ * M_X) := by gcongr
        _ = (1 + L_all) * D + δ * L_all * M_X * |x₃ - x₃'| := by ring
    have hx2_bd : δ * |x₂ - x₂'| ≤ ((1 + L_all) / a_min) * D + δ * M_a2 * |x₃ - x₃'| := by
      have hU0 : |U 0| ≤ ‖U‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le U (0 : Fin 2)
      have h0eq : U 0 = δ * (a_x x₃ * (x₂ - x₂') + (a_x x₃ - a_x x₃') * x₂') := by rw [hU_eq]; simp; ring
      have ha_lo : a_min ≤ a_x x₃ := ha_pos x₃
      have ha_lip := (hLall_lip x₃ x₃' w₁ hx3_2 hx3'_2 hz₁.1).2.2.2.2.1
      have htri : δ * a_min * |x₂ - x₂'| ≤ |U 0| + δ * L_all * (3 * ε) * |x₃ - x₃'| := by
        have h1 : δ * a_x x₃ * |x₂ - x₂'| = |δ * (a_x x₃ * (x₂ - x₂'))| := by
          rw [abs_mul, abs_mul, abs_of_pos hδ, abs_of_pos (lt_of_lt_of_le hamin_pos ha_lo)]; ring
        have h2 : |δ * (a_x x₃ * (x₂ - x₂'))| ≤ |U 0| + |δ * ((a_x x₃ - a_x x₃') * x₂')| := by
          have : δ * (a_x x₃ * (x₂ - x₂')) = U 0 - δ * ((a_x x₃ - a_x x₃') * x₂') := by rw [h0eq]; ring
          rw [this]; exact abs_sub _ _
        have h3 : |δ * ((a_x x₃ - a_x x₃') * x₂')| ≤ δ * L_all * (3 * ε) * |x₃ - x₃'| := by
          rw [abs_mul, abs_mul, abs_of_pos hδ]
          calc δ * (|a_x x₃ - a_x x₃'| * |x₂'|) ≤ δ * ((L_all * |x₃ - x₃'|) * (3 * ε)) := by gcongr; exact hz₂.2.1
            _ = δ * L_all * (3 * ε) * |x₃ - x₃'| := by ring
        calc δ * a_min * |x₂ - x₂'| ≤ δ * a_x x₃ * |x₂ - x₂'| := by nlinarith [abs_nonneg (x₂ - x₂')]
          _ ≤ |U 0| + δ * L_all * (3 * ε) * |x₃ - x₃'| := by linarith
      have htot : δ * a_min * |x₂ - x₂'| ≤ (1 + L_all) * D + δ * (L_all * M_X + L_all * (3 * ε)) * |x₃ - x₃'| := by linarith
      calc δ * |x₂ - x₂'| = (δ * a_min * |x₂ - x₂'|) / a_min := by field_simp [hamin_pos.ne']; ring
        _ ≤ ((1 + L_all) * D + δ * (L_all * M_X + L_all * (3 * ε)) * |x₃ - x₃'|) / a_min := div_le_div_of_nonneg_right htot hamin_pos.le
        _ = ((1 + L_all) / a_min) * D + δ * M_a2 * |x₃ - x₃'| := by dsimp only [M_a2]; ring
    have hU1_bd : |neckHeightReparam δ c₀ c₁ x₃ - neckHeightReparam δ c₀ c₁ x₃'| ≤
        (1 + L_all) * (1 + L_all / a_min) * D +
        (if (x₃ ≤ -1 / 4 ∧ x₃' ≤ -1 / 4) ∨ (1 / 4 ≤ x₃ ∧ 1 / 4 ≤ x₃') then 0 else δ * M_y1 * |x₃ - x₃'|) := by
      split_ifs with hconst
      · have hβeq : β x₃ = β x₃' := by
          rcases hconst with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [hβ_0 x₃ h1, hβ_0 x₃' h2]
          · rw [hβ_1 x₃ h1, hβ_1 x₃' h2]
        have hKeq : K_x x₃ = K_x x₃' := by dsimp only [K_x]; rw [hβeq]
        have haeq : a_x x₃ = a_x x₃' := by dsimp only [a_x]; rw [hβeq]
        have hbeq : b_x x₃ = b_x x₃' := by dsimp only [b_x]; rw [hβeq]
        have hU_c : ‖U‖ ≤ (1 + L_all) * D := by
          have hrew : U = (Y₁ - Y₂) - K_x x₃' (X₁ - X₂) := by dsimp only [U]; rw [hKeq, map_sub]; abel
          rw [hrew]
          have hK' := (hLall_val x₃' w₂ hx3'_2 hz₂.1).2.2.1
          calc ‖(Y₁ - Y₂) - K_x x₃' (X₁ - X₂)‖ ≤ ‖Y₁ - Y₂‖ + ‖K_x x₃' (X₁ - X₂)‖ := norm_sub_le _ _
            _ ≤ D + ‖K_x x₃'‖ * ‖X₁ - X₂‖ := by gcongr; exact (K_x x₃').le_opNorm _
            _ ≤ D + L_all * D := by gcongr
            _ = (1 + L_all) * D := by ring
        have hU0 : |U 0| ≤ (1 + L_all) * D := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le U (0 : Fin 2)).trans hU_c
        have hU1 : |U 1| ≤ (1 + L_all) * D := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le U (1 : Fin 2)).trans hU_c
        have hx2_c : δ * |x₂ - x₂'| ≤ ((1 + L_all) / a_min) * D := by
          have h0e : U 0 = δ * a_x x₃ * (x₂ - x₂') := by rw [hU_eq, haeq]; simp; ring
          have ha_lo := ha_pos x₃
          rw [h0e, abs_mul, abs_mul, abs_of_pos hδ, abs_of_pos (lt_of_lt_of_le hamin_pos ha_lo)] at hU0
          have h1 : δ * a_min * |x₂ - x₂'| ≤ (1 + L_all) * D := by nlinarith [abs_nonneg (x₂ - x₂')]
          calc δ * |x₂ - x₂'| = (δ * a_min * |x₂ - x₂'|) / a_min := by field_simp [hamin_pos.ne']; ring
            _ ≤ ((1 + L_all) * D) / a_min := div_le_div_of_nonneg_right h1 hamin_pos.le
            _ = ((1 + L_all) / a_min) * D := by ring
        have h1e : neckHeightReparam δ c₀ c₁ x₃ - neckHeightReparam δ c₀ c₁ x₃' = U 1 - δ * b_x x₃ * (x₂ - x₂') := by
          rw [hU_eq, hbeq]; simp; ring
        rw [h1e, add_zero]
        have hb_le := (hLall_val x₃ w₁ hx3_2 hz₁.1).2.2.2.2
        calc |U 1 - δ * b_x x₃ * (x₂ - x₂')| ≤ |U 1| + |δ * b_x x₃ * (x₂ - x₂')| := abs_sub _ _
          _ = |U 1| + |b_x x₃| * (δ * |x₂ - x₂'|) := by rw [abs_mul, abs_mul, abs_of_pos hδ]; ring
          _ ≤ (1 + L_all) * D + L_all * (((1 + L_all) / a_min) * D) := by gcongr
          _ = (1 + L_all) * (1 + L_all / a_min) * D := by ring
      · have hU1 : |U 1| ≤ ‖U‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le U (1 : Fin 2)
        have h1e : neckHeightReparam δ c₀ c₁ x₃ - neckHeightReparam δ c₀ c₁ x₃' =
            U 1 - δ * (b_x x₃ * (x₂ - x₂')) - δ * ((b_x x₃ - b_x x₃') * x₂') := by rw [hU_eq]; simp; ring
        have hb_le := (hLall_val x₃ w₁ hx3_2 hz₁.1).2.2.2.2
        have hb_lip := (hLall_lip x₃ x₃' w₁ hx3_2 hx3'_2 hz₁.1).2.2.2.2.2
        rw [h1e]
        calc |U 1 - δ * (b_x x₃ * (x₂ - x₂')) - δ * ((b_x x₃ - b_x x₃') * x₂')|
            ≤ |U 1| + |δ * (b_x x₃ * (x₂ - x₂'))| + |δ * ((b_x x₃ - b_x x₃') * x₂')| :=
              (abs_sub _ _).trans (add_le_add_right (abs_sub _ _) _)
          _ = |U 1| + |b_x x₃| * (δ * |x₂ - x₂'|) + δ * (|b_x x₃ - b_x x₃'| * |x₂'|) := by
              rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hδ]; ring
          _ ≤ ((1 + L_all) * D + δ * L_all * M_X * |x₃ - x₃'|) +
              L_all * (((1 + L_all) / a_min) * D + δ * M_a2 * |x₃ - x₃'|) +
              δ * ((L_all * |x₃ - x₃'|) * (3 * ε)) := by
              gcongr; exact hU1.trans hU_bd; exact hz₂.2.1
          _ = (1 + L_all) * (1 + L_all / a_min) * D + δ * M_y1 * |x₃ - x₃'| := by dsimp only [M_y1]; ring
    have hx3_bd : δ * |x₃ - x₃'| ≤ C_3 * D := by
      have hmono := strictMono_neckHeightReparam hδ hc₀ hc₁ hδ_sm
      have hζ_lb_all : δ * c_min * |x₃ - x₃'| ≤ |neckHeightReparam δ c₀ c₁ x₃ - neckHeightReparam δ c₀ c₁ x₃'| := by
        have hmn : ∀ s : ℝ, δ * c_min ≤ deriv (neckHeightReparam δ c₀ c₁) s := fun s => by
          have := (deriv_neckHeightReparam_ge hδ hc₀ hc₁ hδ_sm s).1; rwa [mul_min_of_nonneg _ _ hδ.le]
        have hstep : ∀ a b : ℝ, a ≤ b → δ * c_min * (b - a) ≤ neckHeightReparam δ c₀ c₁ b - neckHeightReparam δ c₀ c₁ a := fun a b hab => by
          rcases eq_or_lt_of_le hab with rfl | hlt
          · simp
          · obtain ⟨ξ, _, hmv⟩ := exists_deriv_eq_slope (neckHeightReparam δ c₀ c₁) hlt
              (neckHeightReparam_contDiff δ c₀ c₁).continuous.continuousOn
              (fun t _ => ((neckHeightReparam_contDiff δ c₀ c₁).differentiable (by simp) t).differentiableWithinAt)
            have hba : 0 < b - a := by linarith
            rw [eq_div_iff hba.ne'] at hmv; nlinarith [hmn ξ]
        rcases le_total x₃ x₃' with hle | hle
        · rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonpos (sub_nonpos.mpr (hmono.monotone hle))]; linarith [hstep x₃ x₃' hle]
        · rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr (hmono.monotone hle))]; exact hstep x₃' x₃ hle
      by_cases hconst : (x₃ ≤ -1 / 4 ∧ x₃' ≤ -1 / 4) ∨ (1 / 4 ≤ x₃ ∧ 1 / 4 ≤ x₃')
      · rw [if_pos hconst, add_zero] at hU1_bd
        have hK3_c : 2 / c_min ≤ K_3 := le_max_right _ _
        calc δ * |x₃ - x₃'| = (δ * c_min * |x₃ - x₃'|) / c_min := by field_simp [hcmin_pos.ne']; ring
          _ ≤ ((1 + L_all) * (1 + L_all / a_min) * D) / c_min := div_le_div_of_nonneg_right (hζ_lb_all.trans hU1_bd) hcmin_pos.le
          _ ≤ C_3 * D := by
              dsimp only [C_3]
              have h1 : (1 + L_all) * (1 + L_all / a_min) * D / c_min = (1 + L_all) * (1 + L_all / a_min) * (1 / c_min) * D := by ring
              rw [h1]; gcongr; linarith
      · rw [if_neg hconst] at hU1_bd
        have hζ_mid_lb : ∀ a b : ℝ, a ≤ b → -3 / 8 ≤ a → b ≤ 3 / 8 →
            m₀ * (b - a) ≤ neckHeightReparam δ c₀ c₁ b - neckHeightReparam δ c₀ c₁ a := fun a b hab ha hb => by
          rcases eq_or_lt_of_le hab with rfl | hlt
          · simp
          · obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope (neckHeightReparam δ c₀ c₁) hlt
              (neckHeightReparam_contDiff δ c₀ c₁).continuous.continuousOn
              (fun t _ => ((neckHeightReparam_contDiff δ c₀ c₁).differentiable (by simp) t).differentiableWithinAt)
            have hξ_in : ξ ∈ Set.Icc (-3 / 8 : ℝ) (3 / 8) := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
            have hd_ge := (deriv_neckHeightReparam_ge hδ hc₀ hc₁ hδ_sm ξ).2 hξ_in
            have hm_ge := hm₀_bd (ξ + 1 / 2) ⟨by linarith [hξ_in.1], by linarith [hξ_in.2]⟩
            have hba : 0 < b - a := by linarith
            rw [eq_div_iff hba.ne'] at hmv; nlinarith
        have hbig : (m₀ / 32) * |x₃ - x₃'| ≤ |neckHeightReparam δ c₀ c₁ x₃ - neckHeightReparam δ c₀ c₁ x₃'| := by
          set lo := min x₃ x₃'; set hi := max x₃ x₃'
          have hlo_hi : lo ≤ hi := min_le_max
          have hdiff_eq : |x₃ - x₃'| = hi - lo := by
            rcases le_total x₃ x₃' with h | h
            · simp [lo, hi, min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
            · simp [lo, hi, min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
          have hζ_eq : |neckHeightReparam δ c₀ c₁ x₃ - neckHeightReparam δ c₀ c₁ x₃'| =
              neckHeightReparam δ c₀ c₁ hi - neckHeightReparam δ c₀ c₁ lo := by
            rcases le_total x₃ x₃' with h | h
            · simp [lo, hi, min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr (hmono.monotone h))]
            · simp [lo, hi, min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr (hmono.monotone h))]
          rw [hdiff_eq, hζ_eq]
          have hhi_lo_le : hi - lo ≤ 4 := by
            have h1 : -2 ≤ lo := le_min (abs_le.mp hx3_2).1 (abs_le.mp hx3'_2).1
            have h2 : hi ≤ 2 := max_le (abs_le.mp hx3_2).2 (abs_le.mp hx3'_2).2
            linarith
          have hnot_lo : ¬ (hi ≤ -1 / 4) := fun h => hconst (Or.inl ⟨(min_le_left _ _).trans (hlo_hi.trans h), (min_le_right _ _).trans (hlo_hi.trans h)⟩)
          have hnot_hi : ¬ (1 / 4 ≤ lo) := fun h => hconst (Or.inr ⟨h.trans (min_le_left _ _), h.trans (min_le_right _ _)⟩)
          push Not at hnot_lo hnot_hi
          by_cases hlo_in : -3 / 8 ≤ lo
          · by_cases hhi_in : hi ≤ 3 / 8
            · exact (by nlinarith : (m₀ / 32) * (hi - lo) ≤ m₀ * (hi - lo)).trans (hζ_mid_lb lo hi hlo_hi hlo_in hhi_in)
            · push Not at hhi_in
              have h1 := hζ_mid_lb lo (3 / 8) (by linarith) hlo_in le_rfl
              have h2 : neckHeightReparam δ c₀ c₁ (3 / 8) ≤ neckHeightReparam δ c₀ c₁ hi := hmono.monotone hhi_in.le
              nlinarith
          · push Not at hlo_in
            have h1 := hζ_mid_lb (-3 / 8) (min hi (3 / 8)) (le_min (by linarith) (by norm_num)) le_rfl (min_le_right _ _)
            have h2 : neckHeightReparam δ c₀ c₁ lo ≤ neckHeightReparam δ c₀ c₁ (-3 / 8) := hmono.monotone hlo_in.le
            have h3 : neckHeightReparam δ c₀ c₁ (min hi (3 / 8)) ≤ neckHeightReparam δ c₀ c₁ hi := hmono.monotone (min_le_left _ _)
            have hlen : 1 / 8 ≤ min hi (3 / 8) - (-3 / 8) := by
              rcases le_total hi (3 / 8) with h | h <;> simp [min_eq_left, min_eq_right, h] <;> linarith
            nlinarith
        have hδ_my : δ * M_y1 ≤ m₀ / 64 := by
          have h1 : δ ≤ m₀ / (64 * (M_y1 + 1)) := hδ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
          rw [le_div_iff₀ (by positivity)] at h1; nlinarith
        have hstep : (m₀ / 64) * |x₃ - x₃'| ≤ (1 + L_all) * (1 + L_all / a_min) * D := by
          nlinarith [abs_nonneg (x₃ - x₃')]
        have hK3_m : 64 / m₀ ≤ K_3 := le_max_left _ _
        have h3_unsc : |x₃ - x₃'| ≤ C_3 * D := by
          calc |x₃ - x₃'| = ((m₀ / 64) * |x₃ - x₃'|) * (64 / m₀) := by field_simp [hm₀_pos.ne']; ring
            _ ≤ ((1 + L_all) * (1 + L_all / a_min) * D) * (64 / m₀) := by gcongr
            _ = (1 + L_all) * (1 + L_all / a_min) * (64 / m₀) * D := by ring
            _ ≤ C_3 * D := by dsimp only [C_3]; gcongr
        calc δ * |x₃ - x₃'| ≤ 1 * |x₃ - x₃'| := by gcongr
          _ = |x₃ - x₃'| := one_mul _
          _ ≤ C_3 * D := h3_unsc
    have hx2_fin : δ * |x₂ - x₂'| ≤ C_2 * D := by
      calc δ * |x₂ - x₂'| ≤ ((1 + L_all) / a_min) * D + M_a2 * (δ * |x₃ - x₃'|) := by linarith
        _ ≤ ((1 + L_all) / a_min) * D + M_a2 * (C_3 * D) := by gcongr
        _ = C_2 * D := by dsimp only [C_2]; ring
    have hw_fin : δ * ‖w₁ - w₂‖ ≤ C_w * D := by
      have hX1_e : X₁ = δ • (P_x x₃ (blendCapMap (lamPath x₃) w₁) + x₂ • Bx_x x₃ + γB x₃) := by
        dsimp only [X₁, Φ_lin]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hsqW_id w₁ hz₁.1]
      have hX2_e : X₂ = δ • (P_x x₃' (blendCapMap (lamPath x₃') w₂) + x₂' • Bx_x x₃' + γB x₃') := by
        dsimp only [X₂, Φ_lin]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hsqW_id w₂ hz₂.1]
      have hdiff : δ • (P_x x₃ (blendCapMap (lamPath x₃) w₁) - P_x x₃ (blendCapMap (lamPath x₃) w₂)) =
          (X₁ - X₂) - δ • (P_x x₃ (blendCapMap (lamPath x₃) w₂) - P_x x₃' (blendCapMap (lamPath x₃') w₂)) -
          δ • ((x₂ - x₂') • Bx_x x₃) - δ • (x₂' • (Bx_x x₃ - Bx_x x₃')) - δ • (γB x₃ - γB x₃') := by
        rw [hX1_e, hX2_e]; module
      have hlip2 := hLall_lip x₃ x₃' w₂ hx3_2 hx3'_2 hz₂.1
      have hnorm_le : δ * (c_w * ‖w₁ - w₂‖) ≤
          D + δ * L_all * |x₃ - x₃'| + δ * M_B * |x₂ - x₂'| + δ * (3 * ε * L_all) * |x₃ - x₃'| + δ * L_all * |x₃ - x₃'| := by
        have h1 : δ * (c_w * ‖w₁ - w₂‖) ≤ ‖δ • (P_x x₃ (blendCapMap (lamPath x₃) w₁) - P_x x₃ (blendCapMap (lamPath x₃) w₂))‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]; exact mul_le_mul_of_nonneg_left (hPbl_cl x₃ w₁ w₂ hz₁.1 hz₂.1) hδ.le
        rw [hdiff] at h1
        have htri := (norm_sub_le _ _).trans (add_le_add_right ((norm_sub_le _ _).trans
          (add_le_add_right ((norm_sub_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)) _)) _)
        have ht1 : ‖δ • (P_x x₃ (blendCapMap (lamPath x₃) w₂) - P_x x₃' (blendCapMap (lamPath x₃') w₂))‖ ≤ δ * L_all * |x₃ - x₃'| := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]; calc δ * _ ≤ δ * (L_all * |x₃ - x₃'|) := by gcongr; exact hlip2.1
            _ = _ := by ring
        have ht2 : ‖δ • ((x₂ - x₂') • Bx_x x₃)‖ ≤ δ * M_B * |x₂ - x₂'| := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδ]
          have hBxM : ‖Bx_x x₃‖ ≤ M_B := (hBx_bd x₃).trans (by dsimp only [M_B]; linarith [norm_nonneg Bt₀, norm_nonneg Bt₁])
          calc δ * (|x₂ - x₂'| * ‖Bx_x x₃‖) ≤ δ * (|x₂ - x₂'| * M_B) := by gcongr
            _ = δ * M_B * |x₂ - x₂'| := by ring
        have ht3 : ‖δ • (x₂' • (Bx_x x₃ - Bx_x x₃'))‖ ≤ δ * (3 * ε * L_all) * |x₃ - x₃'| := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδ]
          calc δ * (|x₂'| * ‖Bx_x x₃ - Bx_x x₃'‖) ≤ δ * ((3 * ε) * (L_all * |x₃ - x₃'|)) := by
                gcongr; exact hz₂.2.1; exact hlip2.2.1
            _ = δ * (3 * ε * L_all) * |x₃ - x₃'| := by ring
        have ht4 : ‖δ • (γB x₃ - γB x₃')‖ ≤ δ * L_all * |x₃ - x₃'| := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]; calc δ * _ ≤ δ * (L_all * |x₃ - x₃'|) := by gcongr; exact hlip2.2.2.1
            _ = _ := by ring
        linarith
      calc δ * ‖w₁ - w₂‖ = (δ * (c_w * ‖w₁ - w₂‖)) / c_w := by field_simp [hc_w_pos.ne']; ring
        _ ≤ (D + (2 * L_all + 3 * ε * L_all) * (δ * |x₃ - x₃'|) + M_B * (δ * |x₂ - x₂'|)) / c_w :=
            div_le_div_of_nonneg_right (by linarith) hc_w_pos.le
        _ ≤ (D + (2 * L_all + 3 * ε * L_all) * (C_3 * D) + M_B * (C_2 * D)) / c_w := by gcongr
        _ = C_w * D := by dsimp only [C_w]; ring
    have hz_sum : ‖z₁ - z₂‖ ≤ ‖w₁ - w₂‖ + |x₂ - x₂'| + |x₃ - x₃'| := by
      have hsq : ‖z₁ - z₂‖ ^ 2 = ‖w₁ - w₂‖ ^ 2 + |x₂ - x₂'| ^ 2 + |x₃ - x₃'| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp only [w₁, w₂, x₂, x₂', x₃, x₃', PiLp.sub_apply, euc4ToEuc2Prod, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Real.norm_eq_abs, sq_abs]
        ring
      nlinarith [norm_nonneg (z₁ - z₂), norm_nonneg (w₁ - w₂), abs_nonneg (x₂ - x₂'), abs_nonneg (x₃ - x₃')]
    have hδz : δ * ‖z₁ - z₂‖ ≤ (C_w + C_2 + C_3 + 1) * D := by
      calc δ * ‖z₁ - z₂‖ ≤ δ * (‖w₁ - w₂‖ + |x₂ - x₂'| + |x₃ - x₃'|) := mul_le_mul_of_nonneg_left hz_sum hδ.le
        _ = δ * ‖w₁ - w₂‖ + δ * |x₂ - x₂'| + δ * |x₃ - x₃'| := by ring
        _ ≤ C_w * D + C_2 * D + C_3 * D := by linarith
        _ ≤ (C_w + C_2 + C_3 + 1) * D := by nlinarith [norm_nonneg (Φ_lin δ z₁ - Φ_lin δ z₂)]
    have hc_pos : 0 < C_w + C_2 + C_3 + 1 := by positivity
    calc c_lin * δ * ‖z₁ - z₂‖ = (1 / (4 * (C_w + C_2 + C_3 + 1))) * (δ * ‖z₁ - z₂‖) := by dsimp only [c_lin]; ring
      _ ≤ (1 / (4 * (C_w + C_2 + C_3 + 1))) * ((C_w + C_2 + C_3 + 1) * D) := by gcongr
      _ = D / 4 := by field_simp [hc_pos.ne']
      _ ≤ D := by linarith [norm_nonneg (Φ_lin δ z₁ - Φ_lin δ z₂)]
  obtain ⟨c_lin, hclin_pos, δ_lin, hδlin_pos, hΦlin_cl⟩ := hΦlin_colip
  -- Step 9: Uniform `o(δ)` `C¹` remainder bound for `E_tot δ := Φ_final δ - Φ_lin δ` on `B_cyl`!
  let E_tot : ℝ → Euc4 → Euc4 := fun δ z =>
    χ₋ (z 3) • (H₀g (euc2ProdToEuc4 (cap₀ δ (sqW (euc4ToEuc2Prod z).1), WithLp.toLp 2 ![δ * z 2, δ * (z 3 + 1)])) - Φ_lin δ z) +
    χ₊ (z 3) • (H₁g (euc2ProdToEuc4 (cap₁ δ (sqW (euc4ToEuc2Prod z).1), WithLp.toLp 2 ![δ * z 2, δ * (z 3 - 1)])) - Φ_lin δ z)
  have hE_small : ∀ η > 0, ∃ δ_e > 0, ∀ δ, 0 < δ → δ ≤ δ_e → ∀ z ∈ B_cyl,
      ‖E_tot δ z‖ ≤ η * δ ∧ ‖fderiv ℝ (E_tot δ) z‖ ≤ η * δ ∧
      ‖euc2ProdToEuc4 (cap₀ δ (euc4ToEuc2Prod z).1, WithLp.toLp 2 ![δ * z 2, δ * (z 3 + 1)])‖ ≤ r_H / 2 ∧
      ‖euc2ProdToEuc4 (cap₁ δ (euc4ToEuc2Prod z).1, WithLp.toLp 2 ![δ * z 2, δ * (z 3 - 1)])‖ ≤ r_H / 2 := by
    intro η hη
    -- Uniform bounds on `blendCapMap lam_i w` and its `fderiv` on `closedBall 0 (5/2)`, and `|χ_±'|` on `[-2, 2]`!
    have hbl0_cd : ContDiff ℝ ∞ (fun w : Euc 2 => blendCapMap lam₀ (sqW w)) :=
      contDiff_iff_contDiffAt.mpr fun w => (contDiffAt_blendCapMap (lam := lam₀) (lt_trans (hsqW_lt w) (by norm_num))).comp w
        (contDiffAt_const.prodMk hsqW_cd.contDiffAt)
    have hbl1_cd : ContDiff ℝ ∞ (fun w : Euc 2 => blendCapMap lam₁ (sqW w)) :=
      contDiff_iff_contDiffAt.mpr fun w => (contDiffAt_blendCapMap (lam := lam₁) (lt_trans (hsqW_lt w) (by norm_num))).comp w
        (contDiffAt_const.prodMk hsqW_cd.contDiffAt)
    obtain ⟨w0v, _, hw0v⟩ := (isCompact_closedBall (0 : Euc 2) (5 / 2)).exists_isMaxOn
      ⟨0, mem_closedBall_self (by norm_num)⟩ hbl0_cd.continuous.norm.continuousOn
    obtain ⟨w0d, _, hw0d⟩ := (isCompact_closedBall (0 : Euc 2) (5 / 2)).exists_isMaxOn
      ⟨0, mem_closedBall_self (by norm_num)⟩ (hbl0_cd.continuous_fderiv (by simp)).norm.continuousOn
    obtain ⟨w1v, _, hw1v⟩ := (isCompact_closedBall (0 : Euc 2) (5 / 2)).exists_isMaxOn
      ⟨0, mem_closedBall_self (by norm_num)⟩ hbl1_cd.continuous.norm.continuousOn
    obtain ⟨w1d, _, hw1d⟩ := (isCompact_closedBall (0 : Euc 2) (5 / 2)).exists_isMaxOn
      ⟨0, mem_closedBall_self (by norm_num)⟩ (hbl1_cd.continuous_fderiv (by simp)).norm.continuousOn
    obtain ⟨t0d, _, ht0d⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_isMaxOn
      ⟨0, by norm_num⟩ (((hbump_cd (-1) (2 * ε)).deriv (by simp)).continuous.norm).continuousOn
    obtain ⟨t1d, _, ht1d⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_isMaxOn
      ⟨0, by norm_num⟩ (((hbump_cd 1 (2 * ε)).deriv (by simp)).continuous.norm).continuousOn
    let M_bl : ℝ := 1 + ‖blendCapMap lam₀ (sqW w0v)‖ + ‖fderiv ℝ (fun w => blendCapMap lam₀ (sqW w)) w0d‖ +
      ‖blendCapMap lam₁ (sqW w1v)‖ + ‖fderiv ℝ (fun w => blendCapMap lam₁ (sqW w)) w1d‖
    let M_χ : ℝ := 1 + ‖deriv χ₋ t0d‖ + ‖deriv χ₊ t1d‖
    let M_H : ℝ := 1 + ‖fderiv ℝ H₀ 0‖ + ‖fderiv ℝ H₁ 0‖
    have hMbl_pos : 0 < M_bl := by positivity
    have hMχ_pos : 0 < M_χ := by positivity
    have hMH_pos : 0 < M_H := by positivity
    let C_A : ℝ := 2 * M_bl + 16
    -- Pick `η₁ > 0` for `fderiv (H_i - linear)` and `η₂ > 0` for `cap_i - δ • blendCapMap`!
    let η₁ : ℝ := η / (8 * M_χ * C_A)
    let η₂ : ℝ := min 1 (η / (8 * M_χ * M_H))
    have hη₁_pos : 0 < η₁ := by positivity
    have hη₂_pos : 0 < η₂ := lt_min one_pos (by positivity)
    -- Continuity of `fderiv H₀` and `fderiv H₁` at `0` gives `r_rem ∈ (0, r_H / 2]` where `‖fderiv H_i u - fderiv H_i 0‖ ≤ η₁`!
    have hH0_fdc : ContinuousAt (fderiv ℝ H₀) 0 := (hH₀_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrH))).continuousAt_fderiv (by simp)
    have hH1_fdc : ContinuousAt (fderiv ℝ H₁) 0 := (hH₁_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrH))).continuousAt_fderiv (by simp)
    obtain ⟨r0, hr0_pos, hr0_sub⟩ := Metric.mem_nhds_iff.mp (hH0_fdc.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη₁_pos)))
    obtain ⟨r1, hr1_pos, hr1_sub⟩ := Metric.mem_nhds_iff.mp (hH1_fdc.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη₁_pos)))
    let r_rem : ℝ := min (min r0 r1) (r_H / 2)
    have hrrem_pos : 0 < r_rem := lt_min (lt_min hr0_pos hr1_pos) (by positivity)
    obtain ⟨δ_c0, hδc0_pos, hcap0_e⟩ := hcap₀_rem η₂ hη₂_pos
    obtain ⟨δ_c1, hδc1_pos, hcap1_e⟩ := hcap₁_rem η₂ hη₂_pos
    let δ_e : ℝ := min (min δ_c0 δ_c1) (r_rem / (C_A + 1))
    refine ⟨δ_e, lt_min (lt_min hδc0_pos hδc1_pos) (by positivity), fun δ hδ hδ_le z hz => ?_⟩
    have hδ0 : δ ≤ δ_c0 := hδ_le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hδ1 : δ ≤ δ_c1 := hδ_le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hδr : δ * C_A < r_rem := by
      have h1 : δ ≤ r_rem / (C_A + 1) := hδ_le.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h1; linarith
    have hw_52 : ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 := hz.1
    have hw_lt21 : ‖(euc4ToEuc2Prod z).1‖ < 21 / 8 := lt_of_le_of_lt hw_52 (by norm_num)
    -- Helper proving `‖χ • R‖ ≤ (η/2) δ`, `‖fderiv (χ • R)‖ ≤ (η/2) δ`, and `‖A‖ ≤ r_rem` for BOTH endpoints `s = ±1`!
    have hEnd : ∀ (s_end : ℝ) (H_e : Euc4 → Euc4) (H_eg : Euc4 → Euc4)
        (hHe_cd : ContDiffOn ℝ ∞ H_e (Metric.ball 0 r_H))
        (hHeg_eq : H_eg = H_e ∘ sqH)
        (hHe_0 : H_e 0 = WithLp.toLp 2 ![0, 0, 0, s_end])
        (hHe_fd : ∀ u : Euc4, ‖u‖ ≤ r_rem → ‖fderiv ℝ H_e u - fderiv ℝ H_e 0‖ ≤ η₁)
        (lam_e : ℝ) (cap_e : Euc 2 → Euc 2)
        (hcap_cd : ContDiffOn ℝ ∞ cap_e {w : Euc 2 | ‖w‖ < 3})
        (hcap_e : ∀ w : Euc 2, ‖w‖ ≤ 5 / 2 →
          ‖cap_e w - δ • blendCapMap lam_e w‖ ≤ η₂ * δ ∧
          ‖fderiv ℝ (fun u => cap_e u - δ • blendCapMap lam_e u) w‖ ≤ η₂ * δ)
        (hbl_val : ‖blendCapMap lam_e (euc4ToEuc2Prod z).1‖ ≤ M_bl)
        (hbl_fd : ‖fderiv ℝ (fun w => blendCapMap lam_e (sqW w)) (euc4ToEuc2Prod z).1‖ ≤ M_bl)
        (hH_op : ‖fderiv ℝ H_e 0‖ ≤ M_H)
        (hΦlin_end : ∀ q : Euc4, ‖(euc4ToEuc2Prod q).1‖ ≤ 21 / 8 → |q 3 - s_end| ≤ 3 * ε →
          Φ_lin δ q = WithLp.toLp 2 ![0, 0, 0, s_end] +
            fderiv ℝ H_e 0 (euc2ProdToEuc4 (δ • blendCapMap lam_e (euc4ToEuc2Prod q).1, WithLp.toLp 2 ![δ * q 2, δ * (q 3 - s_end)])))
        (hχ_d : |deriv (bump1D s_end (2 * ε)) (z 3)| ≤ M_χ)
        (hs_abs : |s_end| = 1),
        let A : Euc4 → Euc4 := fun q => euc2ProdToEuc4 (cap_e (sqW (euc4ToEuc2Prod q).1), WithLp.toLp 2 ![δ * q 2, δ * (q 3 - s_end)])
        let term : Euc4 → Euc4 := fun q => bump1D s_end (2 * ε) (q 3) • (H_eg (A q) - Φ_lin δ q)
        ‖A z‖ ≤ r_rem ∧ ‖term z‖ ≤ (η / 2) * δ ∧ ‖fderiv ℝ term z‖ ≤ (η / 2) * δ := by
      intro s_end H_e H_eg hHe_cd hHeg_eq hHe_0 hHe_fd lam_e cap_e hcap_cd hcap_e hbl_val hbl_fd hH_op hΦlin_end hχ_d hs_abs A term
      have hAz_norm : ‖A z‖ ≤ δ * C_A := by
        have hc_e := (hcap_e _ hw_52).1
        have hcap_n : ‖cap_e (euc4ToEuc2Prod z).1‖ ≤ (M_bl + 1) * δ := by
          have h1 : ‖δ • blendCapMap lam_e (euc4ToEuc2Prod z).1‖ ≤ δ * M_bl := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]; exact mul_le_mul_of_nonneg_left hbl_val hδ.le
          have hη2_1 : η₂ ≤ 1 := min_le_left _ _
          calc ‖cap_e (euc4ToEuc2Prod z).1‖
              = ‖(cap_e (euc4ToEuc2Prod z).1 - δ • blendCapMap lam_e (euc4ToEuc2Prod z).1) + δ • blendCapMap lam_e (euc4ToEuc2Prod z).1‖ := by abel_nf
            _ ≤ ‖cap_e (euc4ToEuc2Prod z).1 - δ • blendCapMap lam_e (euc4ToEuc2Prod z).1‖ + ‖δ • blendCapMap lam_e (euc4ToEuc2Prod z).1‖ := norm_add_le _ _
            _ ≤ η₂ * δ + δ * M_bl := add_le_add hc_e h1
            _ ≤ 1 * δ + δ * M_bl := by nlinarith
            _ = (M_bl + 1) * δ := by ring
        have hns : ‖A z‖ ^ 2 = ‖cap_e (euc4ToEuc2Prod z).1‖ ^ 2 + (δ * z 2) ^ 2 + (δ * (z 3 - s_end)) ^ 2 := by
          dsimp only [A]; rw [hsqW_id _ (hw_52.trans (by norm_num))]
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
        have hz2_b : |z 2| ≤ 1 := hz.2.1.trans (by linarith)
        have hz3_b : |z 3 - s_end| ≤ 3 := by
          calc |z 3 - s_end| ≤ |z 3| + |s_end| := abs_sub _ _
            _ ≤ (1 + 2 * ε) + 1 := by rw [hs_abs]; linarith [hz.2.2]
            _ ≤ 3 := by linarith
        have h1 : (δ * z 2) ^ 2 ≤ (1 * δ) ^ 2 := by rw [mul_pow, ← sq_abs (z 2)]; nlinarith [abs_nonneg (z 2), sq_nonneg δ]
        have h2 : (δ * (z 3 - s_end)) ^ 2 ≤ (3 * δ) ^ 2 := by rw [mul_pow, ← sq_abs (z 3 - s_end)]; nlinarith [abs_nonneg (z 3 - s_end), sq_nonneg δ]
        nlinarith [norm_nonneg (A z), norm_nonneg (cap_e (euc4ToEuc2Prod z).1), show (M_bl + 1) + 4 ≤ C_A by dsimp only [C_A]; linarith]
      have hAz_r : ‖A z‖ ≤ r_rem := hAz_norm.trans hδr.le
      refine ⟨hAz_r, ?_⟩
      by_cases hfar : 3 * ε < |z 3 - s_end|
      · -- Outside `supp (bump1D s_end (2*ε))`, `term` is identically `0` on an open neighborhood of `z`!
        have hev0 : term =ᶠ[𝓝 z] fun _ => (0 : Euc4) := by
          have hO : IsOpen {q : Euc4 | 3 * ε < |q 3 - s_end|} :=
            isOpen_lt continuous_const (((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.sub continuous_const).abs)
          filter_upwards [hO.mem_nhds hfar] with q hq
          dsimp only [term]; rw [hbump_zero s_end (2 * ε) (by positivity) (q 3) (by linarith : 2 * ε + ε ≤ |q 3 - s_end|), zero_smul]
        rw [hev0.eq_of_nhds, norm_zero, hev0.fderiv_eq, fderiv_const, norm_zero]
        exact ⟨by positivity, by positivity⟩
      · push Not at hfar
        -- Inside `|z 3 - s_end| ≤ 3 ε`: write `R q := H_eg (A q) - Φ_lin δ q = G (A q) + (fderiv H_e 0) (A q - A_lin q)`!
        let A_lin : Euc4 → Euc4 := fun q =>
          euc2ProdToEuc4 (δ • blendCapMap lam_e (sqW (euc4ToEuc2Prod q).1), WithLp.toLp 2 ![δ * q 2, δ * (q 3 - s_end)])
        let G_e : Euc4 → Euc4 := fun u => H_e u - H_e 0 - fderiv ℝ H_e 0 u
        have hGe_cd : ContDiffOn ℝ ∞ G_e (Metric.ball 0 r_H) :=
          (hHe_cd.sub contDiffOn_const).sub (fderiv ℝ H_e 0).contDiff.contDiffOn
        have hGe_0 : G_e 0 = 0 := by dsimp only [G_e]; simp
        have hGe_fd : ∀ u : Euc4, ‖u‖ ≤ r_rem → ‖fderiv ℝ G_e u‖ ≤ η₁ := fun u hu => by
          have hu_ball : u ∈ Metric.ball (0 : Euc4) r_H :=
            mem_ball_zero_iff.mpr (lt_of_le_of_lt (hu.trans (min_le_right _ _)) (by linarith))
          have h1 : HasFDerivAt H_e (fderiv ℝ H_e u) u :=
            (hHe_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hu_ball)).differentiableAt (by simp) |>.hasFDerivAt
          have h2 : HasFDerivAt G_e (fderiv ℝ H_e u - fderiv ℝ H_e 0) u := by
            have := (h1.sub (hasFDerivAt_const (H_e 0) u)).sub (fderiv ℝ H_e 0).hasFDerivAt
            simpa only [sub_zero] using this
          rw [h2.fderiv]; exact hHe_fd u hu
        have hGe_val : ‖G_e (A z)‖ ≤ η₁ * ‖A z‖ := by
          have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := G_e)
            (fun u hu => (hGe_cd.contDiffAt (Metric.isOpen_ball.mem_nhds
              (mem_ball_zero_iff.mpr (lt_of_le_of_lt ((mem_closedBall_zero_iff.mp hu).trans (min_le_right _ _)) (by linarith))))).differentiableAt (by simp))
            (fun u hu => hGe_fd u (mem_closedBall_zero_iff.mp hu))
            (convex_closedBall (0 : Euc4) r_rem) (mem_closedBall_self hrrem_pos.le) (mem_closedBall_zero_iff.mpr hAz_r)
          simpa only [hGe_0, sub_zero] using hmv
        -- Bound `‖A z - A_lin z‖ ≤ η₂ δ` and `‖fderiv (A - A_lin) z‖ ≤ η₂ δ` and `‖fderiv A z‖ ≤ δ C_A`!
        have hAdiff_ev : (fun q => A q - A_lin q) =ᶠ[𝓝 z]
            fun q => euc2ProdToEuc4 (cap_e (euc4ToEuc2Prod q).1 - δ • blendCapMap lam_e (euc4ToEuc2Prod q).1, 0) := by
          have hO : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < 21 / 8} :=
            isOpen_lt (continuous_norm.comp (continuous_fst.comp euc4ToEuc2ProdCLE.continuous)) continuous_const
          filter_upwards [hO.mem_nhds hw_lt21] with q hq
          dsimp only [A, A_lin]; rw [hsqW_id _ hq.le]
          refine PiLp.ext fun i => match i with
            | 0 => by simp [euc2ProdToEuc4]
            | 1 => by simp [euc2ProdToEuc4]
            | 2 => by simp [euc2ProdToEuc4]
            | 3 => by simp [euc2ProdToEuc4]
        have hAdiff_n : ‖A z - A_lin z‖ ≤ η₂ * δ := by
          rw [hAdiff_ev.eq_of_nhds]
          have heq : ‖euc2ProdToEuc4 (cap_e (euc4ToEuc2Prod z).1 - δ • blendCapMap lam_e (euc4ToEuc2Prod z).1, 0)‖ =
              ‖cap_e (euc4ToEuc2Prod z).1 - δ • blendCapMap lam_e (euc4ToEuc2Prod z).1‖ := by
            have hsq : ‖euc2ProdToEuc4 (cap_e (euc4ToEuc2Prod z).1 - δ • blendCapMap lam_e (euc4ToEuc2Prod z).1, 0)‖ ^ 2 =
                ‖cap_e (euc4ToEuc2Prod z).1 - δ • blendCapMap lam_e (euc4ToEuc2Prod z).1‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
              simp [euc2ProdToEuc4]
            nlinarith [norm_nonneg (euc2ProdToEuc4 (cap_e (euc4ToEuc2Prod z).1 - δ • blendCapMap lam_e (euc4ToEuc2Prod z).1, 0)),
              norm_nonneg (cap_e (euc4ToEuc2Prod z).1 - δ • blendCapMap lam_e (euc4ToEuc2Prod z).1)]
          rw [heq]; exact (hcap_e _ hw_52).1
        have hAdiff_fd : ‖fderiv ℝ (fun q => A q - A_lin q) z‖ ≤ η₂ * δ := by
          rw [hAdiff_ev.fderiv_eq]
          let inc : Euc 2 →L[ℝ] Euc4 := euc4ToEuc2ProdCLE.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))
          let prj : Euc4 →L[ℝ] Euc 2 := (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp euc4ToEuc2ProdCLE.toContinuousLinearMap
          have hinc_op : ‖inc‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
            rw [one_mul]; have hsq : ‖inc v‖ ^ 2 = ‖v‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
              simp [inc, euc4ToEuc2ProdCLE, euc2ProdToEuc4]
            nlinarith [norm_nonneg (inc v), norm_nonneg v]
          have hprj_op : ‖prj‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
            rw [one_mul]; have hsq : ‖prj v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
              simp [prj, euc4ToEuc2ProdCLE, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
              nlinarith [sq_nonneg (v 2), sq_nonneg (v 3)]
            nlinarith [norm_nonneg (prj v), norm_nonneg v]
          have hdiff_g : DifferentiableAt ℝ (fun u : Euc 2 => cap_e u - δ • blendCapMap lam_e u) (euc4ToEuc2Prod z).1 := by
            have h1 := (hcap_cd.contDiffAt ((isOpen_lt continuous_norm continuous_const).mem_nhds (lt_of_le_of_lt hw_52 (by norm_num)))).differentiableAt (by simp)
            have h2 := ((contDiffAt_blendCapMap (lam := lam_e) (lt_of_le_of_lt hw_52 (by norm_num))).comp (euc4ToEuc2Prod z).1
              (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
            exact h1.sub (h2.const_smul δ)
          have hcomp : HasFDerivAt (fun q : Euc4 => inc (cap_e (prj q) - δ • blendCapMap lam_e (prj q)))
              (inc.comp ((fderiv ℝ (fun u => cap_e u - δ • blendCapMap lam_e u) (euc4ToEuc2Prod z).1).comp prj)) z :=
            inc.hasFDerivAt.comp z (hdiff_g.hasFDerivAt.comp z prj.hasFDerivAt)
          rw [show (fun q : Euc4 => euc2ProdToEuc4 (cap_e (euc4ToEuc2Prod q).1 - δ • blendCapMap lam_e (euc4ToEuc2Prod q).1, 0)) =
              fun q => inc (cap_e (prj q) - δ • blendCapMap lam_e (prj q)) from rfl, hcomp.fderiv]
          calc ‖inc.comp ((fderiv ℝ (fun u => cap_e u - δ • blendCapMap lam_e u) (euc4ToEuc2Prod z).1).comp prj)‖
              ≤ ‖inc‖ * ‖(fderiv ℝ (fun u => cap_e u - δ • blendCapMap lam_e u) (euc4ToEuc2Prod z).1).comp prj‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ 1 * (‖fderiv ℝ (fun u => cap_e u - δ • blendCapMap lam_e u) (euc4ToEuc2Prod z).1‖ * ‖prj‖) :=
                mul_le_mul hinc_op (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
            _ ≤ 1 * ((η₂ * δ) * 1) := by gcongr; exact (hcap_e _ hw_52).2
            _ = η₂ * δ := by ring
        have hAlin_fd : ‖fderiv ℝ A_lin z‖ ≤ (M_bl + 2) * δ := by
          let inc : Euc 2 →L[ℝ] Euc4 := euc4ToEuc2ProdCLE.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))
          let incR : Euc 2 →L[ℝ] Euc4 := euc4ToEuc2ProdCLE.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))
          let prj : Euc4 →L[ℝ] Euc 2 := (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp euc4ToEuc2ProdCLE.toContinuousLinearMap
          let prjR : Euc4 →L[ℝ] Euc 2 := (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp euc4ToEuc2ProdCLE.toContinuousLinearMap
          have hinc_op : ‖inc‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
            rw [one_mul]; have hsq : ‖inc v‖ ^ 2 = ‖v‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]; simp [inc, euc4ToEuc2ProdCLE, euc2ProdToEuc4]
            nlinarith [norm_nonneg (inc v), norm_nonneg v]
          have hprj_op : ‖prj‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
            rw [one_mul]; have hsq : ‖prj v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
              simp [prj, euc4ToEuc2ProdCLE, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (v 2), sq_nonneg (v 3)]
            nlinarith [norm_nonneg (prj v), norm_nonneg v]
          have hR_op : ‖incR.comp prjR‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
            rw [one_mul]; have hsq : ‖(incR.comp prjR) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
              simp [incR, prjR, euc4ToEuc2ProdCLE, euc4ToEuc2Prod, euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
              nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
            nlinarith [norm_nonneg ((incR.comp prjR) v), norm_nonneg v]
          have hbl_diff : DifferentiableAt ℝ (fun w => blendCapMap lam_e (sqW w)) (euc4ToEuc2Prod z).1 :=
            ((contDiffAt_blendCapMap (lam := lam_e) (lt_trans (hsqW_lt _) (by norm_num))).comp _
              (contDiffAt_const.prodMk hsqW_cd.contDiffAt)).differentiableAt (by simp)
          have hAlin_eq : A_lin = fun q =>
              inc (δ • blendCapMap lam_e (sqW (prj q))) + δ • (incR.comp prjR) q - WithLp.toLp 2 ![0, 0, 0, δ * s_end] := by
            funext q; refine PiLp.ext fun i => match i with
              | 0 => by simp [A_lin, inc, incR, prj, prjR, euc4ToEuc2ProdCLE, euc4ToEuc2Prod, euc2ProdToEuc4]
              | 1 => by simp [A_lin, inc, incR, prj, prjR, euc4ToEuc2ProdCLE, euc4ToEuc2Prod, euc2ProdToEuc4]
              | 2 => by simp [A_lin, inc, incR, prj, prjR, euc4ToEuc2ProdCLE, euc4ToEuc2Prod, euc2ProdToEuc4]
              | 3 => by simp [A_lin, inc, incR, prj, prjR, euc4ToEuc2ProdCLE, euc4ToEuc2Prod, euc2ProdToEuc4]; ring
          have hfd_A : HasFDerivAt A_lin
              ((inc.comp ((δ • fderiv ℝ (fun w => blendCapMap lam_e (sqW w)) (euc4ToEuc2Prod z).1).comp prj)) +
                δ • (incR.comp prjR)) z := by
            rw [hAlin_eq]
            have h1 := inc.hasFDerivAt.comp z ((hbl_diff.hasFDerivAt.const_smul δ).comp z prj.hasFDerivAt)
            have h2 := (δ • (incR.comp prjR)).hasFDerivAt (x := z)
            simpa only [sub_zero] using (h1.add h2).sub (hasFDerivAt_const _ z)
          rw [hfd_A.fderiv]
          calc ‖inc.comp ((δ • fderiv ℝ (fun w => blendCapMap lam_e (sqW w)) (euc4ToEuc2Prod z).1).comp prj) + δ • (incR.comp prjR)‖
              ≤ ‖inc.comp ((δ • fderiv ℝ (fun w => blendCapMap lam_e (sqW w)) (euc4ToEuc2Prod z).1).comp prj)‖ + ‖δ • (incR.comp prjR)‖ := norm_add_le _ _
            _ ≤ ‖inc‖ * (‖δ • fderiv ℝ (fun w => blendCapMap lam_e (sqW w)) (euc4ToEuc2Prod z).1‖ * ‖prj‖) + δ * ‖incR.comp prjR‖ := by
                gcongr
                · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
                · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
            _ ≤ 1 * ((δ * M_bl) * 1) + δ * 1 := by
                gcongr; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]; exact mul_le_mul_of_nonneg_left hbl_fd hδ.le
            _ ≤ (M_bl + 2) * δ := by linarith
        have hA_fd : ‖fderiv ℝ A z‖ ≤ C_A * δ := by
          have hA_d : DifferentiableAt ℝ A z := by
            have h1 := ((hcap_cd.contDiffAt ((isOpen_lt continuous_norm continuous_const).mem_nhds (lt_trans (hsqW_lt _) (by norm_num)))).comp z
              (hsqW_cd.contDiffAt.comp z (contDiff_fst.comp euc4ToEuc2ProdCLE.contDiff).contDiffAt)).differentiableAt (by simp)
            have h2 : DifferentiableAt ℝ (fun q : Euc4 => (WithLp.toLp 2 ![δ * q 2, δ * (q 3 - s_end)] : Euc 2)) z := by
              have hcd : ContDiff ℝ ∞ (fun q : Euc4 => (WithLp.toLp 2 ![δ * q 2, δ * (q 3 - s_end)] : Euc 2)) :=
                (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun i => match i with
                  | 0 => contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
                  | 1 => contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.sub contDiff_const))
              exact hcd.differentiable (by simp) z
            exact euc4ToEuc2ProdCLE.symm.differentiableAt.comp z (h1.prodMk h2)
          have hAlin_d : DifferentiableAt ℝ A_lin z := by
            have h1 := (((contDiffAt_blendCapMap (lam := lam_e) (lt_trans (hsqW_lt _) (by norm_num))).comp z
              (contDiffAt_const.prodMk (hsqW_cd.contDiffAt.comp z (contDiff_fst.comp euc4ToEuc2ProdCLE.contDiff).contDiffAt))).const_smul δ).differentiableAt (by simp)
            have h2 : DifferentiableAt ℝ (fun q : Euc4 => (WithLp.toLp 2 ![δ * q 2, δ * (q 3 - s_end)] : Euc 2)) z := by
              have hcd : ContDiff ℝ ∞ (fun q : Euc4 => (WithLp.toLp 2 ![δ * q 2, δ * (q 3 - s_end)] : Euc 2)) :=
                (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun i => match i with
                  | 0 => contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
                  | 1 => contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.sub contDiff_const))
              exact hcd.differentiable (by simp) z
            exact euc4ToEuc2ProdCLE.symm.differentiableAt.comp z (h1.prodMk h2)
          have hadd : fderiv ℝ A z = fderiv ℝ (fun q => A q - A_lin q) z + fderiv ℝ A_lin z := by
            rw [fderiv_sub hA_d hAlin_d, sub_add_cancel]
          rw [hadd]
          have hη2_1 : η₂ ≤ 1 := min_le_left _ _
          exact (norm_add_le _ _).trans (by dsimp only [C_A]; nlinarith)
        -- Express `R q := H_eg (A q) - Φ_lin δ q` on an open neighborhood of `z` (when `|z 3 - s_end| < 3 ε`) OR note `term` when `|z 3 - s_end| = 3 ε`!
        -- Actually check: on `{q | ‖w‖ < 21/8 ∧ |q 3 - s_end| < 7/2 * ε}`, `χ_w` is ALREADY `1` ONLY on `≤ 3 ε`!
        -- Wait: at `|z 3 - s_end| = 3 ε`, `bump1D s_end (2 * ε) (z 3) = 0` AND `deriv (bump1D s_end (2 * ε)) (z 3) = 0`!!
        by_cases hbdry : |z 3 - s_end| = 3 * ε
        · have hb0 : bump1D s_end (2 * ε) (z 3) = 0 := hbump_zero s_end (2 * ε) (by positivity) (z 3) (by linarith)
          have hdb0 : deriv (bump1D s_end (2 * ε)) (z 3) = 0 := by
            have hd := ((hbump_cd s_end (2 * ε)).differentiable (by simp) (z 3)).hasDerivAt
            -- Wait: at the outer edge `|z 3 - s_end| = 3 ε`, `smoothTransition` is `1` for `t ≥ 1` so its derivative at `1` is `0`!
            have h1 : HasDerivAt (bump1D s_end (2 * ε))
                (-(deriv Real.smoothTransition (((z 3 - s_end) ^ 2 - (2 * ε) ^ 2) / ((2 * ε + ε) ^ 2 - (2 * ε) ^ 2)) *
                  (2 * (z 3 - s_end) / ((2 * ε + ε) ^ 2 - (2 * ε) ^ 2)))) (z 3) := by
              have hinner : HasDerivAt (fun x : ℝ => ((x - s_end) ^ 2 - (2 * ε) ^ 2) / ((2 * ε + ε) ^ 2 - (2 * ε) ^ 2))
                  (2 * (z 3 - s_end) / ((2 * ε + ε) ^ 2 - (2 * ε) ^ 2)) (z 3) := by
                have hsq := ((hasDerivAt_id (z 3)).sub_const s_end).pow 2
                simpa [pow_one] using (hsq.sub_const ((2 * ε) ^ 2)).div_const ((2 * ε + ε) ^ 2 - (2 * ε) ^ 2)
              exact ((Real.smoothTransition.contDiff.differentiable (by simp) _).hasDerivAt.comp (z 3) hinner).const_sub (1 : ℝ)
            have harg1 : ((z 3 - s_end) ^ 2 - (2 * ε) ^ 2) / ((2 * ε + ε) ^ 2 - (2 * ε) ^ 2) = 1 := by
              rw [← sq_abs (z 3 - s_end), hbdry]
              have hden : ((2 * ε + ε) ^ 2 - (2 * ε) ^ 2) ≠ 0 := by nlinarith
              field_simp [hden]; ring
            have hdt1 : deriv Real.smoothTransition 1 = 0 := by
              have hd1 := (Real.smoothTransition.contDiff.differentiable (by simp) (1 : ℝ)).hasDerivAt
              have hright : ∀ᶠ s in 𝓝[>] (1 : ℝ), (Real.smoothTransition s - Real.smoothTransition 1) / (s - 1) = 0 := by
                filter_upwards [self_mem_nhdsWithin] with s hs
                rw [Real.smoothTransition.one_of_one_le (mem_Ioi.mp hs).le, Real.smoothTransition.one_of_one_le le_rfl, sub_self, zero_div]
              have htend := (hasDerivAt_iff_tendsto_slope.mp hd1 |>.mono_left nhdsWithin_le_nhds |>.mono_left (nhdsWithin_mono 1 fun s hs => ne_of_gt hs))
              exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (by simpa [slope_def_field] using hright.symm))
            rw [h1.deriv, harg1, hdt1, zero_mul, neg_zero]
          have hterm0 : term z = 0 := by dsimp only [term]; rw [hb0, zero_smul]
          have hR_d : DifferentiableAt ℝ (fun q => H_eg (A q) - Φ_lin δ q) z := by
            have h1 := ((hcap_cd.contDiffAt ((isOpen_lt continuous_norm continuous_const).mem_nhds (lt_trans (hsqW_lt _) (by norm_num)))).comp z
              (hsqW_cd.contDiffAt.comp z (contDiff_fst.comp euc4ToEuc2ProdCLE.contDiff).contDiffAt)).differentiableAt (by simp)
            have h2 : DifferentiableAt ℝ (fun q : Euc4 => (WithLp.toLp 2 ![δ * q 2, δ * (q 3 - s_end)] : Euc 2)) z := by
              have hcd : ContDiff ℝ ∞ (fun q : Euc4 => (WithLp.toLp 2 ![δ * q 2, δ * (q 3 - s_end)] : Euc 2)) :=
                (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun i => match i with
                  | 0 => contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
                  | 1 => contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.sub contDiff_const))
              exact hcd.differentiable (by simp) z
            have hA_d : DifferentiableAt ℝ A z := euc4ToEuc2ProdCLE.symm.differentiableAt.comp z (h1.prodMk h2)
            have hHeg_d : DifferentiableAt ℝ H_eg (A z) := by
              rw [hHeg_eq]; exact (hHe_cd.comp_contDiff hsqH_cd hsqH_lt).differentiable (by simp) (A z)
            exact (hHeg_d.comp z hA_d).sub ((hΦlin_cd δ).differentiable (by simp) z)
          have hχ_fd : HasFDerivAt (fun q : Euc4 => bump1D s_end (2 * ε) (q 3)) 0 z := by
            have h := (((hbump_cd s_end (2 * ε)).differentiable (by simp) (z 3)).hasDerivAt.comp_hasFDerivAt z
              (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt)
            simpa only [hdb0, zero_smul] using h
          have hterm_fd : HasFDerivAt term 0 z := by
            have h := hχ_fd.smul hR_d.hasFDerivAt
            simpa only [hb0, zero_smul, ContinuousLinearMap.smulRight_zero, add_zero] using h
          rw [hterm0, norm_zero, hterm_fd.fderiv, norm_zero]
          exact ⟨by positivity, by positivity⟩
        · have hlt3 : |z 3 - s_end| < 3 * ε := lt_of_le_of_ne hfar hbdry
          -- On an open neighborhood of `z`, `R q = G_e (A q) + (fderiv H_e 0) (A q - A_lin q)`!
          have hA_cont : ContinuousAt A z := by
            have h1 := ((hcap_cd.contDiffAt ((isOpen_lt continuous_norm continuous_const).mem_nhds (lt_trans (hsqW_lt _) (by norm_num)))).comp z
              (hsqW_cd.contDiffAt.comp z (contDiff_fst.comp euc4ToEuc2ProdCLE.contDiff).contDiffAt)).continuousAt
            have h2 : ContinuousAt (fun q : Euc4 => (WithLp.toLp 2 ![δ * q 2, δ * (q 3 - s_end)] : Euc 2)) z := by
              have hcd : ContDiff ℝ ∞ (fun q : Euc4 => (WithLp.toLp 2 ![δ * q 2, δ * (q 3 - s_end)] : Euc 2)) :=
                (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun i => match i with
                  | 0 => contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
                  | 1 => contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.sub contDiff_const))
              exact hcd.continuous.continuousAt
            exact euc4ToEuc2ProdCLE.symm.continuous.continuousAt.comp (h1.prodMk h2)
          have hR_ev : (fun q => H_eg (A q) - Φ_lin δ q) =ᶠ[𝓝 z]
              fun q => G_e (A q) + fderiv ℝ H_e 0 (A q - A_lin q) := by
            have hO1 : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < 21 / 8} :=
              isOpen_lt (continuous_norm.comp (continuous_fst.comp euc4ToEuc2ProdCLE.continuous)) continuous_const
            have hO2 : IsOpen {q : Euc4 | |q 3 - s_end| < 3 * ε} :=
              isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.sub continuous_const).abs) continuous_const
            have hO3 : ∀ᶠ q in 𝓝 z, ‖A q‖ < r_H / 2 := by
              have hltH : ‖A z‖ < r_H / 2 := lt_of_le_of_lt (hAz_norm.trans hδr.le) (lt_of_le_of_lt (min_le_right _ _) (by linarith))
              -- Actually `r_rem ≤ r_H / 2`, and `‖A z‖ ≤ δ * C_A < r_rem ≤ r_H / 2`!
              exact (hA_cont.norm).preimage_mem_nhds (isOpen_Iio.mem_nhds (lt_of_le_of_lt hAz_norm (lt_of_lt_of_le hδr (min_le_right _ _))))
            filter_upwards [hO1.mem_nhds hw_lt21, hO2.mem_nhds hlt3, hO3] with q hq1 hq2 hq3
            rw [hHeg_eq, Function.comp_apply, hsqH_id _ hq3.le, hΦlin_end q hq1.le hq2.le]
            have hAl_q : euc2ProdToEuc4 (δ • blendCapMap lam_e (euc4ToEuc2Prod q).1, WithLp.toLp 2 ![δ * q 2, δ * (q 3 - s_end)]) = A_lin q := by
              dsimp only [A_lin]; rw [hsqW_id _ hq1.le]
            rw [hAl_q, ← hHe_0, map_sub]; dsimp only [G_e]; abel
          -- Bound `‖R z‖ ≤ (η₁ C_A + M_H η₂) δ ≤ (η / (4 M_χ)) δ` and `‖fderiv R z‖ ≤ (η / (4 M_χ)) δ`!
          have hRz_bd : ‖H_eg (A z) - Φ_lin δ z‖ ≤ (η / (4 * M_χ)) * δ := by
            rw [hR_ev.eq_of_nhds]
            have h1 : ‖G_e (A z)‖ ≤ η₁ * (δ * C_A) := hGe_val.trans (mul_le_mul_of_nonneg_left hAz_norm hη₁_pos.le)
            have h2 : ‖fderiv ℝ H_e 0 (A z - A_lin z)‖ ≤ M_H * (η₂ * δ) :=
              ((fderiv ℝ H_e 0).le_opNorm _).trans (mul_le_mul hH_op hAdiff_n (norm_nonneg _) hMH_pos.le)
            have hη1_e : η₁ * (δ * C_A) = (η / (8 * M_χ)) * δ := by dsimp only [η₁]; field_simp [hMχ_pos.ne', (show (0 : ℝ) < C_A by positivity).ne']; ring
            have hη2_e : M_H * (η₂ * δ) ≤ (η / (8 * M_χ)) * δ := by
              have hle : η₂ ≤ η / (8 * M_χ * M_H) := min_le_right _ _
              calc M_H * (η₂ * δ) ≤ M_H * ((η / (8 * M_χ * M_H)) * δ) := by gcongr
                _ = (η / (8 * M_χ)) * δ := by field_simp [hMχ_pos.ne', hMH_pos.ne']; ring
            exact (norm_add_le _ _).trans (by linarith)
          have hR_fd_bd : ‖fderiv ℝ (fun q => H_eg (A q) - Φ_lin δ q) z‖ ≤ (η / (4 * M_χ)) * δ := by
            rw [hR_ev.fderiv_eq]
            have hA_d : DifferentiableAt ℝ A z := by
              have h1 := ((hcap_cd.contDiffAt ((isOpen_lt continuous_norm continuous_const).mem_nhds (lt_trans (hsqW_lt _) (by norm_num)))).comp z
                (hsqW_cd.contDiffAt.comp z (contDiff_fst.comp euc4ToEuc2ProdCLE.contDiff).contDiffAt)).differentiableAt (by simp)
              have h2 : DifferentiableAt ℝ (fun q : Euc4 => (WithLp.toLp 2 ![δ * q 2, δ * (q 3 - s_end)] : Euc 2)) z := by
                have hcd : ContDiff ℝ ∞ (fun q : Euc4 => (WithLp.toLp 2 ![δ * q 2, δ * (q 3 - s_end)] : Euc 2)) :=
                  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun i => match i with
                    | 0 => contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
                    | 1 => contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.sub contDiff_const))
                exact hcd.differentiable (by simp) z
              exact euc4ToEuc2ProdCLE.symm.differentiableAt.comp z (h1.prodMk h2)
            have hAlin_d : DifferentiableAt ℝ A_lin z := by
              have h1 := (((contDiffAt_blendCapMap (lam := lam_e) (lt_trans (hsqW_lt _) (by norm_num))).comp z
                (contDiffAt_const.prodMk (hsqW_cd.contDiffAt.comp z (contDiff_fst.comp euc4ToEuc2ProdCLE.contDiff).contDiffAt))).const_smul δ).differentiableAt (by simp)
              have h2 : DifferentiableAt ℝ (fun q : Euc4 => (WithLp.toLp 2 ![δ * q 2, δ * (q 3 - s_end)] : Euc 2)) z := by
                have hcd : ContDiff ℝ ∞ (fun q : Euc4 => (WithLp.toLp 2 ![δ * q 2, δ * (q 3 - s_end)] : Euc 2)) :=
                  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun i => match i with
                    | 0 => contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
                    | 1 => contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.sub contDiff_const))
                exact hcd.differentiable (by simp) z
              exact euc4ToEuc2ProdCLE.symm.differentiableAt.comp z (h1.prodMk h2)
            have hGe_d : DifferentiableAt ℝ G_e (A z) :=
              (hGe_cd.contDiffAt (Metric.isOpen_ball.mem_nhds
                (mem_ball_zero_iff.mpr (lt_of_le_of_lt (hAz_r.trans (min_le_right _ _)) (by linarith))))).differentiableAt (by simp)
            have hfd_tot : HasFDerivAt (fun q => G_e (A q) + fderiv ℝ H_e 0 (A q - A_lin q))
                ((fderiv ℝ G_e (A z)).comp (fderiv ℝ A z) + (fderiv ℝ H_e 0).comp (fderiv ℝ (fun q => A q - A_lin q) z)) z :=
              (hGe_d.hasFDerivAt.comp z hA_d.hasFDerivAt).add ((fderiv ℝ H_e 0).hasFDerivAt.comp z (hA_d.sub hAlin_d).hasFDerivAt)
            rw [hfd_tot.fderiv]
            have h1 : ‖(fderiv ℝ G_e (A z)).comp (fderiv ℝ A z)‖ ≤ η₁ * (C_A * δ) :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hGe_fd (A z) hAz_r) hA_fd (norm_nonneg _) hη₁_pos.le)
            have h2 : ‖(fderiv ℝ H_e 0).comp (fderiv ℝ (fun q => A q - A_lin q) z)‖ ≤ M_H * (η₂ * δ) :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hH_op hAdiff_fd (norm_nonneg _) hMH_pos.le)
            have hη1_e : η₁ * (C_A * δ) = (η / (8 * M_χ)) * δ := by dsimp only [η₁]; field_simp [hMχ_pos.ne', (show (0 : ℝ) < C_A by positivity).ne']; ring
            have hη2_e : M_H * (η₂ * δ) ≤ (η / (8 * M_χ)) * δ := by
              have hle : η₂ ≤ η / (8 * M_χ * M_H) := min_le_right _ _
              calc M_H * (η₂ * δ) ≤ M_H * ((η / (8 * M_χ * M_H)) * δ) := by gcongr
                _ = (η / (8 * M_χ)) * δ := by field_simp [hMχ_pos.ne', hMH_pos.ne']; ring
            exact (norm_add_le _ _).trans (by linarith)
          -- Multiply by `bump1D s_end (2 * ε) (q 3)`:
          have hb_bds := hbump_bds s_end (2 * ε) (z 3)
          have hMχ_ge1 : 1 ≤ M_χ := by dsimp only [M_χ]; linarith [norm_nonneg (deriv χ₋ t0d), norm_nonneg (deriv χ₊ t1d)]
          constructor
          · dsimp only [term]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb_bds.1]
            calc bump1D s_end (2 * ε) (z 3) * ‖H_eg (A z) - Φ_lin δ z‖
                ≤ 1 * ((η / (4 * M_χ)) * δ) := mul_le_mul hb_bds.2 hRz_bd (norm_nonneg _) zero_le_one
              _ ≤ (η / 2) * δ := by
                  have : η / (4 * M_χ) ≤ η / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
                  nlinarith
          · have hχ_fd : HasFDerivAt (fun q : Euc4 => bump1D s_end (2 * ε) (q 3))
                (deriv (bump1D s_end (2 * ε)) (z 3) • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)) z :=
              ((hbump_cd s_end (2 * ε)).differentiable (by simp) (z 3)).hasDerivAt.comp_hasFDerivAt z
                (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt
            have hR_d : DifferentiableAt ℝ (fun q => H_eg (A q) - Φ_lin δ q) z := by
              have h1 := ((hcap_cd.contDiffAt ((isOpen_lt continuous_norm continuous_const).mem_nhds (lt_trans (hsqW_lt _) (by norm_num)))).comp z
                (hsqW_cd.contDiffAt.comp z (contDiff_fst.comp euc4ToEuc2ProdCLE.contDiff).contDiffAt)).differentiableAt (by simp)
              have h2 : DifferentiableAt ℝ (fun q : Euc4 => (WithLp.toLp 2 ![δ * q 2, δ * (q 3 - s_end)] : Euc 2)) z := by
                have hcd : ContDiff ℝ ∞ (fun q : Euc4 => (WithLp.toLp 2 ![δ * q 2, δ * (q 3 - s_end)] : Euc 2)) :=
                  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun i => match i with
                    | 0 => contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
                    | 1 => contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.sub contDiff_const))
                exact hcd.differentiable (by simp) z
              have hA_d : DifferentiableAt ℝ A z := euc4ToEuc2ProdCLE.symm.differentiableAt.comp z (h1.prodMk h2)
              have hHeg_d : DifferentiableAt ℝ H_eg (A z) := by
                rw [hHeg_eq]; exact (hHe_cd.comp_contDiff hsqH_cd hsqH_lt).differentiable (by simp) (A z)
              exact (hHeg_d.comp z hA_d).sub ((hΦlin_cd δ).differentiable (by simp) z)
            have hfd_t := hχ_fd.smul hR_d.hasFDerivAt
            rw [hfd_t.fderiv]
            have hp3_op : ‖(EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4) : Euc4 →L[ℝ] ℝ)‖ ≤ 1 :=
              ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
                rw [one_mul]; exact PiLp.norm_apply_le v (3 : Fin 4)
            have h1 : ‖(deriv (bump1D s_end (2 * ε)) (z 3) • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).smulRight (H_eg (A z) - Φ_lin δ z)‖ ≤
                M_χ * ((η / (4 * M_χ)) * δ) := by
              rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs]
              calc |deriv (bump1D s_end (2 * ε)) (z 3)| * ‖(EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4) : Euc4 →L[ℝ] ℝ)‖ * ‖H_eg (A z) - Φ_lin δ z‖
                  ≤ (M_χ * 1) * ((η / (4 * M_χ)) * δ) := by gcongr
                _ = M_χ * ((η / (4 * M_χ)) * δ) := by ring
            have h2 : ‖bump1D s_end (2 * ε) (z 3) • fderiv ℝ (fun q => H_eg (A q) - Φ_lin δ q) z‖ ≤
                1 * ((η / (4 * M_χ)) * δ) := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb_bds.1]; exact mul_le_mul hb_bds.2 hR_fd_bd (norm_nonneg _) zero_le_one
            have hsum_e : M_χ * ((η / (4 * M_χ)) * δ) + 1 * ((η / (4 * M_χ)) * δ) ≤ (η / 2) * δ := by
              have hA1 : M_χ * ((η / (4 * M_χ)) * δ) = (η / 4) * δ := by field_simp [hMχ_pos.ne']
              have hA2 : 1 * ((η / (4 * M_χ)) * δ) ≤ (η / 4) * δ := by
                have : η / (4 * M_χ) ≤ η / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
                nlinarith
              linarith
            exact (norm_add_le _ _).trans (by linarith)
    -- Apply `hEnd` to both endpoints `-1` and `+1` and combine!
    have hE0 := hEnd (-1) H₀ H₀g hH₀_cd rfl hH₀_0
      (fun u hu => (Metric.mem_ball.mp (hr0_sub (mem_ball_zero_iff.mpr (lt_of_le_of_lt (hu.trans ((min_le_left _ _).trans (min_le_left _ _))) hr0_pos)))).le)
      lam₀ (cap₀ δ) (hcap₀_cd δ hδ) (hcap0_e δ hδ hδ0)
      (by have h := hw0v (mem_closedBall_zero_iff.mpr hw_52); rw [hsqW_id _ (hw_52.trans (by norm_num))] at h; dsimp only [M_bl]; linarith [norm_nonneg (fderiv ℝ (fun w => blendCapMap lam₀ (sqW w)) w0d), norm_nonneg (blendCapMap lam₁ (sqW w1v)), norm_nonneg (fderiv ℝ (fun w => blendCapMap lam₁ (sqW w)) w1d)])
      (by have h := hw0d (mem_closedBall_zero_iff.mpr hw_52); dsimp only [M_bl]; linarith [norm_nonneg (blendCapMap lam₀ (sqW w0v)), norm_nonneg (blendCapMap lam₁ (sqW w1v)), norm_nonneg (fderiv ℝ (fun w => blendCapMap lam₁ (sqW w)) w1d)])
      (by dsimp only [M_H]; linarith [norm_nonneg (fderiv ℝ H₁ 0)])
      (fun q hq1 hq2 => by simpa [sub_neg_eq_add] using hΦlin_bot δ q hq1 (by simpa [sub_neg_eq_add] using hq2))
      (by have h := ht0d (abs_le.mp (hz.2.2.trans (by linarith))); rw [Real.norm_eq_abs] at h; dsimp only [M_χ]; linarith [norm_nonneg (deriv χ₊ t1d)])
      (by norm_num)
    have hE1 := hEnd 1 H₁ H₁g hH₁_cd rfl hH₁_0
      (fun u hu => (Metric.mem_ball.mp (hr1_sub (mem_ball_zero_iff.mpr (lt_of_le_of_lt (hu.trans ((min_le_left _ _).trans (min_le_right _ _))) hr1_pos)))).le)
      lam₁ (cap₁ δ) (hcap₁_cd δ hδ) (hcap1_e δ hδ hδ1)
      (by have h := hw1v (mem_closedBall_zero_iff.mpr hw_52); rw [hsqW_id _ (hw_52.trans (by norm_num))] at h; dsimp only [M_bl]; linarith [norm_nonneg (blendCapMap lam₀ (sqW w0v)), norm_nonneg (fderiv ℝ (fun w => blendCapMap lam₀ (sqW w)) w0d), norm_nonneg (fderiv ℝ (fun w => blendCapMap lam₁ (sqW w)) w1d)])
      (by have h := hw1d (mem_closedBall_zero_iff.mpr hw_52); dsimp only [M_bl]; linarith [norm_nonneg (blendCapMap lam₀ (sqW w0v)), norm_nonneg (fderiv ℝ (fun w => blendCapMap lam₀ (sqW w)) w0d), norm_nonneg (blendCapMap lam₁ (sqW w1v))])
      (by dsimp only [M_H]; linarith [norm_nonneg (fderiv ℝ H₀ 0)])
      (fun q hq1 hq2 => hΦlin_top δ q hq1 hq2)
      (by have h := ht1d (abs_le.mp (hz.2.2.trans (by linarith))); rw [Real.norm_eq_abs] at h; dsimp only [M_χ]; linarith [norm_nonneg (deriv χ₋ t0d)])
      (by norm_num)
    have hterm0_cd : ContDiff ℝ ∞ (fun q : Euc4 => χ₋ (q 3) • (H₀g (euc2ProdToEuc4 (cap₀ δ (sqW (euc4ToEuc2Prod q).1), WithLp.toLp 2 ![δ * q 2, δ * (q 3 + 1)])) - Φ_lin δ q)) := by
      have hz2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
      have hz3 := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
      have hcap0_sq : ContDiff ℝ ∞ (fun q : Euc4 => cap₀ δ (sqW (euc4ToEuc2Prod q).1)) :=
        (hcap₀_cd δ hδ).comp_contDiff (hsqW_cd.comp (contDiff_fst.comp euc4ToEuc2ProdCLE.contDiff)) fun q => lt_trans (hsqW_lt _) (by norm_num)
      have hv : ContDiff ℝ ∞ (fun q : Euc4 => (WithLp.toLp 2 ![δ * q 2, δ * (q 3 + 1)] : Euc 2)) :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun i => match i with
          | 0 => contDiff_const.mul hz2 | 1 => contDiff_const.mul (hz3.add contDiff_const))
      exact ((hbump_cd (-1) (2 * ε)).comp hz3).smul ((hH₀g_cd.comp (euc4ToEuc2ProdCLE.symm.contDiff.comp (hcap0_sq.prodMk hv))).sub (hΦlin_cd δ))
    have hterm1_cd : ContDiff ℝ ∞ (fun q : Euc4 => χ₊ (q 3) • (H₁g (euc2ProdToEuc4 (cap₁ δ (sqW (euc4ToEuc2Prod q).1), WithLp.toLp 2 ![δ * q 2, δ * (q 3 - 1)])) - Φ_lin δ q)) := by
      have hz2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
      have hz3 := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
      have hcap1_sq : ContDiff ℝ ∞ (fun q : Euc4 => cap₁ δ (sqW (euc4ToEuc2Prod q).1)) :=
        (hcap₁_cd δ hδ).comp_contDiff (hsqW_cd.comp (contDiff_fst.comp euc4ToEuc2ProdCLE.contDiff)) fun q => lt_trans (hsqW_lt _) (by norm_num)
      have hv : ContDiff ℝ ∞ (fun q : Euc4 => (WithLp.toLp 2 ![δ * q 2, δ * (q 3 - 1)] : Euc 2)) :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun i => match i with
          | 0 => contDiff_const.mul hz2 | 1 => contDiff_const.mul (hz3.sub contDiff_const))
      exact ((hbump_cd 1 (2 * ε)).comp hz3).smul ((hH₁g_cd.comp (euc4ToEuc2ProdCLE.symm.contDiff.comp (hcap1_sq.prodMk hv))).sub (hΦlin_cd δ))
    have hfd_add : fderiv ℝ (E_tot δ) z =
        fderiv ℝ (fun q => χ₋ (q 3) • (H₀g (euc2ProdToEuc4 (cap₀ δ (sqW (euc4ToEuc2Prod q).1), WithLp.toLp 2 ![δ * q 2, δ * (q 3 + 1)])) - Φ_lin δ q)) z +
        fderiv ℝ (fun q => χ₊ (q 3) • (H₁g (euc2ProdToEuc4 (cap₁ δ (sqW (euc4ToEuc2Prod q).1), WithLp.toLp 2 ![δ * q 2, δ * (q 3 - 1)])) - Φ_lin δ q)) z :=
      fderiv_add (hterm0_cd.differentiable (by simp) z) (hterm1_cd.differentiable (by simp) z)
    refine ⟨(norm_add_le _ _).trans (by linarith [hE0.2.1, hE1.2.1]),
      by rw [hfd_add]; exact (norm_add_le _ _).trans (by linarith [hE0.2.2, hE1.2.2]),
      (by simpa [sub_neg_eq_add, hsqW_id _ (hw_52.trans (by norm_num))] using hE0.1).trans (min_le_right _ _),
      (by simpa [hsqW_id _ (hw_52.trans (by norm_num))] using hE1.1).trans (min_le_right _ _)⟩
  -- Step 10: Pick final `η_fin` and `δ₀ > 0` and verify ALL 6 conclusions!
  let η_fin : ℝ := min (c_lin / 4) (min (c_shaft / 8) (r_box / 4))
  have hηfin_pos : 0 < η_fin := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨δ_e, hδe_pos, hE_bd⟩ := hE_small η_fin hηfin_pos
  let M_box : ℝ := 1 + (L_all + M_B + 1) * (1 + L_all) + L_all * (2 * ε) + c₀ + c₁ + η_fin
  let δ₀ : ℝ := min (min δ_lin δ_e) (min (r_box / (4 * M_box)) (1 / (2 * (c₀ + c₁))))
  have hδ₀_pos : 0 < δ₀ := lt_min (lt_min hδlin_pos hδe_pos) (lt_min (by positivity) (by positivity))
  refine ⟨ε, δ₀, hε_pos, hε_le, hδ₀_pos, fun δ hδ hδ_le => ?_⟩
  have hδ_lin : δ ≤ δ_lin := hδ_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_e : δ ≤ δ_e := hδ_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_box : δ * M_box ≤ r_box / 4 := by
    have h1 : δ ≤ r_box / (4 * M_box) := hδ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hδ_sm : δ * (c₀ + c₁) ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * (c₀ + c₁)) := hδ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hΦ_eq_add : Φ_final δ = fun z => Φ_lin δ z + E_tot δ z := by
    funext z; dsimp only [Φ_final, E_tot]; abel
  have hEtot_cd : ContDiff ℝ ∞ (E_tot δ) := by
    have : E_tot δ = fun z => Φ_final δ z - Φ_lin δ z := by funext z; rw [hΦ_eq_add]; abel
    rw [this]; exact (hΦfin_cd δ hδ).sub (hΦlin_cd δ)
  refine ⟨Φ_final δ, hΦfin_cd δ hδ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Exact agreement with `H₀` on `|z 3 + 1| ≤ 2 ε`
    intro z hw hz2 hz3
    have hz_in : z ∈ B_cyl := ⟨hw, hz2, by
      have h := abs_le.mp hz3; exact abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hχ0 : χ₋ (z 3) = 1 := hbump_one (-1) (2 * ε) (by positivity) (z 3) (by simpa [sub_neg_eq_add] using hz3)
    have hχ1 : χ₊ (z 3) = 0 := hbump_zero 1 (2 * ε) (by positivity) (z 3) (by
      have := (abs_le.mp hz3).2; rw [abs_of_neg (by linarith)]; linarith)
    dsimp only [Φ_final]
    rw [hχ0, hχ1, one_smul, zero_smul, add_zero, add_sub_cancel, hsqW_id _ (hw.trans (by norm_num))]
    exact congrArg H₀ (hsqH_id _ (hE_bd δ hδ hδ_e z hz_in).2.2.1)
  · -- (2) Exact agreement with `H₁` on `|z 3 - 1| ≤ 2 ε`
    intro z hw hz2 hz3
    have hz_in : z ∈ B_cyl := ⟨hw, hz2, by
      have h := abs_le.mp hz3; exact abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hχ0 : χ₋ (z 3) = 0 := hbump_zero (-1) (2 * ε) (by positivity) (z 3) (by
      have := (abs_le.mp hz3).1; rw [sub_neg_eq_add, abs_of_pos (by linarith)]; linarith)
    have hχ1 : χ₊ (z 3) = 1 := hbump_one 1 (2 * ε) (by positivity) (z 3) hz3
    dsimp only [Φ_final]
    rw [hχ0, hχ1, zero_smul, one_smul, add_zero, add_sub_cancel, hsqW_id _ (hw.trans (by norm_num))]
    exact congrArg H₁ (hsqH_id _ (hE_bd δ hδ hδ_e z hz_in).2.2.2)
  · -- (3) Global injectivity on `B_cyl` via `hΦlin_cl` + MVT on convex `B_cyl`!
    intro z₁ hz₁ z₂ hz₂ hEq
    have hlin := hΦlin_cl δ hδ hδ_lin z₁ ⟨hz₁.1.trans (by norm_num), hz₁.2.1.trans (by linarith), hz₁.2.2.trans (by linarith)⟩
      z₂ ⟨hz₂.1.trans (by norm_num), hz₂.2.1.trans (by linarith), hz₂.2.2.trans (by linarith)⟩
    have hE_mv : ‖E_tot δ z₁ - E_tot δ z₂‖ ≤ (c_lin / 4) * δ * ‖z₁ - z₂‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le (f := E_tot δ)
        (fun z _ => hEtot_cd.differentiable (by simp) z)
        (fun z hz => (hE_bd δ hδ hδ_e z hz).2.1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hδ.le))
        hBcyl_conv hz₂ hz₁
    have hsub0 : (Φ_lin δ z₁ - Φ_lin δ z₂) + (E_tot δ z₁ - E_tot δ z₂) = 0 := by
      have : Φ_final δ z₁ - Φ_final δ z₂ = 0 := sub_eq_zero.mpr hEq
      rw [hΦ_eq_add] at this; dsimp only at this; rw [← this]; abel
    have heq_n : ‖Φ_lin δ z₁ - Φ_lin δ z₂‖ = ‖E_tot δ z₁ - E_tot δ z₂‖ := by
      have : Φ_lin δ z₁ - Φ_lin δ z₂ = -(E_tot δ z₁ - E_tot δ z₂) := eq_neg_of_add_eq_zero_left hsub0
      rw [this, norm_neg]
    have h0 : ‖z₁ - z₂‖ = 0 := by nlinarith [norm_nonneg (z₁ - z₂)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  · -- (4) Bijective `fderiv` at every `z ∈ B_cyl`!
    intro z hw hz2 hz3
    have hz_in : z ∈ B_cyl := ⟨hw, hz2, hz3⟩
    have hDlin_lb : ∀ v : Euc4, c_lin * δ * ‖v‖ ≤ ‖fderiv ℝ (Φ_lin δ) z v‖ := fun v => by
      have hfd := ((hΦlin_cd δ).differentiable (by simp) z).hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ => Φ_lin δ (z + t • v)) (fderiv ℝ (Φ_lin δ) z v) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) z).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
        simpa using hfd.comp_hasDerivAt (0 : ℝ) h1
      have htend : Tendsto (fun t : ℝ => ‖t⁻¹ • (Φ_lin δ (z + t • v) - Φ_lin δ z)‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖fderiv ℝ (Φ_lin δ) z v‖) :=
        ((hasDerivAt_iff_tendsto_slope.mp hline).mono_left (nhdsWithin_mono 0 fun t ht => ne_of_gt ht)).norm.congr fun t => by
          simp [slope_def_module]
      have hev_in : ∀ᶠ t in 𝓝[>] (0 : ℝ), z + t • v ∈ B_wide := by
        have hopen : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < 21 / 8 ∧ |q 2| < 3 * ε ∧ |q 3| < 1 + 3 * ε} :=
          (isOpen_lt (continuous_norm.comp (continuous_fst.comp euc4ToEuc2ProdCLE.continuous)) continuous_const).inter
            ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.abs) continuous_const).inter
             (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs) continuous_const))
        have hcont : ContinuousAt (fun t : ℝ => z + t • v) 0 := (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
        have h0 : z + (0 : ℝ) • v ∈ {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < 21 / 8 ∧ |q 2| < 3 * ε ∧ |q 3| < 1 + 3 * ε} := by
          rw [zero_smul, add_zero]; exact ⟨by linarith, by linarith, by linarith⟩
        filter_upwards [(hcont.preimage_mem_nhds (hopen.mem_nhds h0)).filter_mono nhdsWithin_le_nhds] with t ht
        exact ⟨ht.1.le, ht.2.1.le, ht.2.2.le⟩
      refine ge_of_tendsto htend ?_
      filter_upwards [hev_in, self_mem_nhdsWithin] with t ht ht_pos
      have hz_w : z ∈ B_wide := ⟨hw.trans (by norm_num), hz2.trans (by linarith), hz3.trans (by linarith)⟩
      have hcl := hΦlin_cl δ hδ hδ_lin (z + t • v) ht z hz_w
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos] at hcl
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht_pos]
      rw [le_inv_mul_iff₀ ht_pos]; linarith
    have hinj : Function.Injective (fderiv ℝ (Φ_final δ) z) := by
      rw [injective_iff_map_eq_zero]; intro v hv
      have hfd_add : fderiv ℝ (Φ_final δ) z = fderiv ℝ (Φ_lin δ) z + fderiv ℝ (E_tot δ) z := by
        rw [hΦ_eq_add]; exact fderiv_add ((hΦlin_cd δ).differentiable (by simp) z) (hEtot_cd.differentiable (by simp) z)
      rw [hfd_add, ContinuousLinearMap.add_apply] at hv
      have heq_n : ‖fderiv ℝ (Φ_lin δ) z v‖ = ‖fderiv ℝ (E_tot δ) z v‖ := by
        rw [eq_neg_of_add_eq_zero_left hv, norm_neg]
      have hE_v : ‖fderiv ℝ (E_tot δ) z v‖ ≤ (c_lin / 4) * δ * ‖v‖ :=
        ((fderiv ℝ (E_tot δ) z).le_opNorm v).trans (mul_le_mul_of_nonneg_right
          ((hE_bd δ hδ hδ_e z hz_in).2.1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hδ.le)) (norm_nonneg v))
      have h0 : ‖v‖ = 0 := by nlinarith [hDlin_lb v, norm_nonneg v]
      exact norm_eq_zero.mp h0
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  · -- (5) Box containment (`‖X‖ < r_box`, `|Y₀| < r_box`, `|Y₁| < 1 + r_box`)!
    intro z hw hz2 hz3
    have hz_in : z ∈ B_cyl := ⟨hw, hz2, hz3⟩
    have hx3_2 : |z 3| ≤ 2 := hz3.trans (by linarith)
    have hE_z : ‖E_tot δ z‖ ≤ η_fin * δ := (hE_bd δ hδ hδ_e z hz_in).1
    have hX_lin : ‖(euc4ToEuc2Prod (Φ_lin δ z)).1‖ ≤ δ * (L_all + M_B + 1) := by
      have h1 : (euc4ToEuc2Prod (Φ_lin δ z)).1 = δ • (P_x (z 3) (blendCapMap (lamPath (z 3)) (euc4ToEuc2Prod z).1) + z 2 • Bx_x (z 3) + γB (z 3)) := by
        dsimp only [Φ_lin]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hsqW_id _ (hw.trans (by norm_num))]
      rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
      refine mul_le_mul_of_nonneg_left ?_ hδ.le
      have hval := (hLall_val (z 3) (euc4ToEuc2Prod z).1 hx3_2 (hw.trans (by norm_num))).2.1
      have hBx : ‖z 2 • Bx_x (z 3)‖ ≤ 2 * ε * (‖Bx₀‖ + ‖Bx₁‖) := by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul hz2 (hBx_bd (z 3)) (norm_nonneg _) (by positivity)
      have hγ := hγB_bd (z 3)
      have h4ε : 4 * ε ≤ 1 := by linarith
      exact ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)).trans (by dsimp only [M_B]; nlinarith [norm_nonneg Bx₀, norm_nonneg Bx₁, norm_nonneg Bt₀, norm_nonneg Bt₁])
    have hK_le := (hLall_val (z 3) (euc4ToEuc2Prod z).1 hx3_2 (hw.trans (by norm_num))).2.2.1
    have ha_le := (hLall_val (z 3) (euc4ToEuc2Prod z).1 hx3_2 (hw.trans (by norm_num))).2.2.2.1
    have hb_le := (hLall_val (z 3) (euc4ToEuc2Prod z).1 hx3_2 (hw.trans (by norm_num))).2.2.2.2
    have hY0_lin : |(Φ_lin δ z) 2| ≤ δ * (L_all * (L_all + M_B + 1) + L_all * (2 * ε)) := by
      have h1 : (Φ_lin δ z) 2 = (K_x (z 3) (euc4ToEuc2Prod (Φ_lin δ z)).1) 0 + δ * (a_x (z 3) * z 2) := by
        dsimp only [Φ_lin]; simp [euc4ToEuc2Prod, euc2ProdToEuc4]
      rw [h1]
      have hK0 : |(K_x (z 3) (euc4ToEuc2Prod (Φ_lin δ z)).1) 0| ≤ L_all * (δ * (L_all + M_B + 1)) := by
        calc |(K_x (z 3) (euc4ToEuc2Prod (Φ_lin δ z)).1) 0|
            ≤ ‖K_x (z 3) (euc4ToEuc2Prod (Φ_lin δ z)).1‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le _ (0 : Fin 2)
          _ ≤ ‖K_x (z 3)‖ * ‖(euc4ToEuc2Prod (Φ_lin δ z)).1‖ := (K_x (z 3)).le_opNorm _
          _ ≤ L_all * (δ * (L_all + M_B + 1)) := by gcongr
      have ha0' : |δ * (a_x (z 3) * z 2)| ≤ δ * (L_all * (2 * ε)) := by
        rw [abs_mul, abs_mul, abs_of_pos hδ]; gcongr
      exact (abs_add_le _ _).trans (by linarith)
    have hζ_bd : |neckHeightReparam δ c₀ c₁ (z 3)| ≤ 1 + δ * (c₀ + c₁) := by
      have hmono := strictMono_neckHeightReparam hδ hc₀ hc₁ hδ_sm
      have hlo : neckHeightReparam δ c₀ c₁ (-1 - 2 * ε) ≤ neckHeightReparam δ c₀ c₁ (z 3) :=
        hmono.monotone (by linarith [(abs_le.mp hz3).1])
      have hhi : neckHeightReparam δ c₀ c₁ (z 3) ≤ neckHeightReparam δ c₀ c₁ (1 + 2 * ε) :=
        hmono.monotone (by linarith [(abs_le.mp hz3).2])
      rw [neckHeightReparam_of_le δ c₀ c₁ (by linarith)] at hlo
      rw [neckHeightReparam_of_ge δ c₀ c₁ (by linarith)] at hhi
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hY1_lin : |(Φ_lin δ z) 3| ≤ 1 + δ * (c₀ + c₁ + L_all * (L_all + M_B + 1) + L_all * (2 * ε)) := by
      have h1 : (Φ_lin δ z) 3 = (K_x (z 3) (euc4ToEuc2Prod (Φ_lin δ z)).1) 1 + (neckHeightReparam δ c₀ c₁ (z 3) + δ * (b_x (z 3) * z 2)) := by
        dsimp only [Φ_lin]; simp [euc4ToEuc2Prod, euc2ProdToEuc4]
      rw [h1]
      have hK1 : |(K_x (z 3) (euc4ToEuc2Prod (Φ_lin δ z)).1) 1| ≤ L_all * (δ * (L_all + M_B + 1)) := by
        calc |(K_x (z 3) (euc4ToEuc2Prod (Φ_lin δ z)).1) 1|
            ≤ ‖K_x (z 3) (euc4ToEuc2Prod (Φ_lin δ z)).1‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le _ (1 : Fin 2)
          _ ≤ ‖K_x (z 3)‖ * ‖(euc4ToEuc2Prod (Φ_lin δ z)).1‖ := (K_x (z 3)).le_opNorm _
          _ ≤ L_all * (δ * (L_all + M_B + 1)) := by gcongr
      have hb0' : |δ * (b_x (z 3) * z 2)| ≤ δ * (L_all * (2 * ε)) := by
        rw [abs_mul, abs_mul, abs_of_pos hδ]; gcongr
      exact ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans (by linarith)
    have hE_X : ‖(euc4ToEuc2Prod (E_tot δ z)).1‖ ≤ η_fin * δ := by
      have hsq : ‖(euc4ToEuc2Prod (E_tot δ z)).1‖ ^ 2 ≤ ‖E_tot δ z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg ((E_tot δ z) 2), sq_nonneg ((E_tot δ z) 3)]
      have : ‖(euc4ToEuc2Prod (E_tot δ z)).1‖ ≤ ‖E_tot δ z‖ := by nlinarith [norm_nonneg (euc4ToEuc2Prod (E_tot δ z)).1, norm_nonneg (E_tot δ z)]
      exact this.trans hE_z
    have hE_2 : |(E_tot δ z) 2| ≤ η_fin * δ := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (E_tot δ z) (2 : Fin 4)).trans hE_z
    have hE_3 : |(E_tot δ z) 3| ≤ η_fin * δ := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (E_tot δ z) (3 : Fin 4)).trans hE_z
    rw [hΦ_eq_add]; dsimp only
    refine ⟨?_, ?_, ?_⟩
    · have hadd : (euc4ToEuc2Prod (Φ_lin δ z + E_tot δ z)).1 = (euc4ToEuc2Prod (Φ_lin δ z)).1 + (euc4ToEuc2Prod (E_tot δ z)).1 := by
        ext i; fin_cases i <;> rfl
      rw [hadd]
      calc ‖(euc4ToEuc2Prod (Φ_lin δ z)).1 + (euc4ToEuc2Prod (E_tot δ z)).1‖
          ≤ ‖(euc4ToEuc2Prod (Φ_lin δ z)).1‖ + ‖(euc4ToEuc2Prod (E_tot δ z)).1‖ := norm_add_le _ _
        _ ≤ δ * (L_all + M_B + 1) + η_fin * δ := add_le_add hX_lin hE_X
        _ ≤ δ * M_box := by dsimp only [M_box]; nlinarith
        _ < r_box := by linarith
    · change |(Φ_lin δ z) 2 + (E_tot δ z) 2| < r_box
      calc |(Φ_lin δ z) 2 + (E_tot δ z) 2| ≤ |(Φ_lin δ z) 2| + |(E_tot δ z) 2| := abs_add_le _ _
        _ ≤ δ * (L_all * (L_all + M_B + 1) + L_all * (2 * ε)) + η_fin * δ := add_le_add hY0_lin hE_2
        _ ≤ δ * M_box := by dsimp only [M_box]; nlinarith
        _ < r_box := by linarith
    · change |(Φ_lin δ z) 3 + (E_tot δ z) 3| < 1 + r_box
      calc |(Φ_lin δ z) 3 + (E_tot δ z) 3| ≤ |(Φ_lin δ z) 3| + |(E_tot δ z) 3| := abs_add_le _ _
        _ ≤ 1 + δ * (c₀ + c₁ + L_all * (L_all + M_B + 1) + L_all * (2 * ε)) + η_fin * δ := add_le_add hY1_lin hE_3
        _ ≤ 1 + δ * M_box := by dsimp only [M_box]; nlinarith
        _ < 1 + r_box := by linarith
  · -- (6) Shaft avoids `{X = 0}`!
    intro z hw_lo hw_hi hz2 hz3
    have hz_in : z ∈ B_cyl := ⟨hw_hi, hz2, hz3⟩
    have hsh_in : (z 3, (euc4ToEuc2Prod z).1) ∈ K_sh := ⟨abs_le.mp (hz3.trans (by linarith)), hw_lo, hw_hi⟩
    have hP_ge : c_shaft ≤ ‖P_x (z 3) (blendCapMap (lamPath (z 3)) (euc4ToEuc2Prod z).1)‖ := hp_sh_min hsh_in
    have hX_lin_ge : (7 / 8) * c_shaft * δ ≤ ‖(euc4ToEuc2Prod (Φ_lin δ z)).1‖ := by
      have h1 : (euc4ToEuc2Prod (Φ_lin δ z)).1 = δ • (P_x (z 3) (blendCapMap (lamPath (z 3)) (euc4ToEuc2Prod z).1) + (z 2 • Bx_x (z 3) + γB (z 3))) := by
        dsimp only [Φ_lin]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hsqW_id _ (hw_hi.trans (by norm_num)), add_assoc]
      rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
      have htri : ‖P_x (z 3) (blendCapMap (lamPath (z 3)) (euc4ToEuc2Prod z).1)‖ - ‖z 2 • Bx_x (z 3) + γB (z 3)‖ ≤
          ‖P_x (z 3) (blendCapMap (lamPath (z 3)) (euc4ToEuc2Prod z).1) + (z 2 • Bx_x (z 3) + γB (z 3))‖ := by
        have := norm_add_le (P_x (z 3) (blendCapMap (lamPath (z 3)) (euc4ToEuc2Prod z).1) + (z 2 • Bx_x (z 3) + γB (z 3))) (-(z 2 • Bx_x (z 3) + γB (z 3)))
        rw [add_neg_cancel_right, norm_neg] at this; linarith
      have hsm := hBxγ_small (z 2) (z 3) hz2
      nlinarith
    have hE_X : ‖(euc4ToEuc2Prod (E_tot δ z)).1‖ ≤ (c_shaft / 8) * δ := by
      have hsq : ‖(euc4ToEuc2Prod (E_tot δ z)).1‖ ^ 2 ≤ ‖E_tot δ z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg ((E_tot δ z) 2), sq_nonneg ((E_tot δ z) 3)]
      have hle : ‖(euc4ToEuc2Prod (E_tot δ z)).1‖ ≤ ‖E_tot δ z‖ := by nlinarith [norm_nonneg (euc4ToEuc2Prod (E_tot δ z)).1, norm_nonneg (E_tot δ z)]
      exact hle.trans ((hE_bd δ hδ hδ_e z hz_in).1.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hδ.le))
    rw [hΦ_eq_add]; dsimp only
    intro h0
    have hadd : (euc4ToEuc2Prod (Φ_lin δ z + E_tot δ z)).1 = (euc4ToEuc2Prod (Φ_lin δ z)).1 + (euc4ToEuc2Prod (E_tot δ z)).1 := by
      ext i; fin_cases i <;> rfl
    rw [hadd] at h0
    have heq : ‖(euc4ToEuc2Prod (Φ_lin δ z)).1‖ = ‖(euc4ToEuc2Prod (E_tot δ z)).1‖ := by
      rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
    nlinarith

end Part4EuclideanNeckBlend

end Poincare4DModern.Outer
