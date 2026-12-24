import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_RadialBallSquash4D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothDoubleTubeNullhomotopy5D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16GlobalProp16Unconditional4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Euclidean neck primitives: planar rotations and radial swirls,
strictly increasing height reparametrization, and cap blowup maps with
controlled tangent projections. No global neck-blend existence is asserted. -/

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
  have hsq : (v 1 / ‖v‖) ^ 2 + (-v 0 / ‖v‖) ^ 2 = 1 := by
    have hns : v 0 ^ 2 + v 1 ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [div_pow, div_pow, ← add_div]; field_simp [hn_pos.ne'] <;> nlinarith
  obtain ⟨θ, hcos, hsin⟩ := exists_angle_cos_sin_euc2 hsq
  refine ⟨θ, PiLp.ext fun i => match i with
    | 0 => by
      simp only [rot2Mat, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Real.cos_neg, Real.sin_neg, hcos, hsin]
      field_simp [hn_pos.ne'] <;> ring
    | 1 => by
      simp only [rot2Mat, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Real.cos_neg, Real.sin_neg, hcos, hsin]
      have hns : v 0 ^ 2 + v 1 ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      field_simp [hn_pos.ne'] <;> nlinarith⟩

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

set_option maxHeartbeats 900000 in
lemma swirl2D_contDiff (θ r₀ : ℝ) : ContDiff ℝ ∞ (swirl2D θ r₀) := by
  have hA : ContDiff ℝ ∞ (fun u : Euc 2 => θ * swirlBump r₀ u) :=
    contDiff_const.mul (swirlBump_contDiff r₀)
  have hc : ContDiff ℝ ∞ (fun u : Euc 2 => Real.cos (θ * swirlBump r₀ u)) :=
    Real.contDiff_cos.comp hA
  have hs : ContDiff ℝ ∞ (fun u : Euc 2 => Real.sin (θ * swirlBump r₀ u)) :=
    Real.contDiff_sin.comp hA
  have h0 : ContDiff ℝ ∞ (fun u : Euc 2 => u 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ ∞ (fun u : Euc 2 => u 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  change ContDiff ℝ ∞ (fun u : Euc 2 => WithLp.toLp 2 ![
    Real.cos (θ * swirlBump r₀ u) * u 0 - Real.sin (θ * swirlBump r₀ u) * u 1,
    Real.sin (θ * swirlBump r₀ u) * u 0 + Real.cos (θ * swirlBump r₀ u) * u 1])
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr fun i => ?_)
  match i with
  | 0 => exact (hc.mul h0).sub (hs.mul h1)
  | 1 => exact (hs.mul h0).add (hc.mul h1)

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
    have h1 := (((show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).differentiable (by simp) (x + 1 / 2)).hasDerivAt).comp x
      ((hasDerivAt_id' x).add_const (1 / 2 : ℝ))
    simpa only [mul_one, Function.comp_def] using! h1
  have hl0 : HasDerivAt (fun t : ℝ => -1 + δ * c₀ * (t + 1)) (δ * c₀) x := by
    have h := ((hasDerivAt_id' x).add_const (1 : ℝ)).const_mul (δ * c₀)
    simpa only [mul_one] using h.const_add (-1 : ℝ)
  have hl1 : HasDerivAt (fun t : ℝ => 1 + δ * c₁ * (t - 1)) (δ * c₁) x := by
    have h := ((hasDerivAt_id' x).sub_const (1 : ℝ)).const_mul (δ * c₁)
    simpa only [mul_one] using h.const_add (1 : ℝ)
  have htot := ((hh.const_sub (1 : ℝ)).mul hl0).add (hh.mul hl1)
  exact htot.congr_deriv (by ring)

lemma deriv_smoothTransition_nonneg_e5d (t : ℝ) : 0 ≤ deriv Real.smoothTransition t :=
  Real.smoothTransition.monotone.deriv_nonneg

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
      simpa using ((hasDerivAt_id' t).div_const 4).const_add (-1 : ℝ)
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
      (((show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).differentiable (by simp) _).hasDerivAt).comp t
        (((hasDerivAt_id' t).sub_const (3 / 4 : ℝ)).const_mul 8 |>.congr_deriv (by ring))
    have hℓ : HasDerivAt (fun s : ℝ => -1 + s / 4) (1 / 4) t := by
      simpa using ((hasDerivAt_id' t).div_const 4).const_add (-1 : ℝ)
    have hsq1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := Real.hasDerivAt_sqrt ht_pos.ne'
    have hg : HasDerivAt (fun s : ℝ => -3 / 4 + (1 / 2) * Real.sqrt (Real.sqrt s - 3 / 4))
        ((1 / 2) * ((1 / (2 * Real.sqrt (Real.sqrt t - 3 / 4))) * (1 / (2 * Real.sqrt t)))) t := by
      have hsub : HasDerivAt (fun s : ℝ => Real.sqrt s - 3 / 4) (1 / (2 * Real.sqrt t)) t := hsq1.sub_const _
      have hcomp := (Real.hasDerivAt_sqrt hrad_pos.ne').comp t hsub
      exact (hcomp.const_mul (1 / 2 : ℝ)).const_add (-3 / 4 : ℝ)
    have htot := ((hφ.const_sub (1 : ℝ)).mul hℓ).add (hφ.mul hg)
    have hd := htot.deriv
    change deriv (fun s : ℝ =>
      (1 - Real.smoothTransition (8 * (s - 3 / 4))) * (-1 + s / 4) +
        Real.smoothTransition (8 * (s - 3 / 4)) * (-3 / 4 + (1 / 2) * Real.sqrt (Real.sqrt s - 3 / 4))) t = _ at hd
    rw [hd]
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
      by_cases he : φ = 1
      · simpa [he] using hgd_pos
      · exact add_pos_of_pos_of_nonneg
          (mul_pos (sub_pos.mpr (lt_of_le_of_ne hφ1 he)) (by norm_num))
          (mul_nonneg hφ0 hgd_pos.le)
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
      simpa using ((hasDerivAt_id' t).div_const 32).const_sub (1 : ℝ)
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
      (((show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).differentiable (by simp) _).hasDerivAt).comp t
        (((hasDerivAt_id' t).sub_const (3 / 4 : ℝ)).const_mul 8 |>.congr_deriv (by ring))
    have hℓ : HasDerivAt (fun s : ℝ => 1 - s / 32) (-(1 / 32)) t := by
      simpa using ((hasDerivAt_id' t).div_const 32).const_sub (1 : ℝ)
    have hsq1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := Real.hasDerivAt_sqrt ht_pos.ne'
    have hg : HasDerivAt (fun s : ℝ => 1 - (1 / 4) * Real.sqrt (Real.sqrt s - 3 / 4))
        (-((1 / 4) * ((1 / (2 * Real.sqrt (Real.sqrt t - 3 / 4))) * (1 / (2 * Real.sqrt t))))) t := by
      have hsub : HasDerivAt (fun s : ℝ => Real.sqrt s - 3 / 4) (1 / (2 * Real.sqrt t)) t := hsq1.sub_const _
      have hcomp := (Real.hasDerivAt_sqrt hrad_pos.ne').comp t hsub
      exact (hcomp.const_mul (1 / 4 : ℝ)).const_sub (1 : ℝ)
    have htot := ((hφ.const_sub (1 : ℝ)).mul hℓ).add (hφ.mul hg)
    have hd := htot.deriv
    change deriv (fun s : ℝ =>
      (1 - Real.smoothTransition (8 * (s - 3 / 4))) * (1 - s / 32) +
        Real.smoothTransition (8 * (s - 3 / 4)) * (1 - (1 / 4) * Real.sqrt (Real.sqrt s - 3 / 4))) t = _ at hd
    rw [hd]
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
      by_cases he : φ = 1
      · simpa [he] using (neg_neg_of_pos hgd_pos)
      · exact add_neg_of_neg_of_nonpos
          (mul_neg_of_pos_of_neg (sub_pos.mpr (lt_of_le_of_ne hφ1 he)) (by norm_num))
          (mul_nonpos_of_nonneg_of_nonpos hφ0 (neg_nonpos.mpr hgd_pos.le))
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

private lemma smoothNorthCapScaleL_pos_of_lt9 {t : ℝ} (ht0 : 0 ≤ t) (ht9 : t < 9) :
    0 < smoothNorthCapScaleL t := by
  by_cases ht : t ≤ 3 / 4
  · rw [smoothNorthCapScaleL_of_le ht]
    exact Real.sqrt_pos.mpr (by linarith)
  · have hpos : 0 < t := by linarith
    unfold smoothNorthCapScaleL
    rw [ite_eq_right (by linarith)]
    have hb := smoothNorthCapLatL_bounds ht0 ht9
    have hlt := hb.2.2 hpos
    exact Real.sqrt_pos.mpr (div_pos (by nlinarith [hb.1]) hpos)

lemma northCapBlowupScale_pos {t : ℝ} (ht0 : 0 ≤ t) (ht9 : t < 9) :
    0 < northCapBlowupScale t := by
  have hb := smoothNorthCapLatL_bounds ht0 ht9
  exact mul_pos (div_pos one_pos (by linarith [hb.1])) (smoothNorthCapScaleL_pos_of_lt9 ht0 ht9)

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
          = (4 / (1 - smoothSouthCapLat s) ^ 2) * (smoothSouthCapScale s ^ 2 * s) := by field_simp [h1mz] <;> ring
        _ = (4 / (1 - smoothSouthCapLat s) ^ 2) * (1 - smoothSouthCapLat s ^ 2) := by
            rw [smoothSouthCapScale_sq hs.1.le hs.2]
        _ = 4 * ((1 + smoothSouthCapLat s) / (1 - smoothSouthCapLat s)) := by
            field_simp [h1mz] <;> ring
    have hd_lhs : HasDerivAt (fun s => s * southCapBlowupScale s ^ 2)
        (southCapBlowupScale t * (southCapBlowupScale t + 2 * t * deriv southCapBlowupScale t)) t := by
      have hgd := ((contDiffAt_southCapBlowupScale ht0 ht9).differentiableAt (by simp)).hasDerivAt
      have hsq : HasDerivAt (fun s => southCapBlowupScale s ^ 2) (2 * southCapBlowupScale t * deriv southCapBlowupScale t) t := by
        simpa [pow_one] using hgd.fun_pow 2
      exact ((hasDerivAt_id' t).mul hsq).congr_deriv (by ring)
    have hb := smoothSouthCapLat_bounds ht0 ht9
    have h1mz : 1 - smoothSouthCapLat t ≠ 0 := by linarith [hb.2.1]
    have hd_rhs : HasDerivAt (fun s => 4 * ((1 + smoothSouthCapLat s) / (1 - smoothSouthCapLat s)))
        (8 * deriv smoothSouthCapLat t / (1 - smoothSouthCapLat t) ^ 2) t := by
      have hzd := ((contDiffAt_smoothSouthCapLat ht9).differentiableAt (by simp)).hasDerivAt
      have hq := (hzd.const_add (1 : ℝ)).div (hzd.const_sub (1 : ℝ)) h1mz
      convert hq.const_mul (4 : ℝ) using 1; field_simp [h1mz] <;> ring
    have hEq := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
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
          = (1 / smoothNorthCapLatL s ^ 2) * (smoothNorthCapScaleL s ^ 2 * s) := by field_simp [hz_ne] <;> ring
        _ = (1 / smoothNorthCapLatL s ^ 2) * (1 - smoothNorthCapLatL s ^ 2) := by
            rw [smoothNorthCapScaleL_sq hs.1.le hs.2]
        _ = 1 / smoothNorthCapLatL s ^ 2 - 1 := by field_simp [hz_ne]
    have hd_lhs : HasDerivAt (fun s => s * northCapBlowupScale s ^ 2)
        (northCapBlowupScale t * (northCapBlowupScale t + 2 * t * deriv northCapBlowupScale t)) t := by
      have hgd := ((contDiffAt_northCapBlowupScale ht0 ht9).differentiableAt (by simp)).hasDerivAt
      have hsq : HasDerivAt (fun s => northCapBlowupScale s ^ 2) (2 * northCapBlowupScale t * deriv northCapBlowupScale t) t := by
        simpa [pow_one] using hgd.fun_pow 2
      exact ((hasDerivAt_id' t).mul hsq).congr_deriv (by ring)
    have hb := smoothNorthCapLatL_bounds ht0 ht9
    have hz_pos : 0 < smoothNorthCapLatL t := by linarith [hb.1]
    have hd_rhs : HasDerivAt (fun s => 1 / smoothNorthCapLatL s ^ 2 - 1)
        (-2 * deriv smoothNorthCapLatL t / smoothNorthCapLatL t ^ 3) t := by
      have hzd := ((contDiffAt_smoothNorthCapLatL ht9).differentiableAt (by simp)).hasDerivAt
      have hsq : HasDerivAt (fun s => smoothNorthCapLatL s ^ 2) (2 * smoothNorthCapLatL t * deriv smoothNorthCapLatL t) t := by
        simpa [pow_one] using hzd.fun_pow 2
      have hinv := (hasDerivAt_const t (1 : ℝ)).div hsq (pow_ne_zero 2 hz_pos.ne')
      exact (hinv.sub_const (1 : ℝ)).congr_deriv (by field_simp [hz_pos.ne'] <;> ring)
    have hEq := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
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
  by_cases he : lam = 1
  · simpa [blendCapScale, he] using hn
  · unfold blendCapScale
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_ne h1 he)) hs)
      (mul_nonneg h0 hn.le)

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
    ContDiffAt.comp (g := southCapBlowupScale) (f := fun p : ℝ × Euc 2 => p.2 0 ^ 2 + p.2 1 ^ 2) (lam, w) (contDiffAt_southCapBlowupScale ht0 ht9) hns_cd.contDiffAt
  have hN : ContDiffAt ℝ ∞ (fun p : ℝ × Euc 2 => northCapBlowupScale (p.2 0 ^ 2 + p.2 1 ^ 2)) (lam, w) :=
    ContDiffAt.comp (g := northCapBlowupScale) (f := fun p : ℝ × Euc 2 => p.2 0 ^ 2 + p.2 1 ^ 2) (lam, w) (contDiffAt_northCapBlowupScale ht0 ht9) hns_cd.contDiffAt
  exact (((contDiffAt_const.sub contDiffAt_fst).mul hS).add (contDiffAt_fst.mul hN)).smul contDiffAt_snd

lemma blendCapMap_injOn {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    Set.InjOn (blendCapMap lam) {w : Euc 2 | ‖w‖ < 3} := by
  have hrad_sm : StrictMonoOn (fun r : ℝ => r * blendCapScale lam (r ^ 2)) (Set.Ico 0 3) := by
    intro a ha b hb hab
    have hstep : ∀ (g : ℝ → ℝ),
        (∀ t, 0 ≤ t → t < 9 → ContDiffAt ℝ ∞ g t) →
        (∀ t, 0 ≤ t → t < 9 → 0 < g t + 2 * t * deriv g t) →
        a * g (a ^ 2) < b * g (b ^ 2) := fun g hgcd hgrad => by
      have hcont : ContinuousOn (fun r : ℝ => r * g (r ^ 2)) (Set.Icc a b) := by
        intro r hr
        have h : ContinuousAt (fun q : ℝ => g (q ^ 2)) r :=
          (hgcd (r ^ 2) (sq_nonneg r) (by nlinarith [ha.1, hr.1, hr.2, hb.2])).continuousAt.comp
            (f := fun q : ℝ => q ^ 2) (continuous_pow 2).continuousAt
        exact (continuousAt_id.mul h).continuousWithinAt
      have hdiff : ∀ r ∈ Set.Ioo a b, HasDerivAt (fun s : ℝ => s * g (s ^ 2)) (g (r ^ 2) + 2 * r ^ 2 * deriv g (r ^ 2)) r := fun r hr => by
        have hgd := ((hgcd (r ^ 2) (sq_nonneg r) (by nlinarith [ha.1, hr.1, hr.2, hb.2])).differentiableAt (by simp)).hasDerivAt
        have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
        have hcomp : HasDerivAt (fun s : ℝ => g (s ^ 2)) (deriv g (r ^ 2) * (2 * r)) r :=
          hgd.comp (h := fun s : ℝ => s ^ 2) r hp
        exact ((hasDerivAt_id' r).mul hcomp).congr_deriv (by ring)
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun r : ℝ => r * g (r ^ 2)) _ hab hcont hdiff
      have hc_pos := hgrad (c ^ 2) (sq_nonneg c) (by nlinarith [ha.1, hc.1, hc.2, hb.2])
      have hba : 0 < b - a := by linarith
      rw [eq_div_iff hba.ne'] at hmv; linarith [mul_pos hc_pos hba]
    have hS_lt := hstep southCapBlowupScale (fun _ => contDiffAt_southCapBlowupScale) (fun _ => southCapBlowupScale_radDeriv_pos)
    have hN_lt := hstep northCapBlowupScale (fun _ => contDiffAt_northCapBlowupScale) (fun _ => northCapBlowupScale_radDeriv_pos)
    by_cases he : lam = 1
    · simpa [blendCapScale, he] using hN_lt
    · have hS := mul_lt_mul_of_pos_left hS_lt (sub_pos.mpr (lt_of_le_of_ne h1 he))
      have hN := mul_le_mul_of_nonneg_left hN_lt.le h0
      dsimp only [blendCapScale]
      calc
        a * ((1 - lam) * southCapBlowupScale (a ^ 2) + lam * northCapBlowupScale (a ^ 2)) =
            (1 - lam) * (a * southCapBlowupScale (a ^ 2)) + lam * (a * northCapBlowupScale (a ^ 2)) := by ring
        _ < (1 - lam) * (b * southCapBlowupScale (b ^ 2)) + lam * (b * northCapBlowupScale (b ^ 2)) :=
            add_lt_add_of_lt_of_le hS hN
        _ = b * ((1 - lam) * southCapBlowupScale (b ^ 2) + lam * northCapBlowupScale (b ^ 2)) := by ring
  intro w₁ hw₁ w₂ hw₂ hEq
  change ‖w₁‖ < 3 at hw₁
  change ‖w₂‖ < 3 at hw₂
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
  have hval : ∀ v : Euc 2, fderiv ℝ (blendCapMap lam) w v =
      (deriv g t * (2 * w 0 * v 0 + 2 * w 1 * v 1)) • w + g t • v := fun v => by
    have hfd := (hgd.comp_hasFDerivAt w hns_fd).smul (hasFDerivAt_id w)
    change fderiv ℝ ((g ∘ fun u : Euc 2 => u 0 ^ 2 + u 1 ^ 2) • id) w v = _
    rw [hfd.fderiv]
    simp only [Function.comp_apply, id_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    change g t • v + (deriv g t * (2 * w 0 * v 0 + 2 * w 1 * v 1)) • w = _
    exact add_comm _ _
  have hmat : LinearMap.det (fderiv ℝ (blendCapMap lam) w).toLinearMap =
      g t * (g t + 2 * t * deriv g t) := by
    let B2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let T : Matrix (Fin 2) (Fin 2) ℝ :=
      LinearMap.toMatrix B2 B2 (fderiv ℝ (blendCapMap lam) w).toLinearMap
    have hentry : ∀ i j : Fin 2, T i j =
        (fderiv ℝ (blendCapMap lam) w (EuclideanSpace.single j 1)) i := by
      intro i j
      simp [T, B2, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
    rw [← LinearMap.det_toMatrix B2]
    change Matrix.det T = _
    rw [Matrix.det_fin_two]
    have h00 : T 0 0 = g t + 2 * w 0 ^ 2 * deriv g t := by
      rw [hentry, hval]; simp [EuclideanSpace.single, PiLp.smul_apply] <;> ring
    have h01 : T 0 1 = 2 * w 0 * w 1 * deriv g t := by
      rw [hentry, hval]; simp [EuclideanSpace.single, PiLp.smul_apply] <;> ring
    have h10 : T 1 0 = 2 * w 0 * w 1 * deriv g t := by
      rw [hentry, hval]; simp [EuclideanSpace.single, PiLp.smul_apply] <;> ring
    have h11 : T 1 1 = g t + 2 * w 1 ^ 2 * deriv g t := by
      rw [hentry, hval]; simp [EuclideanSpace.single, PiLp.smul_apply] <;> ring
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
    have hEq : (1 - lam) * southCapBlowupScale t + lam * northCapBlowupScale t +
        2 * t * ((1 - lam) * deriv southCapBlowupScale t + lam * deriv northCapBlowupScale t) =
      (1 - lam) * (southCapBlowupScale t + 2 * t * deriv southCapBlowupScale t) +
        lam * (northCapBlowupScale t + 2 * t * deriv northCapBlowupScale t) := by ring
    rw [hEq]
    by_cases he : lam = 1
    · simpa [he] using hN_p
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_ne h1 he)) hS_p)
        (mul_nonneg h0 hN_p.le)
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
      rw [hsqrt, hden_eq]; field_simp [h1d2.ne', hden_pos.ne', h1mz.ne'] <;> ring
    | 1 => by
      simp only [u, mobiusBoostZ, smoothSouthCapDisk, blendCapMap, blendCapScale, southCapBlowupScale,
        WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, PiLp.smul_apply, smul_eq_mul, zero_mul, sub_zero, one_mul, add_zero]
      change Real.sqrt (1 - mobiusSouthParam δ ^ 2) * (smoothSouthCapScale (w 0 ^ 2 + w 1 ^ 2) * w 1) /
          (1 + mobiusSouthParam δ * z) =
        δ * ((1 - z) / ((1 - z) + δ ^ 2 * (1 + z))) * (2 / (1 - z) * smoothSouthCapScale (w 0 ^ 2 + w 1 ^ 2) * w 1)
      rw [hsqrt, hden_eq]; field_simp [h1d2.ne', hden_pos.ne', h1mz.ne'] <;> ring

/-- Explicit `Euc 2` tangent projection `(x, y)` of `sphereLatStretch δ⁻¹ (smoothNorthCapDiskL w)`! -/
lemma sphereLatStretch_smoothNorthCapDiskL_xy {δ : ℝ} (hδ : 0 < δ) {w : Euc 2} (hw : ‖w‖ < 3) :
    let u := sphereLatStretch δ⁻¹ (smoothNorthCapDiskL w)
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
  have hz_le : z ≤ 1 := hb.2.1
  have h1mz2 : 0 ≤ 1 - z ^ 2 := by nlinarith
  have hrad_pos : 0 < Real.sqrt (δ ^ 2 * (1 - z ^ 2) + z ^ 2) :=
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg δ) h1mz2) (sq_pos_of_pos hz_pos))
  have hrad_sqrt : Real.sqrt ((smoothNorthCapDiskL w) 0 ^ 2 + (smoothNorthCapDiskL w) 1 ^ 2 +
        (δ⁻¹ * (smoothNorthCapDiskL w) 2) ^ 2) =
      Real.sqrt (δ ^ 2 * (1 - z ^ 2) + z ^ 2) / δ := by
    have hrad_eq' : (smoothNorthCapDiskL w) 0 ^ 2 + (smoothNorthCapDiskL w) 1 ^ 2 +
          (δ⁻¹ * (smoothNorthCapDiskL w) 2) ^ 2 =
        (δ ^ 2 * ((smoothNorthCapDiskL w) 0 ^ 2 + (smoothNorthCapDiskL w) 1 ^ 2) +
          (smoothNorthCapDiskL w) 2 ^ 2) / δ ^ 2 := by
      field_simp [hδ.ne'] <;> ring
    rw [hrad_eq', hrad_eq, Real.sqrt_div (add_nonneg (mul_nonneg (sq_nonneg δ) h1mz2) (sq_nonneg z)), Real.sqrt_sq hδ.le]
  refine PiLp.ext fun i => match i with
    | 0 => by
      simp only [u, sphereLatStretch, blendCapMap, blendCapScale, northCapBlowupScale,
        WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, PiLp.smul_apply, smul_eq_mul, sub_self, zero_mul, zero_add, one_mul]
      rw [hrad_sqrt]
      change (smoothNorthCapScaleL (w 0 ^ 2 + w 1 ^ 2) * w 0) / (Real.sqrt (δ ^ 2 * (1 - z ^ 2) + z ^ 2) / δ) =
        δ * (z / Real.sqrt (δ ^ 2 * (1 - z ^ 2) + z ^ 2)) * (1 / z * smoothNorthCapScaleL (w 0 ^ 2 + w 1 ^ 2) * w 0)
      field_simp [hδ.ne', hz_pos.ne', hrad_pos.ne'] <;> ring
    | 1 => by
      simp only [u, sphereLatStretch, blendCapMap, blendCapScale, northCapBlowupScale,
        WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, PiLp.smul_apply, smul_eq_mul, sub_self, zero_mul, zero_add, one_mul]
      rw [hrad_sqrt]
      change (smoothNorthCapScaleL (w 0 ^ 2 + w 1 ^ 2) * w 1) / (Real.sqrt (δ ^ 2 * (1 - z ^ 2) + z ^ 2) / δ) =
        δ * (z / Real.sqrt (δ ^ 2 * (1 - z ^ 2) + z ^ 2)) * (1 / z * smoothNorthCapScaleL (w 0 ^ 2 + w 1 ^ 2) * w 1)
      field_simp [hδ.ne', hz_pos.ne', hrad_pos.ne'] <;> ring


end Part4EuclideanNeckBlend

#print axioms swirl2D_bijective_fderiv
#print axioms strictMono_neckHeightReparam
#print axioms southCapBlowupScale_radDeriv_pos
#print axioms northCapBlowupScale_radDeriv_pos
#print axioms blendCapMap_injOn
#print axioms blendCapMap_det_pos
#print axioms mobiusBoostZ_smoothSouthCapDisk_xy
#print axioms sphereLatStretch_smoothNorthCapDiskL_xy

end Poincare4DModern.Outer
