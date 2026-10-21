import Mathlib.Analysis.Complex.Basic
import UnitSquareBoundaryExtension

/-! Actual two-complex-dimensional bidisk coordinates for the four-dimensional
finite handle and extension of an actually supplied product-boundary
homeomorphism. The ambient norm is the product sup norm on `ℂ × ℂ`; the two
radii are the actual positive input radii. This is a generic bridge: it consumes
a proved boundary homeomorphism and supplies no marked-boundary, framing,
standardness or desired whole-handle data. -/

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBidiskBoundaryExtension
open Set Metric Topology

/-- The literal bidisk with the two actual positive radii, a product of the two
complex closed balls. Its norm is the product sup norm, not a Euclidean
round-ball norm. -/
abbrev Bidisk (a b : ℝ) := closedBall (0 : ℂ) a × closedBall (0 : ℂ) b

/-- The literal product boundary: one of the two coordinate norms reaches its
own radius. This is the original bidisk boundary, not a desired image. -/
def boundary (a b : ℝ) : Set (Bidisk a b) :=
  {z | ‖z.1.val‖ = a ∨ ‖z.2.val‖ = b}

/-- First coordinate norm is bounded by the first radius. -/
theorem norm_fst_le {a b : ℝ} (z : Bidisk a b) : ‖z.1.val‖ ≤ a := by
  have h := z.1.property
  rw [Metric.mem_closedBall, dist_zero_right] at h
  exact h

/-- Second coordinate norm is bounded by the second radius. -/
theorem norm_snd_le {a b : ℝ} (z : Bidisk a b) : ‖z.2.val‖ ≤ b := by
  have h := z.2.property
  rw [Metric.mem_closedBall, dist_zero_right] at h
  exact h

/-- First coordinate norm of a unit product closed ball is at most one. -/
private theorem norm_fst_le_one {u : closedBall (0 : ℂ × ℂ) 1} :
    ‖u.val.1‖ ≤ 1 := by
  have h := u.property
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at h
  exact h.1

/-- Second coordinate norm of a unit product closed ball is at most one. -/
private theorem norm_snd_le_one {u : closedBall (0 : ℂ × ℂ) 1} :
    ‖u.val.2‖ ≤ 1 := by
  have h := u.property
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at h
  exact h.2

/-- The actual radial normalization of the bidisk onto the unit product closed
ball: divide each coordinate by its own positive radius. -/
def bidiskBall {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Bidisk a b ≃ₜ closedBall (0 : ℂ × ℂ) 1 where
  toFun z :=
    ⟨(a⁻¹ • z.1.val, b⁻¹ • z.2.val), by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
      constructor
      · calc ‖a⁻¹ • z.1.val‖ = a⁻¹ * ‖z.1.val‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
          _ ≤ a⁻¹ * a :=
              mul_le_mul_of_nonneg_left (norm_fst_le z) (le_of_lt (inv_pos.mpr ha))
          _ = 1 := inv_mul_cancel₀ (ne_of_gt ha)
      · calc ‖b⁻¹ • z.2.val‖ = b⁻¹ * ‖z.2.val‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb)]
          _ ≤ b⁻¹ * b :=
              mul_le_mul_of_nonneg_left (norm_snd_le z) (le_of_lt (inv_pos.mpr hb))
          _ = 1 := inv_mul_cancel₀ (ne_of_gt hb)⟩
  invFun u :=
    (⟨a • u.val.1, by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖a • u.val.1‖ = a * ‖u.val.1‖ := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
            _ ≤ a * 1 :=
                mul_le_mul_of_nonneg_left (norm_fst_le_one (u := u)) (le_of_lt ha)
            _ = a := mul_one a⟩,
     ⟨b • u.val.2, by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖b • u.val.2‖ = b * ‖u.val.2‖ := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb]
            _ ≤ b * 1 :=
                mul_le_mul_of_nonneg_left (norm_snd_le_one (u := u)) (le_of_lt hb)
            _ = b := mul_one b⟩)
  left_inv z := by
    apply Prod.ext
    · apply Subtype.ext
      simp only [smul_smul, mul_inv_cancel₀ (ne_of_gt ha), one_smul]
    · apply Subtype.ext
      simp only [smul_smul, mul_inv_cancel₀ (ne_of_gt hb), one_smul]
  right_inv u := by
    apply Subtype.ext
    apply Prod.ext
    · simp only [smul_smul, inv_mul_cancel₀ (ne_of_gt ha), one_smul]
    · simp only [smul_smul, inv_mul_cancel₀ (ne_of_gt hb), one_smul]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact Continuous.prodMk
      ((continuous_subtype_val.comp continuous_fst).const_smul (a⁻¹ : ℝ))
      ((continuous_subtype_val.comp continuous_snd).const_smul (b⁻¹ : ℝ))
  continuous_invFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact (continuous_fst.comp continuous_subtype_val).const_smul (a : ℝ)
    · apply Continuous.subtype_mk
      exact (continuous_snd.comp continuous_subtype_val).const_smul (b : ℝ)

/-- The forward normalization is exactly the componentwise division by the
actual radii. -/
@[simp] theorem bidiskBall_apply {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (z : Bidisk a b) :
    (bidiskBall ha hb z).val = (a⁻¹ • z.1.val, b⁻¹ • z.2.val) := rfl

/-- The first component of the actual inverse is exactly multiplication by the
first actual radius. -/
@[simp] theorem bidiskBall_symm_apply_fst {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (u : closedBall (0 : ℂ × ℂ) 1) :
    ((bidiskBall ha hb).symm u).1.val = a • u.val.1 := rfl

/-- The second component of the actual inverse is exactly multiplication by the
second actual radius. -/
@[simp] theorem bidiskBall_symm_apply_snd {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (u : closedBall (0 : ℂ × ℂ) 1) :
    ((bidiskBall ha hb).symm u).2.val = b • u.val.2 := rfl

/-- Elementary radial fact: on a product of two nonnegative bounded
coordinates, the sup of the two rescaled coordinates is one exactly when one
original coordinate reaches its own radius. -/
private theorem max_inv_mul_eq_one_iff {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hxa : x ≤ a) (hyb : y ≤ b) :
    max (a⁻¹ * x) (b⁻¹ * y) = 1 ↔ x = a ∨ y = b := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have hxlt : x < a := lt_of_le_of_ne hxa hc.1
    have hylt : y < b := lt_of_le_of_ne hyb hc.2
    have h1 : a⁻¹ * x < 1 := by
      calc a⁻¹ * x < a⁻¹ * a :=
              mul_lt_mul_of_pos_left hxlt (inv_pos.mpr ha)
        _ = 1 := inv_mul_cancel₀ (ne_of_gt ha)
    have h2 : b⁻¹ * y < 1 := by
      calc b⁻¹ * y < b⁻¹ * b :=
              mul_lt_mul_of_pos_left hylt (inv_pos.mpr hb)
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hb)
    have hlt := max_lt h1 h2
    rw [h] at hlt
    exact lt_irrefl 1 hlt
  · rintro (hx_eq | hy_eq)
    · have h1 : a⁻¹ * x = 1 := by
        rw [hx_eq, inv_mul_cancel₀ (ne_of_gt ha)]
      have h2 : b⁻¹ * y ≤ 1 := by
        calc b⁻¹ * y ≤ b⁻¹ * b :=
                mul_le_mul_of_nonneg_left hyb (le_of_lt (inv_pos.mpr hb))
          _ = 1 := inv_mul_cancel₀ (ne_of_gt hb)
      rw [h1, max_eq_left h2]
    · have h1 : a⁻¹ * x ≤ 1 := by
        calc a⁻¹ * x ≤ a⁻¹ * a :=
                mul_le_mul_of_nonneg_left hxa (le_of_lt (inv_pos.mpr ha))
          _ = 1 := inv_mul_cancel₀ (ne_of_gt ha)
      have h2 : b⁻¹ * y = 1 := by
        rw [hy_eq, inv_mul_cancel₀ (ne_of_gt hb)]
      rw [h2, max_eq_right h1]

/-- The normalized bidisk point lies on the unit sphere of the product sup norm
exactly on the original product boundary. -/
theorem boundary_iff_norm_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (z : Bidisk a b) :
    ‖(bidiskBall ha hb z).val‖ = 1 ↔ z ∈ boundary a b := by
  have h1 : ‖a⁻¹ • z.1.val‖ = a⁻¹ * ‖z.1.val‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
  have h2 : ‖b⁻¹ • z.2.val‖ = b⁻¹ * ‖z.2.val‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb)]
  rw [bidiskBall_apply, Prod.norm_def, h1, h2]
  change max (a⁻¹ * ‖z.1.val‖) (b⁻¹ * ‖z.2.val‖) = 1 ↔
    (‖z.1.val‖ = a ∨ ‖z.2.val‖ = b)
  exact max_inv_mul_eq_one_iff ha hb (norm_fst_le z) (norm_snd_le z)

/-- The original product boundary, parameterized by its exact radial
normalization to the unit sphere of `ℂ × ℂ`. -/
def boundarySphere {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    boundary a b ≃ₜ sphere (0 : ℂ × ℂ) 1 where
  toFun z :=
    ⟨(bidiskBall ha hb z.val).val,
      mem_sphere_zero_iff_norm.mpr ((boundary_iff_norm_one ha hb z.val).mpr z.property)⟩
  invFun w :=
    ⟨(bidiskBall ha hb).symm ⟨w.val, sphere_subset_closedBall w.property⟩, by
      apply (boundary_iff_norm_one ha hb _).mp
      have he := congrArg Subtype.val
        ((bidiskBall ha hb).apply_symm_apply
          ⟨w.val, sphere_subset_closedBall w.property⟩)
      rw [he]
      exact mem_sphere_zero_iff_norm.mp w.property⟩
  left_inv z := by
    apply Subtype.ext
    exact (bidiskBall ha hb).symm_apply_apply z.val
  right_inv w := by
    apply Subtype.ext
    change (bidiskBall ha hb
      ((bidiskBall ha hb).symm
        ⟨w.val, sphere_subset_closedBall w.property⟩)).val = w.val
    exact congrArg Subtype.val
      ((bidiskBall ha hb).apply_symm_apply
        ⟨w.val, sphere_subset_closedBall w.property⟩)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact Continuous.prodMk
      (((continuous_subtype_val.comp continuous_fst).comp
        continuous_subtype_val).const_smul (a⁻¹ : ℝ))
      (((continuous_subtype_val.comp continuous_snd).comp
        continuous_subtype_val).const_smul (b⁻¹ : ℝ))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact (continuous_fst.comp continuous_subtype_val).const_smul (a : ℝ)
    · apply Continuous.subtype_mk
      exact (continuous_snd.comp continuous_subtype_val).const_smul (b : ℝ)

/-- The parameterizing map is the exact componentwise radial normalization. -/
@[simp] theorem boundarySphere_val {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (z : boundary a b) :
    (boundarySphere ha hb z).val = (a⁻¹ • z.val.1.val, b⁻¹ • z.val.2.val) := rfl

/-- Extend an actually supplied product-boundary homeomorphism to the actual
bidisk using the existing sphere radial extension. No marked-boundary or
whole-handle compatibility is assumed by this definition; it is the only
boundary input. -/
def extend {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (f : boundary a b ≃ₜ boundary a b) : Bidisk a b ≃ₜ Bidisk a b :=
  (bidiskBall ha hb).trans
    (((DifferentialGeometry.Topology.closedBallHomeomorphExtension
      (((boundarySphere ha hb).symm.trans f).trans (boundarySphere ha hb)))).trans
      (bidiskBall ha hb).symm)

/-- The extension restricts to the supplied boundary homeomorphism on the
original product boundary. -/
theorem extend_boundary {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (f : boundary a b ≃ₜ boundary a b) (z : boundary a b) :
    extend ha hb f z.val = (f z).val := by
  have h := DifferentialGeometry.Topology.closedBallHomeomorphExtension_apply_sphere
    (((boundarySphere ha hb).symm.trans f).trans (boundarySphere ha hb))
    (boundarySphere ha hb z)
  have hp : (⟨(boundarySphere ha hb z).val,
      sphere_subset_closedBall (boundarySphere ha hb z).property⟩ :
      closedBall (0 : ℂ × ℂ) 1) = bidiskBall ha hb z.val := rfl
  rw [hp] at h
  change (bidiskBall ha hb).symm
    (DifferentialGeometry.Topology.closedBallHomeomorphExtension
      (((boundarySphere ha hb).symm.trans f).trans (boundarySphere ha hb))
      (bidiskBall ha hb z.val)) = (f z).val
  rw [h]
  change (bidiskBall ha hb).symm
    ((bidiskBall ha hb)
      ((f ((boundarySphere ha hb).symm ((boundarySphere ha hb) z))).val)) = _
  rw [(bidiskBall ha hb).symm_apply_apply, (boundarySphere ha hb).symm_apply_apply]

end Poincare4D.ActualBidiskBoundaryExtension
