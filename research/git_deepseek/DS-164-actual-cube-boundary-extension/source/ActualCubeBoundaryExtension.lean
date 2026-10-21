import ActualQuarterRectangleBoundary
import UnitSquareBoundaryExtension

/-! Actual affine sup-norm cube coordinates for the original source cube
`((J × J) × J)` and extension of an actually supplied cube-boundary
homeomorphism. This is a generic three-dimensional bridge: it consumes a
proved boundary homeomorphism and supplies no desired marked-boundary data.
The ambient norm is the existing product sup norm on `((ℝ × ℝ) × ℝ)`, not a
Euclidean norm. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCubeBoundaryExtension
open Set Metric Topology

/-- The literal original source cube of `ActualQuarterLiftRectangle`, i.e.
`((J × J) × J)` with `J = Icc 0 1`. -/
abbrev Cube := Poincare4D.ActualQuarterLiftRectangle.Cube

/-- Ambient sup-norm space of the affine cube coordinates. -/
abbrev V := (ℝ × ℝ) × ℝ

def boundary : Set Cube :=
  {q | q.1.1.val = 0 ∨ q.1.1.val = 1 ∨ q.1.2.val = 0 ∨ q.1.2.val = 1 ∨
    q.2.val = 0 ∨ q.2.val = 1}

def affine (q : Cube) : V :=
  ((2*q.1.1.val-1, 2*q.1.2.val-1), 2*q.2.val-1)

theorem affine_norm_eq (q : Cube) :
    ‖affine q‖ = max (max |2*q.1.1.val-1| |2*q.1.2.val-1|) |2*q.2.val-1| := by
  rw [affine, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs]

theorem affine_mem_ball (q : Cube) : affine q ∈ closedBall (0 : V) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, affine_norm_eq, max_le_iff]
  constructor
  · rw [max_le_iff]
    constructor
    · rw [abs_le]
      constructor <;> nlinarith [q.1.1.property.1, q.1.1.property.2]
    · rw [abs_le]
      constructor <;> nlinarith [q.1.2.property.1, q.1.2.property.2]
  · rw [abs_le]
    constructor <;> nlinarith [q.2.property.1, q.2.property.2]

def cubeBall : Cube ≃ₜ closedBall (0 : V) 1 where
  toFun q := ⟨affine q, affine_mem_ball q⟩
  invFun z :=
    ((⟨(z.val.1.1+1)/2, by
        have h := z.property
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at h
        have hh : ‖z.val.1.1‖ ≤ 1 := by
          have h1 := h.1
          rw [Prod.norm_def, max_le_iff] at h1
          exact h1.1
        rw [Real.norm_eq_abs, abs_le] at hh
        exact ⟨by linarith [hh.1], by linarith [hh.2]⟩⟩,
      ⟨(z.val.1.2+1)/2, by
        have h := z.property
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at h
        have hh : ‖z.val.1.2‖ ≤ 1 := by
          have h1 := h.1
          rw [Prod.norm_def, max_le_iff] at h1
          exact h1.2
        rw [Real.norm_eq_abs, abs_le] at hh
        exact ⟨by linarith [hh.1], by linarith [hh.2]⟩⟩),
     ⟨(z.val.2+1)/2, by
        have h := z.property
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at h
        have hh : ‖z.val.2‖ ≤ 1 := h.2
        rw [Real.norm_eq_abs, abs_le] at hh
        exact ⟨by linarith [hh.1], by linarith [hh.2]⟩⟩)
  left_inv q := by
    apply Prod.ext
    · apply Prod.ext <;> apply Subtype.ext <;> dsimp [affine] <;> ring
    · apply Subtype.ext
      dsimp [affine]
      ring
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · apply Prod.ext <;> dsimp [affine] <;> ring
    · dsimp [affine]
      ring
  continuous_toFun := by apply Continuous.subtype_mk; unfold affine; fun_prop
  continuous_invFun := by
    apply Continuous.prodMk
    · apply Continuous.prodMk <;> apply Continuous.subtype_mk <;> fun_prop
    · apply Continuous.subtype_mk; fun_prop

theorem affine_norm_eq_one_iff (q : Cube) : ‖affine q‖ = 1 ↔ q ∈ boundary := by
  have hb : ‖affine q‖ ≤ 1 := by
    have h := affine_mem_ball q
    simpa [Metric.mem_closedBall, dist_zero_right] using h
  have hx : |2*q.1.1.val-1| ≤ 1 := by
    have h := hb
    rw [affine_norm_eq, max_le_iff] at h
    exact (max_le_iff.mp h.1).1
  have hy : |2*q.1.2.val-1| ≤ 1 := by
    have h := hb
    rw [affine_norm_eq, max_le_iff] at h
    exact (max_le_iff.mp h.1).2
  have hz : |2*q.2.val-1| ≤ 1 := by
    have h := hb
    rw [affine_norm_eq, max_le_iff] at h
    exact h.2
  constructor
  · intro h
    by_contra hn
    change ¬ (q.1.1.val=0 ∨ q.1.1.val=1 ∨ q.1.2.val=0 ∨ q.1.2.val=1 ∨
      q.2.val=0 ∨ q.2.val=1) at hn
    push Not at hn
    rcases hn with ⟨h1,h2,h3,h4,h5,h6⟩
    have hx0 : 0 < q.1.1.val := lt_of_le_of_ne q.1.1.property.1 (Ne.symm h1)
    have hx1 : q.1.1.val < 1 := lt_of_le_of_ne q.1.1.property.2 h2
    have hy0 : 0 < q.1.2.val := lt_of_le_of_ne q.1.2.property.1 (Ne.symm h3)
    have hy1 : q.1.2.val < 1 := lt_of_le_of_ne q.1.2.property.2 h4
    have hz0 : 0 < q.2.val := lt_of_le_of_ne q.2.property.1 (Ne.symm h5)
    have hz1 : q.2.val < 1 := lt_of_le_of_ne q.2.property.2 h6
    have hxlt : |2*q.1.1.val-1| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
    have hylt : |2*q.1.2.val-1| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
    have hzlt : |2*q.2.val-1| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
    have hh : ‖affine q‖ < 1 := by
      rw [affine_norm_eq, max_lt_iff]
      exact ⟨max_lt hxlt hylt, hzlt⟩
    linarith
  · rintro (h | h | h | h | h | h)
    · have hx1 : |2*q.1.1.val-1| = 1 := by rw [h]; norm_num
      rw [affine_norm_eq, hx1, max_eq_left hy, max_eq_left hz]
    · have hx1 : |2*q.1.1.val-1| = 1 := by rw [h]; norm_num
      rw [affine_norm_eq, hx1, max_eq_left hy, max_eq_left hz]
    · have hy1 : |2*q.1.2.val-1| = 1 := by rw [h]; norm_num
      rw [affine_norm_eq, hy1, max_eq_right hx, max_eq_left hz]
    · have hy1 : |2*q.1.2.val-1| = 1 := by rw [h]; norm_num
      rw [affine_norm_eq, hy1, max_eq_right hx, max_eq_left hz]
    · have hz1 : |2*q.2.val-1| = 1 := by rw [h]; norm_num
      rw [affine_norm_eq, hz1, max_eq_right (max_le hx hy)]
    · have hz1 : |2*q.2.val-1| = 1 := by rw [h]; norm_num
      rw [affine_norm_eq, hz1, max_eq_right (max_le hx hy)]

/-- Boundary of the literal cube, parameterized by its affine sup-norm sphere. -/
def boundarySphere : boundary ≃ₜ sphere (0 : V) 1 where
  toFun q := ⟨affine q.val,
    mem_sphere_zero_iff_norm.mpr ((affine_norm_eq_one_iff q.val).mpr q.property)⟩
  invFun z := ⟨cubeBall.symm ⟨z.val,sphere_subset_closedBall z.property⟩, by
    apply (affine_norm_eq_one_iff _).mp
    have he := congrArg Subtype.val
      (cubeBall.apply_symm_apply ⟨z.val,sphere_subset_closedBall z.property⟩)
    change affine (cubeBall.symm ⟨z.val,sphere_subset_closedBall z.property⟩)=z.val at he
    rw [he]
    exact mem_sphere_zero_iff_norm.mp z.property⟩
  left_inv q := by
    apply Subtype.ext
    exact cubeBall.symm_apply_apply q.val
  right_inv z := by
    apply Subtype.ext
    change affine (cubeBall.symm ⟨z.val,sphere_subset_closedBall z.property⟩) = z.val
    exact congrArg Subtype.val
      (cubeBall.apply_symm_apply ⟨z.val,sphere_subset_closedBall z.property⟩)
  continuous_toFun := by apply Continuous.subtype_mk; unfold affine; fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact cubeBall.symm.continuous.comp (continuous_subtype_val.subtype_mk _)

@[simp] theorem boundarySphere_val (q : boundary) :
    (boundarySphere q).val = affine q.val := rfl

/-- Extend an actually proved cube-boundary homeomorphism using the existing
sphere radial extension. No marked-boundary compatibility is supplied by this
definition. -/
def extend (f : boundary ≃ₜ boundary) : Cube ≃ₜ Cube :=
  cubeBall.trans ((DifferentialGeometry.Topology.closedBallHomeomorphExtension
    ((boundarySphere.symm.trans f).trans boundarySphere)).trans cubeBall.symm)

theorem extend_boundary (f : boundary ≃ₜ boundary) (q : boundary) :
    extend f q.val = (f q).val := by
  have h := DifferentialGeometry.Topology.closedBallHomeomorphExtension_apply_sphere
    ((boundarySphere.symm.trans f).trans boundarySphere) (boundarySphere q)
  have hp : (⟨(boundarySphere q).val,sphere_subset_closedBall (boundarySphere q).property⟩ :
      closedBall (0 : V) 1) = cubeBall q.val := rfl
  rw [hp] at h
  change cubeBall.symm (DifferentialGeometry.Topology.closedBallHomeomorphExtension
    ((boundarySphere.symm.trans f).trans boundarySphere) (cubeBall q.val)) = _
  rw [h]
  change cubeBall.symm (cubeBall ((f (boundarySphere.symm (boundarySphere q))).val)) = _
  rw [boundarySphere.symm_apply_apply,cubeBall.symm_apply_apply]

end Poincare4D.ActualCubeBoundaryExtension
