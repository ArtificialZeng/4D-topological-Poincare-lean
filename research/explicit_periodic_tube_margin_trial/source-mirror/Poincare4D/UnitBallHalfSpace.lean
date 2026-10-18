import Poincare4D.CocoreBall
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! Genuine Euclidean unit-ball boundary charts, with a whole-source
closed-half-space predicate and an explicit continuous square-root shear. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.UnitBallHalfSpace
open Set Metric Topology
abbrev E3 := CocoreBall.E3
abbrev Spatial := (ℝ × ℝ) × ℝ

def north : E3 := CocoreBall.linearCoordinates (1,0)

theorem norm_north : ‖north‖ = 1 := by
  have h := CocoreBall.norm_linearCoordinates_sq ((1:ℝ),(0:ℂ))
  change ‖north‖^2 = _ at h
  simp only [one_pow,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at h
  nlinarith [norm_nonneg north]

def rotation (q : sphere (0:E3) 1) : E3 ≃ₗᵢ[ℝ] E3 :=
  (ℝ ∙ ((q:E3)-north))ᗮ.reflection

theorem rotation_center (q : sphere (0:E3) 1) : rotation q q = north :=
  Submodule.reflection_sub ((mem_sphere_zero_iff_norm.mp q.property).trans norm_north.symm)

def shear : (ℝ × ℂ) ≃ₜ Spatial where
  toFun p := ((p.2.re,Real.sqrt (1-‖p.2‖^2)-p.1),p.2.im)
  invFun p := (Real.sqrt (1-‖(p.1.1:ℂ)+Complex.I*(p.2:ℂ)‖^2)-p.1.2,
    (p.1.1:ℂ)+Complex.I*(p.2:ℂ))
  left_inv p := by
    have he : (p.2.re:ℂ)+Complex.I*(p.2.im:ℂ) = p.2 := by
      apply Complex.ext <;> simp
    apply Prod.ext
    · change Real.sqrt (1-‖(p.2.re:ℂ)+Complex.I*(p.2.im:ℂ)‖^2)-
        (Real.sqrt (1-‖p.2‖^2)-p.1) = p.1
      rw [he]
      ring
    · exact he
  right_inv p := by
    apply Prod.ext
    · apply Prod.ext
      · change ((p.1.1:ℂ)+Complex.I*(p.2:ℂ)).re = p.1.1
        simp
      · change Real.sqrt (1-‖(p.1.1:ℂ)+Complex.I*(p.2:ℂ)‖^2)-
          (Real.sqrt (1-‖(p.1.1:ℂ)+Complex.I*(p.2:ℂ)‖^2)-p.1.2) = p.1.2
        ring
    · change ((p.1.1:ℂ)+Complex.I*(p.2:ℂ)).im = p.2
      simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem shear_nonneg_iff (p : ℝ × ℂ) (hp : 0 < p.1) :
    0 ≤ (shear p).1.2 ↔ p.1^2+‖p.2‖^2 ≤ 1 := by
  change 0 ≤ Real.sqrt (1-‖p.2‖^2)-p.1 ↔ _
  constructor
  · intro h
    have hs : 0 < Real.sqrt (1-‖p.2‖^2) := by linarith
    have he := Real.sq_sqrt (Real.sqrt_pos.mp hs).le
    nlinarith
  · intro h
    have hn : 0 ≤ 1-‖p.2‖^2 := by nlinarith [sq_nonneg p.1]
    have he := Real.sq_sqrt hn
    have hs := Real.sqrt_nonneg (1-‖p.2‖^2)
    nlinarith

def coordinates (q : sphere (0:E3) 1) : E3 ≃ₜ Spatial :=
  (rotation q).toHomeomorph.trans (CocoreBall.linearCoordinates.symm.trans shear)

def positiveSource (q : sphere (0:E3) 1) : Set E3 :=
  {x | 0 < (CocoreBall.linearCoordinates.symm (rotation q x)).1}

theorem isOpen_positiveSource (q : sphere (0:E3) 1) : IsOpen (positiveSource q) :=
  isOpen_lt continuous_const
    (continuous_fst.comp (CocoreBall.linearCoordinates.symm.continuous.comp
      (rotation q).continuous))

def chart (q : sphere (0:E3) 1) : OpenPartialHomeomorph E3 Spatial :=
  (coordinates q).toOpenPartialHomeomorph.restrOpen (positiveSource q) (isOpen_positiveSource q)

theorem chart_source (q : sphere (0:E3) 1) : (chart q).source = positiveSource q := by
  simp [chart]

theorem center_mem_chart_source (q : sphere (0:E3) 1) : (q:E3) ∈ (chart q).source := by
  rw [chart_source]
  change 0 < (CocoreBall.linearCoordinates.symm (rotation q q)).1
  rw [rotation_center]
  change 0 < (CocoreBall.linearCoordinates.symm (CocoreBall.linearCoordinates (1,0))).1
  rw [Homeomorph.symm_apply_apply]
  norm_num

theorem chart_center (q : sphere (0:E3) 1) : chart q q = ((0,0),0) := by
  change shear (CocoreBall.linearCoordinates.symm (rotation q q)) = _
  rw [rotation_center]
  change shear (CocoreBall.linearCoordinates.symm (CocoreBall.linearCoordinates (1,0))) = _
  rw [Homeomorph.symm_apply_apply]
  ext <;> norm_num [shear]

theorem mem_closedBall_iff_chart_nonneg (q : sphere (0:E3) 1) {x : E3}
    (hx : x ∈ (chart q).source) : x ∈ closedBall (0:E3) 1 ↔ 0 ≤ (chart q x).1.2 := by
  have hp : 0 < (CocoreBall.linearCoordinates.symm (rotation q x)).1 := by
    rw [chart_source] at hx
    exact hx
  have he := CocoreBall.norm_linearCoordinates_sq (CocoreBall.linearCoordinates.symm (rotation q x))
  rw [Homeomorph.apply_symm_apply,(rotation q).norm_map] at he
  rw [mem_closedBall_zero_iff]
  change ‖x‖ ≤ 1 ↔
    0 ≤ (shear (CocoreBall.linearCoordinates.symm (rotation q x))).1.2
  rw [shear_nonneg_iff _ hp]
  constructor <;> intro h <;> nlinarith [norm_nonneg x]

end Poincare4D.UnitBallHalfSpace
