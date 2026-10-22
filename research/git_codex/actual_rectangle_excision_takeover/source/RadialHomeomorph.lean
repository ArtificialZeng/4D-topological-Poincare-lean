import RadialFrontier
noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology unitInterval
open scoped Classical
namespace Poincare4D.RectangleExcisionTakeover
open RectangleRadialExcision ActualIntegerFramingObstruction

def boundaryMap {τ : ℝ} (S : ScalarInput τ) (z : Circle) : frontier rectangle :=
  ⟨boundaryPoint τ z,boundaryPoint_frontier S z⟩

def frontierDirection {τ : ℝ} (h0 : 0<τ) (h1 : τ<1) (q : frontier rectangle) : Circle :=
  direction τ q.val (by intro h; exact q.property.2 (h.symm ▸ center_interior τ h0 h1))

theorem boundary_direction {τ : ℝ} (h0 : 0<τ) (h1 : τ<1) (S : ScalarInput τ)
    (q : frontier rectangle) : boundaryMap S (frontierDirection h0 h1 q)=q := by
  apply Subtype.ext
  obtain ⟨hq,he⟩ := frontier_radius h0 h1 S q
  change center τ+(radius τ (direction τ q.val hq):ℂ)*(direction τ q.val hq:ℂ)=q.val
  rw [he,direction_ray]

theorem direction_boundary {τ : ℝ} (h0 : 0<τ) (h1 : τ<1) (S : ScalarInput τ)
    (z : Circle) : frontierDirection h0 h1 (boundaryMap S z)=z := by
  apply Subtype.ext
  change (boundaryPoint τ z-center τ)/(‖boundaryPoint τ z-center τ‖:ℂ)=(z:ℂ)
  rw [show ‖boundaryPoint τ z-center τ‖=radius τ z from ray_norm (radius_pos S z).le z]
  change (center τ+(radius τ z:ℂ)*(z:ℂ)-center τ)/(radius τ z:ℂ)=(z:ℂ)
  rw [add_sub_cancel_left]
  have hp : (radius τ z:ℂ)≠0 := by exact_mod_cast (radius_pos S z).ne'
  field_simp

theorem frontierDirection_continuous {τ : ℝ} (h0 : 0<τ) (h1 : τ<1) :
    Continuous (frontierDirection h0 h1) := by
  apply Continuous.subtype_mk
  apply Continuous.div
  · exact continuous_subtype_val.sub continuous_const
  · exact Complex.continuous_ofReal.comp ((continuous_subtype_val.sub continuous_const).norm)
  · intro q
    apply Complex.ofReal_ne_zero.mpr
    apply norm_ne_zero_iff.mpr
    apply sub_ne_zero.mpr
    intro h
    exact q.property.2 (h.symm ▸ center_interior τ h0 h1)

def rectangleBoundaryHomeomorph {τ : ℝ} (h0 : 0<τ) (h1 : τ<1) (S : ScalarInput τ) :
    Circle ≃ₜ frontier rectangle where
  toFun := boundaryMap S
  invFun := frontierDirection h0 h1
  left_inv := direction_boundary h0 h1 S
  right_inv := boundary_direction h0 h1 S
  continuous_toFun := (boundaryPoint_continuous S).subtype_mk _
  continuous_invFun := frontierDirection_continuous h0 h1

@[simp] theorem rectangleBoundaryHomeomorph_value {τ : ℝ} (h0 : 0<τ) (h1 : τ<1)
    (S : ScalarInput τ) (z : Circle) :
    ((rectangleBoundaryHomeomorph h0 h1 S) z).val=boundaryPoint τ z := rfl
end Poincare4D.RectangleExcisionTakeover
