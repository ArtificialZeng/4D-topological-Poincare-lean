import SphereCoorientationTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Matrix
open scoped Manifold ContDiff Classical RealInnerProductSpace InnerProductSpace
namespace Poincare4D.ActualSphereCoorientationIndex
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts CanonicalSphereArcNormal

theorem cross_add_right (x v w : E3) :
    radialCross x (v+w) = radialCross x v + radialCross x w := by
  ext i
  exact congrFun (map_add (crossProduct (WithLp.ofLp x)) (WithLp.ofLp v) (WithLp.ofLp w)) i

theorem cross_smul_right (x v : E3) (a : ℝ) :
    radialCross x (a • v) = a • radialCross x v := by
  ext i
  exact congrFun (map_smul (crossProduct (WithLp.ofLp x)) a (WithLp.ofLp v)) i

theorem cross_smul_left (x v : E3) (a : ℝ) :
    radialCross (a • x) v = a • radialCross x v := by
  ext i
  exact congrFun (LinearMap.map_smul₂ crossProduct a (WithLp.ofLp x) (WithLp.ofLp v)) i

theorem cross_triple (u v w : E3) :
    radialCross (radialCross u v) w = ⟪u,w⟫_ℝ • v - ⟪v,w⟫_ℝ • u := by
  rw [real_inner_dot,real_inner_dot]
  ext i
  exact congrFun (cross_cross_eq_smul_sub_smul (WithLp.ofLp u) (WithLp.ofLp v) (WithLp.ofLp w)) i

theorem cross_triple' (u v w : E3) :
    radialCross u (radialCross v w) = ⟪u,w⟫_ℝ • v - ⟪v,u⟫_ℝ • w := by
  rw [real_inner_dot,real_inner_dot]
  ext i
  exact congrFun (cross_cross_eq_smul_sub_smul' (WithLp.ofLp u) (WithLp.ofLp v) (WithLp.ofLp w)) i

theorem cross_square {x v : E3} (hx : ‖x‖=1) (hxy : ⟪x,v⟫_ℝ=0) :
    radialCross x (radialCross x v) = -v := by
  rw [cross_triple', hxy, real_inner_self_eq_norm_sq, hx]
  simp

theorem tangent_expansion {x v w : E3} (hx : ‖x‖=1)
    (hxv : ⟪x,v⟫_ℝ=0) (hxw : ⟪x,w⟫_ℝ=0) (hv : v≠0) :
    w = changeA v w • v + changeB x v w • radialCross x v := by
  have hJ : radialCross v (radialCross x v) = ‖v‖^2 • x := by
    rw [cross_triple',real_inner_self_eq_norm_sq,hxv,zero_smul,sub_zero]
  have hs : ‖v‖^2 • radialCross x w =
      ⟪v,w⟫_ℝ • radialCross x v - ⟪radialCross x v,w⟫_ℝ • v := by
    rw [←cross_smul_left,←hJ,cross_triple]
  have he := congrArg (radialCross x) hs
  rw [cross_smul_right,cross_square hx hxw,sub_eq_add_neg,
    cross_add_right,cross_smul_right,cross_square hx hxv,
    ←neg_one_smul ℝ (⟪radialCross x v,w⟫_ℝ • v),cross_smul_right,
    cross_smul_right] at he
  have hn : ‖v‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  ext i
  have hi := congrArg (fun z : E3 => z i) he
  change ‖v‖^2 * (-w i) = ⟪v,w⟫_ℝ * (-v i) + (-1) * (⟪radialCross x v,w⟫_ℝ * radialCross x v i) at hi
  change w i = (⟪v,w⟫_ℝ / ‖v‖^2) * v i + (⟪radialCross x v,w⟫_ℝ / ‖v‖^2) * radialCross x v i
  field_simp
  nlinarith

theorem spherePositiveChangeTarget_holds : spherePositiveChangeTarget := by
  intro x v w hx hxv hxw hv hw
  have hwexp := tangent_expansion hx hxv hxw hv
  refine ⟨hwexp, ?_, ?_, ?_⟩
  · conv_lhs => rw [hwexp]
    rw [cross_add_right,cross_smul_right,cross_smul_right,cross_square hx hxv]
    simp only [smul_neg,neg_smul]
    exact add_comm _ _
  · simp [Matrix.det_fin_two,changeFactor]
    ring
  · unfold changeFactor
    by_contra h
    have hz : changeA v w = 0 ∧ changeB x v w = 0 := by
      constructor <;> nlinarith [sq_nonneg (changeA v w),sq_nonneg (changeB x v w)]
    rw [hz.1,hz.2,zero_smul,zero_smul,add_zero] at hwexp
    exact hw hwexp
end Poincare4D.ActualSphereCoorientationIndex
