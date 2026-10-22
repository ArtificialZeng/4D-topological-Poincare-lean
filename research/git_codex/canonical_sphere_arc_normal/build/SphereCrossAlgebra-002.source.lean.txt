import CanonicalSphereNormalTarget

noncomputable section
set_option autoImplicit false
open Set Function Matrix
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace
namespace Poincare4D.CanonicalSphereArcNormal
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts

def radialCross (x y : E3) : E3 :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp x) (WithLp.ofLp y))

theorem real_inner_dot (x y : E3) :
    ⟪x,y⟫_ℝ = WithLp.ofLp x ⬝ᵥ WithLp.ofLp y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  exact dotProduct_comm _ _

theorem radialCross_left (x y : E3) : ⟪x,radialCross x y⟫_ℝ = 0 := by
  rw [real_inner_dot]
  exact dot_self_cross _ _

theorem radialCross_right (x y : E3) : ⟪y,radialCross x y⟫_ℝ = 0 := by
  rw [real_inner_dot]
  exact dot_cross_self _ _

theorem radialCross_norm_sq (x y : E3) :
    ‖radialCross x y‖^2 = ‖x‖^2 * ‖y‖^2 - ⟪x,y⟫_ℝ^2 := by
  have h := cross_dot_cross (WithLp.ofLp x) (WithLp.ofLp y)
    (WithLp.ofLp x) (WithLp.ofLp y)
  rw [←real_inner_dot x x,←real_inner_dot y y,
    ←real_inner_dot x y,←real_inner_dot y x] at h
  change ⟪radialCross x y,radialCross x y⟫_ℝ = _ at h
  simpa only [real_inner_self_eq_norm_sq,real_inner_comm y x,pow_two] using h

theorem radialCross_smooth : ContDiff ℝ ∞ (fun p : E3 × E3 => radialCross p.1 p.2) := by
  apply PiLp.contDiff_toLp.comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun p : E3 × E3 => p.1 1 * p.2 2 - p.1 2 * p.2 1)
    fun_prop
  · change ContDiff ℝ ∞ (fun p : E3 × E3 => p.1 2 * p.2 0 - p.1 0 * p.2 2)
    fun_prop
  · change ContDiff ℝ ∞ (fun p : E3 × E3 => p.1 0 * p.2 1 - p.1 1 * p.2 0)
    fun_prop

theorem radialCross_independent {x y : E3} (hx : ‖x‖=1)
    (hxy : ⟪x,y⟫_ℝ=0) (hy : y≠0) : LinearIndependent ℝ ![y,radialCross x y] := by
  have hn : radialCross x y ≠ 0 := by
    intro hz
    have h := radialCross_norm_sq x y
    rw [hz,norm_zero,hx,hxy] at h
    have hy' := norm_pos_iff.mpr hy
    nlinarith
  apply LinearIndependent.pair_iff.mpr
  intro a b hab
  have he := congrArg (fun v : E3 => ⟪y,v⟫_ℝ) hab
  simp only [inner_add_right,real_inner_smul_right,radialCross_right,
    real_inner_self_eq_norm_sq,inner_zero_right,mul_zero,add_zero] at he
  have ha : a=0 := (mul_eq_zero.mp he).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy))
  rw [ha,zero_smul,zero_add] at hab
  exact ⟨ha,(smul_eq_zero.mp hab).resolve_right hn⟩

end Poincare4D.CanonicalSphereArcNormal
