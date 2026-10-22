import StripBoundaryGeometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.ActualBoundaryTwistStrip
open ActualIntegerFramingObstruction

def ellipseValue (a : ℝ) (z : Circle) : ℂ := (z:ℂ).re-Complex.I*(a*(z:ℂ).im)

theorem ellipseValue_nonzero {a : ℝ} (ha : 0<a) (z : Circle) : ellipseValue a z≠0 := by
  intro h
  have hr : (z:ℂ).re=0 := by simpa [ellipseValue] using congrArg Complex.re h
  have hh := congrArg Complex.im h
  have hi0 : a*(z:ℂ).im=0 := by
    have hn : -(a*(z:ℂ).im)=0 := by simpa [ellipseValue] using hh
    linarith
  have hi := (mul_eq_zero.mp hi0).resolve_left (ne_of_gt ha)
  exact z.coe_ne_zero (Complex.ext hr hi)

/-- The actual nonzero SHEET-normal ellipse loop. -/
def ellipse : ContinuousMap Circle Punctured where
  toFun z:=⟨ellipseValue (1/2) z,ellipseValue_nonzero (by norm_num) z⟩
  continuous_toFun:=by
    apply Continuous.subtype_mk
    unfold ellipseValue
    fun_prop

theorem ellipse_parameter (u : ℝ) :
    (ellipse (circleParameter ((u:ℝ):Turns)):ℂ)=
      (Real.cos (2*Real.pi*u):ℂ)-Complex.I*(Real.sin (2*Real.pi*u)/2) := by
  have hr : (circleParameter ((u:ℝ):Turns):ℂ).re=Real.cos (2*Real.pi*u) := by
    rw [circleParameter_coe,Circle.coe_exp]
    simp [Complex.exp_re]
  have hi : (circleParameter ((u:ℝ):Turns):ℂ).im=Real.sin (2*Real.pi*u) := by
    rw [circleParameter_coe,Circle.coe_exp]
    simp [Complex.exp_im]
  change ellipseValue (1/2) (circleParameter ((u:ℝ):Turns))=_
  unfold ellipseValue
  rw [hr,hi]
  push_cast
  ring

theorem ellipse_is_actual_normal (u : ℝ) :
    (ellipse (circleParameter ((u:ℝ):Turns)):ℂ)=
      ((fderiv ℝ normalModel (u,0) (0,1)).1:ℂ)+
      Complex.I*((fderiv ℝ normalModel (u,0) (0,1)).2:ℂ) := by
  rw [ellipse_parameter,bottom_normal_derivative]
  dsimp
  push_cast
  ring

theorem negative_standard_value (z : Circle) :
    (standardTwist (-1) z:ℂ)=starRingEnd ℂ (z:ℂ) := by
  change ((z^(-1:ℤ):Circle):ℂ)=_
  simpa only [zpow_neg_one] using Circle.coe_inv_eq_conj z

/-- Explicit nonzero homotopy of SHEET-normal loops; it does not compare to
any prescribed normal-to-DISK section or its original integer. -/
def ellipseHomotopy : ContinuousMap.Homotopy ellipse (standardTwist (-1)) where
  toFun p:=⟨ellipseValue ((1+(p.1:ℝ))/2) p.2,
    ellipseValue_nonzero (by have h:=p.1.property.1; linarith) p.2⟩
  continuous_toFun:=by
    apply Continuous.subtype_mk
    unfold ellipseValue
    fun_prop
  map_zero_left:=by
    intro z
    apply Subtype.ext
    change ellipseValue ((1+((0:unitInterval):ℝ))/2) z=ellipseValue (1/2) z
    norm_num
  map_one_left:=by
    intro z
    apply Subtype.ext
    change ellipseValue ((1+((1:unitInterval):ℝ))/2) z=(standardTwist (-1) z:ℂ)
    rw [negative_standard_value]
    norm_num
    apply Complex.ext <;> simp [ellipseValue]

theorem ellipse_winding : integerWinding ellipse= -1 :=
  (integerWinding_homotopy ⟨ellipseHomotopy⟩).trans negative_standard_twist

theorem sheetNormalWindingTarget_holds : sheetNormalWindingTarget := by
  refine ⟨ellipse,?_,ellipse_parameter,⟨ellipseHomotopy,?_⟩,ellipse_winding⟩
  · intro z
    change ellipseValue (1/2) z=_
    unfold ellipseValue
    push_cast
    ring
  · intro t z
    change ellipseValue ((1+(t:ℝ))/2) z=_
    unfold ellipseValue
    push_cast
    ring

end Poincare4D.ActualBoundaryTwistStrip
