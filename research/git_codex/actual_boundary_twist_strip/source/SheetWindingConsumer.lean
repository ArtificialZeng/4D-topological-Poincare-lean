import SheetNormalWinding

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.ActualBoundaryTwistStrip
open ActualIntegerFramingObstruction

/-- Exact actual nonzero SHEET-normal loop and explicit homotopy consumer. -/
theorem exact_sheet_winding_consumer :
  ∃ e : ContinuousMap Circle Punctured,
    (∀ z, (e z:ℂ)=(z:ℂ).re-Complex.I*((z:ℂ).im/2)) ∧
    (∀ u : ℝ, (e (circleParameter ((u:ℝ):Turns)):ℂ)=
      (Real.cos (2*Real.pi*u):ℂ)-Complex.I*(Real.sin (2*Real.pi*u)/2)) ∧
    (∃ H : ContinuousMap.Homotopy e (standardTwist (-1)),
      ∀ t z, (H (t,z):ℂ)=(z:ℂ).re-Complex.I*(((1+(t:ℝ))/2)*(z:ℂ).im)) ∧
    integerWinding e= -1 := sheetNormalWindingTarget_holds

/-- The computed loop is tied to the actual differential of the strip at its
bottom boundary, with the ordered sheet-normal coordinates (x3,x4). -/
theorem actual_boundary_normal_winding :
    (∀ u : ℝ, (ellipse (circleParameter ((u:ℝ):Turns)):ℂ)=
      ((fderiv ℝ normalModel (u,0) (0,1)).1:ℂ)+
      Complex.I*((fderiv ℝ normalModel (u,0) (0,1)).2:ℂ)) ∧
    ellipse.Homotopic (standardTwist (-1)) ∧ integerWinding ellipse= -1 :=
  ⟨ellipse_is_actual_normal,⟨ellipseHomotopy⟩,ellipse_winding⟩

end Poincare4D.ActualBoundaryTwistStrip
