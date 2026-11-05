import MaskedResidualGlobalSignsTarget
import NativeChartGlobalSignBridgeMain
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.LocallyConstant.Basic

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMaskedResidualGlobalSigns
open ManifoldRelativeImmersion (JFour ICoord)
open ActualNativeChartGlobalSignBridge

theorem continuous_parameter_restriction {η η0 : ℝ} (hlt : η<η0) :
    Continuous (fun v : ball (0:ℂ) η=>
      (⟨v.val,ball_subset_ball hlt.le v.property⟩ : ball (0:ℂ) η0)) :=
  continuous_subtype_val.subtype_mk _

/-- The actual ambient-orientation/chart gauge is pulled back along the
true continuous physical path into that SAME chart. Connectedness is on the
actual old complex parameter ball, not an assumed constant preferred frame. -/
theorem computed_chart_gauge_on_ball {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (η : ℝ) (hη : 0<η) (gamma : ball (0:ℂ) η → X)
    (hgamma : Continuous gamma) (hsource : ∀ v,gamma v∈c.source) :
    let delta := actualChartOrientationGauge oX c (gamma ⟨0,mem_ball_self hη⟩)
    (delta=1 ∨ delta= -1) ∧
      ∀ v : ball (0:ℂ) η,actualChartOrientationGauge oX c (gamma v)=delta := by
  let : PreconnectedSpace (ball (0:ℂ) η) :=
    Subtype.preconnectedSpace (convex_ball (0:ℂ) η).isPreconnected
  let liftGamma : ball (0:ℂ) η → c.source := fun v=>⟨gamma v,hsource v⟩
  have hLift : Continuous liftGamma := hgamma.subtype_mk _
  have hBridge := actual_native_chart_global_sign_bridge X oX c
  have hPull : IsLocallyConstant (fun v : ball (0:ℂ) η=>
      actualChartOrientationGauge oX c (gamma v)) :=
    hBridge.2.1.comp_continuous hLift
  refine ⟨hBridge.1 ⟨gamma ⟨0,mem_ball_self hη⟩,hsource _⟩,?_⟩
  intro v
  exact hPull.apply_eq_of_preconnectedSpace v ⟨0,mem_ball_self hη⟩

theorem integer_units_mul (a b : ℤ) (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) :
    a*b=1 ∨ a*b= -1 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num

end Poincare4D.ActualMaskedResidualGlobalSigns
#print axioms Poincare4D.ActualMaskedResidualGlobalSigns.computed_chart_gauge_on_ball
