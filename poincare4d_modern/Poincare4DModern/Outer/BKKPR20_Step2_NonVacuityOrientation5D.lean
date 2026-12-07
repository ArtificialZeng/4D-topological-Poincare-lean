import Poincare4DModern.Outer.BKKPR20_ActiveEndToEndBridge5D
import Poincare4DModern.Outer.BKKPR20_Step1_W2NonVacuitySource5D

/-! Concrete orientation and tracked bottom homotopy for the Euclidean
Step 1B local-birth model. These facts do not assume controlled shell paths. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- Canonical induced orientation on any regular middle level of the
concrete Euclidean capped-cylinder model. -/
def step2ModelMiddleOrientation5D
    (S : BoundedSpreadPure23Data5D isOpen_univ w2ModelCappedEndData
      (Homeomorph.Set.univ Euc4) w2ModelRadius) :
    letI : ChartedSpace Euc4 (BKKPR20MiddleLevel5D S) :=
      regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
    letI : IsManifold (𝓘(ℝ,Euc4)) ∞ (BKKPR20MiddleLevel5D S) :=
      (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
    SmoothOrientation4D (BKKPR20MiddleLevel5D S) := by
  let : ChartedSpace Euc4 (BKKPR20MiddleLevel5D S) :=
    regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
  let : IsManifold (𝓘(ℝ,Euc4)) ∞ (BKKPR20MiddleLevel5D S) :=
    (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
  let O : SmoothOrientation 4 (BKKPR20MiddleLevel5D S) :=
    inducedRegularLevelOrientation_4d_general
      (smoothOrientation_of_product_interval (Set.univ : Set Euc4) (SmoothOrientation.euclidean 4))
      S.F_self_smooth_int S.regular_level_five_halves
  exact ⟨O.chartSign,O.chartSign_eq_pm_one,O.chartSign_compat,O.chartSign_locallyConstant⟩

/-- The product model has literally the identity as its bottom retraction. -/
def step2ModelL0 :
    (w2ModelCappedEndData.r₀.comp (cappedBottom (Set.univ : Set Euc4))).Homotopy
      (ContinuousMap.id Euc4) :=
  ContinuousMap.Homotopy.refl (ContinuousMap.id Euc4)

theorem step2ModelL0_apply (x : Euc4) (t : unitInterval) :
    step2ModelL0 (t,x) = x := rfl

theorem step2ModelRadius_small : ∀ t : HalfLine, w2ModelRadius t ≤ 1/8 := by
  intro t
  change (1/32 : ℝ) ≤ 1/8
  norm_num

/-- In the model the tracked homotopy is stationary, so this bound holds
for every proper control witness carried by the actual pure 2/3 data. -/
theorem step2ModelL0_track
    (S : BoundedSpreadPure23Data5D isOpen_univ w2ModelCappedEndData
      (Homeomorph.Set.univ Euc4) w2ModelRadius) :
    ∀ (x : Euc4) (t : unitInterval),
      dist (S.Wctrl.r (cappedBottom (Set.univ : Set Euc4) (step2ModelL0 (t,x))))
        (S.Wctrl.r (cappedBottom (Set.univ : Set Euc4) x)) <
          w2ModelRadius (S.Wctrl.r (cappedBottom (Set.univ : Set Euc4) (step2ModelL0 (t,x)))) := by
  intro x t
  rw [step2ModelL0_apply,dist_self]
  exact w2ModelRadius.pos _

#print axioms step2ModelMiddleOrientation5D
#print axioms step2ModelL0
#print axioms step2ModelL0_apply
#print axioms step2ModelRadius_small
#print axioms step2ModelL0_track

end Poincare4DModern.Outer
