import WhiteheadHookSliceGeometry
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-! Specification only. No proof of this proposition is asserted. -/
noncomputable section
set_option autoImplicit false
open Set Metric Real
open Poincare4D.BingShrinking.Whitehead

namespace WhiteheadTiltedArcContract

/-- Proposed original hook-B split graph, against the original complete arc I.
This is deliberately not a theorem and introduces no new model geometry. -/
def ActualHookBArcISpec : Prop :=
  ∀ (a ε : ℝ), 0 < a → a < hookDmin 2 → (ε = -1 ∨ ε = 1) →
  let D : Set ℂ := closedBall 0 2
  let g : ℂ → ℝ := fun z => cB - 2 * π + ε * Real.arccos (a / hookD z) / κH
  let arcSource : Set (Real.Angle × ℂ) :=
    ((fun s : ℝ => (s : Real.Angle)) '' Ioo sW4 sW1) ×ˢ D
  ∃ h : ℂ → ℝ,
    LipschitzOnWith (1 / 8192) h D ∧
    (∀ z ∈ D, sW4 < h z ∧ h z < sW1 ∧ ΘI (h z) ∈ Icc (sW3 - 2 * π) sW4) ∧
    (∀ z ∈ D, ΘI (h z) = g ((tubeChart ((h z : Real.Angle), z)).2)) ∧
    (∀ (s : ℝ) (z : ℂ), sW4 < s → s < sW1 → z ∈ D →
      ((tubeChart ((s : Real.Angle), z)).1 =
        (g ((tubeChart ((s : Real.Angle), z)).2) : Real.Angle) ↔ s = h z)) ∧
    tubeChart '' arcSource ∩ {x : Real.Angle × ℂ | x.1 = (g x.2 : Real.Angle)} =
      tubeChart '' ((fun z : ℂ => ((h z : Real.Angle), z)) '' D)

#check ActualHookBArcISpec
#check tubeChart_arcI
#check WI_of_ge
#check AI_of_ge
#check ContractingWith.fixedPoint
#check ContractingWith.fixedPoint_lipschitz_in_map
#check Real.hasDerivAt_arccos
#check Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le
#print axioms ActualHookBArcISpec
end WhiteheadTiltedArcContract
