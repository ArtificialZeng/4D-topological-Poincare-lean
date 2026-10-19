import ActualJointPatch
import CriticalFiberCapture
import OriginalEndKernels

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualBoundaryCriticalCapture

open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open ActualThreeStratumJointPatch
open Poincare4D.ActualInteriorMorseCorrection
open Poincare4D.ActualEndRoundingPatch

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U : Set P))} {F : JointFamily U g f₀ f₁ u v N}

/-- The original 4-dimensional end model. -/
abbrev E4model := (𝓘(ℝ, Euclidean4))

-- CP1 draft (target statements); proof work continues in the next session.
theorem bottom_critical_mem_allKernels (A : JointRoundings F c η) (hc : c ∈ Icc u v)
    (x : P) (hx : f₀ x = c) (hcrit : IsCriticalPointAt E4model f₀ x) :
    bottom (U : Set P) x ∈ allKernels A := by
  sorry

end Poincare4D.ActualBoundaryCriticalCapture
