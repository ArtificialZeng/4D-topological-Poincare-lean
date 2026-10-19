import ActualJointPatch
import NativeEndBoundary
import TopCorrectionRegularity

/-! Actual end-kernel points have small ORIGINAL Morse coordinates. No boundary
chart or representation certificate is assumed as an extra input. -/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualJointBoundaryRegularity

open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperMorseHandleAttachment ProperMorseSlabCrossing
open ActualEndRoundingPatch

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] (U : Opens P)
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace

theorem bottom_kernel_end_coordinates {k : ℕ} {hk : k ≤ 4} {c : ℝ} {f : P → ℝ}
    (D : MorseChart 4 k hk c fourModel f) (e : unitInterval) (R : ℝ) (hR : 0 ≤ R)
    (x : P) (hx : bottom (U : Set P) x ∈ bottomKernel U D e R) :
    ∃ y : MorseModel 4, morseNorm 4 y ≤ R ∧ D.χ y = x := by
  obtain ⟨a, ha, heq⟩ := hx
  let y := modelHandleMap hk (handleHeight D) (handleRadius D) a.1
  have he : 0 ≤ (e : ℝ) * (a.2 : ℝ) := mul_nonneg e.property.1 a.2.property.1
  have hn : 0 ≤ morseNorm 4 y := norm_nonneg _
  have hbound : morseNorm 4 y ≤ R := by
    change morseNorm 4 y ^ 2 + (e : ℝ) * (a.2 : ℝ) ≤ R ^ 2 at ha
    nlinarith
  refine ⟨y, hbound, ?_⟩
  exact congrArg (fun z : CappedCylinder (U : Set P) => z.val.1) heq

theorem top_kernel_end_coordinates {k : ℕ} {hk : k ≤ 4} {c : ℝ} {f : U → ℝ}
    (D : MorseChart 4 k hk c fourModel f) (e : unitInterval) (R : ℝ) (hR : 0 ≤ R)
    (x : U) (hx : top (U : Set P) x ∈ topKernel U D e R) :
    ∃ y : MorseModel 4, morseNorm 4 y ≤ R ∧ D.χ y = x := by
  obtain ⟨a, ha, heq⟩ := hx
  let y := modelHandleMap hk (handleHeight D) (handleRadius D) a.1
  have he : 0 ≤ (e : ℝ) * (a.2 : ℝ) := mul_nonneg e.property.1 a.2.property.1
  have hn : 0 ≤ morseNorm 4 y := norm_nonneg _
  have hbound : morseNorm 4 y ≤ R := by
    change morseNorm 4 y ^ 2 + (e : ℝ) * (a.2 : ℝ) ≤ R ^ 2 at ha
    nlinarith
  refine ⟨y, hbound, ?_⟩
  apply Subtype.ext
  exact congrArg (fun z : CappedCylinder (U : Set P) => z.val.1) heq

end Poincare4D.ActualJointBoundaryRegularity

#print axioms Poincare4D.ActualJointBoundaryRegularity.bottom_kernel_end_coordinates
#print axioms Poincare4D.ActualJointBoundaryRegularity.top_kernel_end_coordinates
