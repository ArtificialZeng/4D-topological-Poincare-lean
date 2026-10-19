import ActualJointPatch
import CriticalFiberCapture
import OriginalEndKernels

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualBoundaryCriticalCapture

open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseSlabCrossing ProperMorseHandleAttachment ProperCobordism ProperJointHandles
open AllStrataCommonCut ActualJointRoundingContract
open ActualThreeStratumJointPatch
open Poincare4D.ActualEndRoundingPatch
open Poincare4D.ActualInteriorMorseCorrection

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U : Set P))} {F : JointFamily U g f₀ f₁ u v N}

/-- The original 4-dimensional end model. -/
abbrev E4model := (𝓘(ℝ, Euclidean4))

/-- CP1 (bottom): every original critical point of `f₀` at the common value is
captured by the root support. -/
theorem bottom_critical_mem_allKernels [T2Space P] (A : JointRoundings F c η) (hc : c ∈ Icc u v)
    (x : P) (hx : f₀ x = c) (hcrit : IsCriticalPointAt E4model f₀ x) :
    bottom (U : Set P) x ∈ allKernels A := by
  let p : {p : {x : P // f₀ x ∈ Icc u v ∧ IsCriticalPointAt E4model f₀ x} // f₀ p.val = c} :=
    ⟨⟨x, ⟨by simpa only [hx] using hc, hcrit⟩⟩, hx⟩
  refine mem_iUnion.mpr ⟨.inr (.inl p), ?_⟩
  show bottom (U : Set P) x ∈ bottomKernel U (F.bottom.D p.val) (F.bottom.e p.val) (A.qB p).R₁
  have hq : closedHandle (F.bottom.D p.val) (0 : StandardHandle (F.bottom.k p.val) (4 - F.bottom.k p.val))
      = x := by
    rw [show closedHandle (F.bottom.D p.val) (0 : StandardHandle _ _)
        = (F.bottom.D p.val).χ (modelHandleMap (F.bottom.hk p.val) (handleHeight (F.bottom.D p.val))
            (handleRadius (F.bottom.D p.val)) (0 : StandardHandle _ _)) from rfl]
    rw [show modelHandleMap (F.bottom.hk p.val) (handleHeight (F.bottom.D p.val))
        (handleRadius (F.bottom.D p.val)) (0 : StandardHandle _ _) = 0 from by
      simp [modelHandleMap]]
    rw [(F.bottom.D p.val).map_zero, F.bottom.center p.val]
    rfl
  refine ⟨((0, 0) : StandardHandle (F.bottom.k p.val) (4 - F.bottom.k p.val) × unitInterval), ?_, ?_⟩
  · simp only [parameterKernel, Set.mem_setOf_eq]
    rw [show modelHandleMap (F.bottom.hk p.val) (handleHeight (F.bottom.D p.val))
        (handleRadius (F.bottom.D p.val)) (0 : StandardHandle _ _) = 0 from by
      simp [modelHandleMap]]
    simp only [morseNorm, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul, zero_add]
    exact sq_nonneg _
  · rw [show (F.bottom.e p.val : ℝ) = (F.bottom.e p.val : ℝ) from rfl]
    rw [F.bottom.zero p.val (0 : StandardHandle (F.bottom.k p.val) (4 - F.bottom.k p.val)), hq]

end Poincare4D.ActualBoundaryCriticalCapture
