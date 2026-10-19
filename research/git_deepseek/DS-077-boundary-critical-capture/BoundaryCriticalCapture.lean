import ActualJointPatch
import CriticalFiberCapture
import OriginalEndKernels

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualBoundaryCriticalCapture

open DifferentialGeometry.Topology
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

abbrev E4model := (𝓘(ℝ, Euclidean4))

/-- CP1 (bottom): original critical points of `f₀` at the common value are captured. -/
theorem bottom_critical_mem_allKernels [T2Space P] (A : JointRoundings F c η) (hc : c ∈ Icc u v)
    (x : P) (hx : f₀ x = c) (hcrit : IsCriticalPointAt E4model f₀ x) :
    bottom (U : Set P) x ∈ allKernels A := by
  let p : {p : {x : P // f₀ x ∈ Icc u v ∧ IsCriticalPointAt E4model f₀ x} // f₀ p.val = c} :=
    ⟨⟨x, ⟨by simpa only [hx] using hc, hcrit⟩⟩, hx⟩
  let D := F.bottom.D p.val
  let z : StandardHandle (F.bottom.k p.val) (4 - F.bottom.k p.val) :=
    (⟨(0 : EuclideanSpace ℝ (Fin (F.bottom.k p.val))), by simp [zero_le_one]⟩,
     ⟨(0 : EuclideanSpace ℝ (Fin (4 - F.bottom.k p.val))), by simp [zero_le_one]⟩)
  have hzero : modelHandleMap (F.bottom.hk p.val) (handleHeight D) (handleRadius D) z = 0 := by
    simp only [z, modelHandleMap]
    funext i
    simp [recombine]
  have hχ : closedHandle D z = x := by
    rw [show closedHandle D z = D.χ (modelHandleMap (F.bottom.hk p.val) (handleHeight D)
        (handleRadius D) z) from rfl, hzero, D.map_zero, F.bottom.center p.val]
  refine mem_iUnion.mpr ⟨.inr (.inl p), ?_⟩
  show bottom (U : Set P) x ∈ bottomKernel U D (F.bottom.e p.val) (A.qB p).R₁
  refine ⟨(z, 0), ?_, ?_⟩
  · simp only [parameterKernel, Set.mem_ofPred_eq]
    rw [hzero]
    have hm0 : morseNorm 4 (0 : MorseModel 4) = 0 := by simp [morseNorm]
    rw [hm0]
    simp
    positivity
  · rw [F.bottom.zero p.val z, hχ]

/-- CP1 (top): original critical points of `f₁` at the common value are captured. -/
theorem top_critical_mem_allKernels [T2Space P] (A : JointRoundings F c η) (hc : c ∈ Icc u v)
    (x : U) (hx : f₁ x = c) (hcrit : IsCriticalPointAt E4model f₁ x) :
    top (U : Set P) x ∈ allKernels A := by
  let p : {p : {x : U // f₁ x ∈ Icc u v ∧ IsCriticalPointAt E4model f₁ x} // f₁ p.val = c} :=
    ⟨⟨x, ⟨by simpa only [hx] using hc, hcrit⟩⟩, hx⟩
  let D := F.top.D p.val
  let z : StandardHandle (F.top.k p.val) (4 - F.top.k p.val) :=
    (⟨(0 : EuclideanSpace ℝ (Fin (F.top.k p.val))), by simp [zero_le_one]⟩,
     ⟨(0 : EuclideanSpace ℝ (Fin (4 - F.top.k p.val))), by simp [zero_le_one]⟩)
  have hzero : modelHandleMap (F.top.hk p.val) (handleHeight D) (handleRadius D) z = 0 := by
    simp only [z, modelHandleMap]
    funext i
    simp [recombine]
  have hχ : closedHandle D z = x := by
    rw [show closedHandle D z = D.χ (modelHandleMap (F.top.hk p.val) (handleHeight D)
        (handleRadius D) z) from rfl, hzero, D.map_zero, F.top.center p.val]
  refine mem_iUnion.mpr ⟨.inr (.inr p), ?_⟩
  show top (U : Set P) x ∈ topKernel U D (F.top.e p.val) (A.qT p).R₁
  refine ⟨(z, 0), ?_, ?_⟩
  · simp only [parameterKernel, Set.mem_ofPred_eq]
    rw [hzero]
    have hm0 : morseNorm 4 (0 : MorseModel 4) = 0 := by simp [morseNorm]
    rw [hm0]
    simp
    positivity
  · rw [F.top.zero p.val z, hχ]

end Poincare4D.ActualBoundaryCriticalCapture


#print axioms Poincare4D.ActualBoundaryCriticalCapture.bottom_critical_mem_allKernels
#print axioms Poincare4D.ActualBoundaryCriticalCapture.top_critical_mem_allKernels
