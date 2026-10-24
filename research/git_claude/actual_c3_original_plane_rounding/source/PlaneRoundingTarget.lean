import RoundedNativeMain
import SmoothInverse

/-! # CL-RESUME-C3-ORIGINAL-PLANE-ROUNDING: frozen target

The consumer is root's compact modification of the SAME original disk (frozen `00954aa6c`). The negative rounding is
expressed in the ORIGINAL complex source plane, not only in `ℝ²` chart coordinates.

The statement is for EVERY original `T`, `w` with sign `true` and EVERY `x` in the original `readoutRect`, with the
ORIGINAL native instances. There are `e : OpenPartialHomeomorph (ℝ × ℝ) ℂ` and `j : ℂ → ieSet T (parent w)` such that:
- `x ∈ e.source ⊆ readoutRect`, and `e y = originalSourceCollar (kinkCount 2 w) true y` on the source;
- on `e.target`, `j z` is the ORIGINAL chart `lChartDiffeo (readoutIndex T w hk)` applied to
  `creaseMap (smoothCrease ε) (e.symm z) + readoutShift T w`;
- `j` is `ContMDiffAt ∞` and `MDifferentiableAt 𝓘(ℝ, ℂ) JFour`, with injective `mfderiv`, at every point of `e.target`;
- for every `y` in the source, `j (originalSourceCollar m true y)` is that chart at `creaseMap … y + shift`.

The SAME `ε = 1/1024` (Codex `4dc1b8274`), the same scalar, the same source marking and the same ambient chart are used.
There is no rank, containment or diffeomorphism assumption.

NOT claimed: a whole-original-disk immersion or the seam. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3OriginalPlaneRounding
open Set Metric Function Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (JFour)
open ActualC3NativeRadiusReadout (readoutRect)
open ActualC3NegativeNativeReadout (readoutIndex readoutShift)
open ActualC3SmoothCrease (creaseMap smoothCrease)
open ActualOriginalC3TransverseAssembly (originalSourceCollar)

/-- **The frozen target.** -/
def originalPlaneRoundingTarget : Prop :=
  ∀ (T : LevelTree) (w : Vertex T 2) (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ x ∈ readoutRect,
      ∃ (e : OpenPartialHomeomorph (ℝ × ℝ) ℂ) (j : ℂ → ieSet T (T.children 1 w).1),
        x ∈ e.source ∧ e.source ⊆ readoutRect ∧
        (∀ y ∈ e.source, e y = originalSourceCollar (T.kinkCount 2 w) true y) ∧
        (∀ z ∈ e.target, j z = (lChartDiffeo (ieFamily T (T.children 1 w).1) (readoutIndex T w hk)).toPartialEquiv
          (creaseMap (smoothCrease (1/1024)) (e.symm z) + readoutShift T w)) ∧
        (∀ z ∈ e.target, ContMDiffAt 𝓘(ℝ, ℂ) JFour ∞ j z ∧ MDifferentiableAt 𝓘(ℝ, ℂ) JFour j z ∧
          Injective (mfderiv 𝓘(ℝ, ℂ) JFour j z)) ∧
        (∀ y ∈ e.source, j (originalSourceCollar (T.kinkCount 2 w) true y) =
          (lChartDiffeo (ieFamily T (T.children 1 w).1) (readoutIndex T w hk)).toPartialEquiv
            (creaseMap (smoothCrease (1/1024)) y + readoutShift T w))

theorem originalPlaneRoundingExactRaw (h : originalPlaneRoundingTarget) : originalPlaneRoundingTarget := h

end Poincare4D.ActualC3OriginalPlaneRounding
#print axioms Poincare4D.ActualC3OriginalPlaneRounding.originalPlaneRoundingTarget
