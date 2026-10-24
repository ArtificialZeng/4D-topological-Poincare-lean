import SeamSourcePolar
import C3OutsideTimeZeroTarget

/-! Original outside seam of the SAME original disk map. The source chart is
an actual open partial homeomorphism across time zero. Its smooth structure is
local to these seam coordinates; no global natural-complex smoothness is asserted.
No successful immersion/source-chart proof is included among the hypotheses. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3OriginalOutsideSeamNative
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly
open ActualTruncatedThirdCoreIncidence (truncC3Map)
open ActualC3OutsideSeamSource
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily)
open ManifoldRelativeImmersion (JFour)

def originalOutsideSeamNativeTarget : Prop :=
  ∀ (T : LevelTree) (w : Vertex T 2),
    letI := ThreeStageSmoothAtlas.lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := ThreeStageSmoothAtlas.lIsManifold (ieFamily T (T.children 1 w).1)
    ∃ (f : OriginalExpandedDisk T w → ieSet T (T.children 1 w).1)
      (ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w)),
      Continuous f ∧
      (∀ y, f (originalDiskGluing T w y) = truncC3Map T w y) ∧
      range f = range (truncC3Map T w) ∧
      ψ.source = sourceBox ∧ ψ.target = targetSet T w ∧
      (∀ x ∈ ψ.source, (ψ x : ℂ) = sourceMap (T.kinkCount 2 w) x) ∧
      (∀ x ∈ sourceBox,
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ) JFour ∞ (f ∘ ψ) x ∧
        MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) JFour (f ∘ ψ) x ∧
        Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) JFour (f ∘ ψ) x))

end Poincare4D.ActualC3OriginalOutsideSeamNative
#print Poincare4D.ActualC3OriginalOutsideSeamNative.originalOutsideSeamNativeTarget
