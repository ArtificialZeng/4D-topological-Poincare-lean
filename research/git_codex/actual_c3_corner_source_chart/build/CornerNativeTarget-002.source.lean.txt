import SourceChartMain
import RadiusReadout

/-! Across the actual corner on the SAME original glued disk: a local source
chart makes the original map an immersion into the actual native atlas.
The source chart is topological; this is not a global smooth source atlas. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3CornerSourceChart
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly ActualC3CornerRadiusHomeomorph
open ActualThirdCoreTrack (crossingAngles normalColumns)
open ActualTruncatedThirdCoreIncidence (truncC3Map)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (ICoord JFour)
open ActualC3NativeRadiusReadout (readoutRect)

def cornerAffine (c : ℂ × ℂ) (y : ℝ × ℝ) : ℂ × ℂ :=
  normalColumns (crossingAngles false).1 (crossingAngles false).2 y + c

def cornerNativeTarget : Prop :=
  ∀ (T : LevelTree) (w : Vertex T 2),
    T.sign 1 (T.children 1 w).1 (T.children 1 w).2=false →
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∃ (f : OriginalExpandedDisk T w → ieSet T (T.children 1 w).1)
      (ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w))
      (O : Set (ℝ × ℝ)) (i : FIndex T (T.children 1 w).1) (c : ℂ × ℂ),
      Continuous f ∧ (∀ z, f (originalDiskGluing T w z)=truncC3Map T w z) ∧
      ψ.source=radiusTarget ∧ IsOpen O ∧ (7/64,7/64)∈O ∧ O⊆ψ.source ∧
      (∀ y∈ψ.source, (ψ y:ℂ)=originalSourceCollar (T.kinkCount 2 w) false (radiusInverse y)) ∧
      (∀ y∈O, ∃ h : cornerAffine c y∈fSrc T (T.children 1 w).1 i,
        f (ψ y)=fMap T (T.children 1 w).1 i ⟨cornerAffine c y,h⟩) ∧
      (∀ y∈O, MDifferentiableAt 𝓘(ℝ,ℝ × ℝ) JFour (f ∘ ψ) y ∧
        Injective (mfderiv 𝓘(ℝ,ℝ × ℝ) JFour (f ∘ ψ) y))

end Poincare4D.ActualC3CornerSourceChart
#print Poincare4D.ActualC3CornerSourceChart.cornerNativeTarget
