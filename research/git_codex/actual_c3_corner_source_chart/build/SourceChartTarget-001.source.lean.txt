import OriginalDiskNativeMain
import CornerFormula
import RadiusTarget

/-! Original disk chart across the positive C3 corner. Coordinates are the
actual radius pair. This is a topological source chart, not a global smooth
atlas, and does not claim the old parameterization is differentiable. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualC3CornerSourceChart
open Set Metric Function Topology unitInterval
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly
open ActualC3CornerRadiusHomeomorph (radiusSource radiusTarget radiusInverse)
open ActualThirdCoreTrack (radialSource)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ThreeStageSmoothAtlas.Incoming (ieSet)

def sourceChartTarget : Prop :=
  ∀ (T : LevelTree) (w : Vertex T 2),
    T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = false →
    ∃ (f : OriginalExpandedDisk T w → ieSet T (T.children 1 w).1)
      (ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w)),
      Continuous f ∧
      (∀ y, f (originalDiskGluing T w y) = truncC3Map T w y) ∧
      ψ.source = radiusTarget ∧
      ((7/64 : ℝ), (7/64 : ℝ)) ∈ ψ.source ∧
      (∀ y ∈ ψ.source, (ψ y : ℂ) =
        originalSourceCollar (T.kinkCount 2 w) false (radiusInverse y)) ∧
      (∀ y ∈ ψ.source, ∃ (h0 : (radiusInverse y).1 ∈ I)
        (h1 : ((⟨(radiusInverse y).1, h0⟩ : I) : ℝ) ≤ t₁),
        f (ψ y) = truncC3Map T w (Sum.inr ⟨(⟨(radiusInverse y).1,h0⟩,
          radialSource (T.kinkCount 2 w) false (radiusInverse y).2),h1⟩))

end Poincare4D.ActualC3CornerSourceChart
#print Poincare4D.ActualC3CornerSourceChart.sourceChartTarget
