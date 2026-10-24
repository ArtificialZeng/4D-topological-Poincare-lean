import SourceChartMain
import NegativeCorner

/-! # CL-RESUME-C3-NEGATIVE-SOURCE: frozen target

This is a genuine source chart on the SAME original expanded disk through the NEGATIVE corner, for every original `T`,
`w` with sign `true`. There are a continuous `f` and an open partial homeomorphism `ψ : ℝ × ℝ ⇀ OriginalExpandedDisk`
such that:
- `f ∘ originalDiskGluing = truncC3Map` on the WHOLE original source: the gluing formula holds pointwise;
- `ψ.source = {0 < t < 1/4, 0 < r < 1/4}` (the existing `radiusSource`), which contains `(1/8, 1/8)` and both radial
  sides;
- `(ψ x : ℂ) = originalSourceCollar m true x`;
- `ψ x` is the gluing of the ORIGINAL point `Sum.inr (t, radialSource m true r)`, with the time proofs derived, and
  `f (ψ x)` is the SAME original `truncC3Map` there.

This is a source chart only. NOT claimed: that the negative original image is differentiable, smooth or immersed; a
global smooth source atlas; time-zero seam smoothing; ambient isotopy; Whitney/DET; the final theorem. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3NegativeSourceChart
open Set Metric Function Topology unitInterval
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly (OriginalExpandedDisk originalDiskGluing originalSourceCollar)
open ActualThirdCoreTrack (radialSource)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ThreeStageSmoothAtlas.Incoming (ieSet)

/-- **The frozen target.** -/
def negativeSourceChartTarget : Prop :=
  ∀ (T : LevelTree) (w : Vertex T 2),
    T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true →
    ∃ (f : OriginalExpandedDisk T w → ieSet T (T.children 1 w).1)
      (ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w)),
      Continuous f ∧
      (∀ z, f (originalDiskGluing T w z) = truncC3Map T w z) ∧
      ψ.source = {x : ℝ × ℝ | 0 < x.1 ∧ x.1 < 1/4 ∧ 0 < x.2 ∧ x.2 < 1/4} ∧
      ((1/8 : ℝ), (1/8 : ℝ)) ∈ ψ.source ∧
      (∀ x ∈ ψ.source, (ψ x : ℂ) = originalSourceCollar (T.kinkCount 2 w) true x) ∧
      (∀ x ∈ ψ.source, ∃ (h0 : x.1 ∈ I) (h1 : ((⟨x.1, h0⟩ : I) : ℝ) ≤ t₁),
        ψ x = originalDiskGluing T w (Sum.inr ⟨(⟨x.1, h0⟩, radialSource (T.kinkCount 2 w) true x.2), h1⟩) ∧
        f (ψ x) = truncC3Map T w (Sum.inr ⟨(⟨x.1, h0⟩, radialSource (T.kinkCount 2 w) true x.2), h1⟩))

theorem negativeSourceChartExactRaw (h : negativeSourceChartTarget) : negativeSourceChartTarget := h

end Poincare4D.ActualC3NegativeSourceChart
#print axioms Poincare4D.ActualC3NegativeSourceChart.negativeSourceChartTarget
