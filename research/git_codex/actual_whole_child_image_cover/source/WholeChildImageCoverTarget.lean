import ChildBoundaryPieceCoverMain
import ChildPieceCover

/-! Entire ORIGINAL child disk, using the completed actual collar and compact interior producers.
The same finite smooth family supplies both literal pointwise labels and the exact range inclusion.
No cover/chart/radius success premise is supplied. Parent track coverage is outside this target. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualWholeChildImageCover
open Set Metric Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas (lChartedSpace)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualTruncatedThirdCoreIncidence (truncC3Map)

def wholeChildImageCoverTarget : Prop :=
  ∀ (T : LevelTree) (_hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    ∃ (n : ℕ) (e : Fin n → ℂ → ieSet T (T.children 1 w).1) (L : Fin n → Set ℂ),
      (∀ i, ContMDiff IPlane JFour ∞ (e i)) ∧ (∀ i, IsCompact (L i)) ∧
      (∀ z : FiniteKinkCore.SourceDisk (T.kinkCount 2 w),
        ∃ i, ∃ x ∈ L i, e i x = truncC3Map T w (Sum.inl z)) ∧
      range (fun z : FiniteKinkCore.SourceDisk (T.kinkCount 2 w) => truncC3Map T w (Sum.inl z)) ⊆
        ⋃ i, e i '' L i

theorem wholeChildImageCoverExactRaw (h : wholeChildImageCoverTarget) : wholeChildImageCoverTarget := h
end Poincare4D.ActualWholeChildImageCover
#print axioms Poincare4D.ActualWholeChildImageCover.wholeChildImageCoverExactRaw
