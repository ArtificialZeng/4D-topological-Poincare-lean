import FullC3CoverPartialMain
import JunctionFinalMain
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFullC3ImageCover
/-- The full original closed child plus entire original attachment cylinder,
including both signs, time zero and both junctions. No covering premise remains. -/
theorem fullC3ImageCoverTarget_holds : fullC3ImageCoverTarget :=
  fullC3ImageCover_of_junction
    ActualJunctionTrackPieceCover.junctionTrackPieceCoverTarget_holds
open Set
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas (lChartedSpace)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualTruncatedThirdCoreIncidence (truncC3Map)

/-- Literal original image-cover consumer, now unconditional. -/
theorem fullC3ImageCover_raw :
    ∀ (T : LevelTree) (_hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
      letI := lChartedSpace (ieFamily T (T.children 1 w).1)
      ∃ (n : ℕ) (e : Fin n → ℂ → ieSet T (T.children 1 w).1) (K : Fin n → Set ℂ),
        (∀ i, ContMDiff IPlane JFour ∞ (e i)) ∧ (∀ i, IsCompact (K i)) ∧
        range (truncC3Map T w) ⊆ ⋃ i, e i '' K i :=
  fullC3ImageCoverTarget_holds
end Poincare4D.ActualFullC3ImageCover
#print axioms Poincare4D.ActualFullC3ImageCover.fullC3ImageCoverTarget_holds
