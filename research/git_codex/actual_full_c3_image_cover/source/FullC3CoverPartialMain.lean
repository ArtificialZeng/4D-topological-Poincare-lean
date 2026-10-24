import ZeroAngleAssembly
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFullC3ImageCover
open Set
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas (lChartedSpace)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualTruncatedThirdCoreIncidence (truncC3Map)

/-- Exact original consumer with its ONE remaining geometric input displayed. -/
theorem fullC3ImageCover_raw_of_junction
    (hj : ActualJunctionTrackPieceCover.junctionTrackPieceCoverTarget) :
    ∀ (T : LevelTree) (_hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
      letI := lChartedSpace (ieFamily T (T.children 1 w).1)
      ∃ (n : ℕ) (e : Fin n → ℂ → ieSet T (T.children 1 w).1) (K : Fin n → Set ℂ),
        (∀ i, ContMDiff IPlane JFour ∞ (e i)) ∧ (∀ i, IsCompact (K i)) ∧
        range (truncC3Map T w) ⊆ ⋃ i, e i '' K i :=
  fullC3ImageCover_of_junction hj
end Poincare4D.ActualFullC3ImageCover
#print axioms Poincare4D.ActualFullC3ImageCover.fullC3ImageCover_raw_of_junction
