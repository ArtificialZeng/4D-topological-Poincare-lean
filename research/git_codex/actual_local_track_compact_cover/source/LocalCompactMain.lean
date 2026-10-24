import LocalCompactCore
import CompactChartPiece
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualLocalTrackCompactCover
open Set Metric Function Topology unitInterval
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualThirdCoreTrack (radialSource)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ThreeStageSmoothAtlas (lChartedSpace lIsManifold)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily)
open ManifoldRelativeImmersion (IPlane JFour)

/-- Actual generic producer discharged, original inputs only. -/
theorem localTrackCompactCoverTarget_holds : localTrackCompactCoverTarget :=
  localTrackCompactCover_of_chartCover ActualCompactChartPieceCover.chartCompactPieceCoverTarget_holds

/-- Exact original-map finite-image consumer, no smooth extension/cover premise. -/
theorem localTrackCompactCover_raw :
  ∀(T:LevelTree)(w:Vertex T 2)(b:Bool)(K:Set ℂ), IsCompact K → K⊆branchRegion b →
    letI:=lChartedSpace (ieFamily T (T.children 1 w).1)
    letI:=lIsManifold (ieFamily T (T.children 1 w).1)
    ∃n:ℕ,∃e:Fin n→ℂ→ieSet T (T.children 1 w).1,∃L:Fin n→Set ℂ,
      (∀i,ContMDiff IPlane JFour ∞ (e i)) ∧ (∀i,IsCompact (L i)) ∧
      (∀z∈K,∀ht:z.re∈I,∀hc:z.re≤t₁,
        ∃i,z∈L i ∧ e i z=truncC3Map T w (Sum.inr ⟨(⟨z.re,ht⟩,
          radialSource (T.kinkCount 2 w) (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) z.im),hc⟩)) ∧
      originalBranchImage T w K ⊆ ⋃i,e i '' L i := localTrackCompactCoverTarget_holds
end Poincare4D.ActualLocalTrackCompactCover
#print axioms Poincare4D.ActualLocalTrackCompactCover.localTrackCompactCoverTarget_holds
#print axioms Poincare4D.ActualLocalTrackCompactCover.localTrackCompactCover_raw
