import PlacementGeometryR2
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.PlacementContractR2
open FiniteBranchingPlumbingTower Consumers GlobalSelfPlumbing ThreadingContract

/-- Source-level output, entirely inside the old stage. No raw model or fixed collar. -/
structure SourcePlacement {Q : LevelTree} (G : GeometricTower Q 5) where
  tree : LevelTree
  defining : SBDefiningData tree
  retainedGeometry : RetainedGeometry defining
  intoTower : C(defining.K,Stage Q 5)
  embedding : IsEmbedding intoTower
  negative_eq : intoTower '' range defining.closedAttaching = range (rootAttaching Q 5)
  boundary_meet : range intoTower ∩ physicalBoundary Q 5 = range (rootAttaching Q 5)
  stage_frontier : frontier (range intoTower) = intoTower '' defining.positiveFrontier
  four_spines : ∀ j : Fin 4,
    intoTower '' (defining.q '' (fun x => (defining.finiteModel 5 x).val) ''
      PlacementContract.lowerSpine tree defining.spines 5 ⟨j.val,by omega⟩) =
      lowerSpine G.spines ⟨j.val,by omega⟩
  smooth_retained : letI := retainedGeometry.retainedCharts; letI := G.smoothStage.charts;
    SmoothEmbedding4 (fun x : defining.Retained => intoTower x.val)
  smooth_regular : letI := retainedGeometry.regularCharts; letI := G.smoothStage.charts;
    SmoothEmbedding4 (fun x : retainedGeometry.regular => intoTower x.val)

/-- UNPROVED geometric six-stage target on the specified finite presentation class. -/
def sourceTheorem51Target : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 5), Nonempty (SourcePlacement G)

structure RawModelComparison {Q : LevelTree} {G : GeometricTower Q 5} (S : SourcePlacement G) where
  root : PlacementContract.RootCoordinates Q S.tree
  model : CoreCassonTarget.CandidateCassonSpace S.tree ≃ₜ S.defining.Retained
  model_root : ∀ a, (model (CoreCassonTarget.attachingMap S.tree a)).val = S.defining.openAttaching a
  model_finite : ∀ n x (hx : InfiniteBranchingPlumbingTower.wholeInclusion S.tree n x ∈
      CoreCassonTarget.retainedSet S.tree),
    (model ⟨InfiniteBranchingPlumbingTower.wholeInclusion S.tree n x,hx⟩).val =
      S.defining.q (S.defining.finiteModel n x).val
  negative_marking : ∀ a, S.intoTower (S.defining.closedAttaching (root.full a)) = rootAttaching Q 5 a

/-- UNPROVED per-output raw/corrected model comparison, not part of printed 5.1. -/
def rawModelComparisonTarget {Q : LevelTree} {G : GeometricTower Q 5} (S : SourcePlacement G) : Prop :=
  Nonempty (RawModelComparison S)

/-- Original tower placement and selected closed collar, outside the source theorem. -/
structure SixStageGeometry {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 4) N] {Q : LevelTree} (F : FramedTower N Q) where
  geometric : GeometricTower Q 5
  tower_smooth : letI := geometric.smoothStage.interiorCharts;
    SmoothEmbedding4 (fun x : PhysicalInterior Q 5 => F.tower.e x.val)
  collarCut : ℝ
  collarCut_pos : 0 < collarCut
  collarCut_lt : collarCut < F.cut
  closedFrame : C(PlacementContract.ClosedCollar Q collarCut,Stage Q 5)
  closedFrame_embedding : IsEmbedding closedFrame
  frame_eq : ∀ x : OpenCollar Q F.cut,
    F.tower.e (closedFrame (PlacementContract.collarToClosed Q collarCut F.cut collarCut_lt x)) = F.frame x
  closed_root : ∀ a : FiniteKinkPorts.OuterTorus (rootKinks Q),
    ∀ x : PlacementContract.ClosedCollar Q collarCut,
      x.val = (⟨a.1.val,sphere_subset_closedBall a.1.property⟩,a.2) →
        closedFrame x = rootAttaching Q 5 a

structure CollarLift {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 4) N]
    {Q : LevelTree} {F : FramedTower N Q} (C : SixStageGeometry F)
    (S : SourcePlacement C.geometric) where
  collar : C(OpenCollar Q F.cut,S.defining.Retained)
  collar_embedding : IsEmbedding collar
  collar_root : ∀ a : CoreCassonTarget.OpenAttachingRegion Q, ∀ x : OpenCollar Q F.cut,
    x.val = CoreCassonTarget.standardAttachingMap Q a →
      S.intoTower (collar x).val = rootOpenIn Q a
  collar_frame : ∀ x, F.tower.e (S.intoTower (collar x).val) = F.frame x
  closedCollar : C(PlacementContract.ClosedCollar Q C.collarCut,S.defining.K)
  closedCollar_embedding : IsEmbedding closedCollar
  closedCollar_eq : ∀ z, S.intoTower (closedCollar z) = C.closedFrame z
  collar_restrict : ∀ x, (collar x).val =
    closedCollar (PlacementContract.collarToClosed Q C.collarCut F.cut C.collarCut_lt x)

/-- UNPROVED per-output geometric lift; not row10 normalization. -/
def collarLiftTarget {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 4) N]
    {Q : LevelTree} {F : FramedTower N Q} (C : SixStageGeometry F)
    (S : SourcePlacement C.geometric) : Prop := Nonempty (CollarLift C S)

structure ControlledSBPlacement {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 4) N] {Q : LevelTree} {F : FramedTower N Q}
    (C : SixStageGeometry F) where
  source : SourcePlacement C.geometric
  raw : RawModelComparison source
  lift : CollarLift C source

def controlledSBPlacementTargetR2 : Prop :=
  ∀ (N : Type) [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanHalfSpace 4) N] [IsManifold (𝓡∂ 4) ∞ N]
    (Q : LevelTree) (F : FramedTower N Q) (C : SixStageGeometry F),
      Nonempty (ControlledSBPlacement C)
end Poincare4D.PlacementContractR2
end
