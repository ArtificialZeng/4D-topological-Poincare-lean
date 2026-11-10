import PlacementGeometry

/-! Theorem 5.1 plus explicit model/collar comparisons: UNPROVED existence
statement. No K, geometric reembedding, model recognition or collar is supplied. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.PlacementContract
open FiniteBranchingPlumbingTower Consumers GlobalSelfPlumbing ThreadingContract

abbrev ClosedCollar (Q : LevelTree) (b : ℝ) :=
  {z : FullHandle Q | b ≤ ‖(z.1 : ℂ)‖}

def collarToClosed (Q : LevelTree) (b a : ℝ) (h : b < a) :
    C(OpenCollar Q a,ClosedCollar Q b) :=
  ⟨fun z => ⟨(z.val.1,⟨z.val.2.val,ball_subset_closedBall z.val.2.property⟩),
    h.le.trans z.property.le⟩, by fun_prop⟩

/-- Input on the SAME original carrier; not a controlled reembedding premise.
The larger closed collar excludes the punctured-handle collar counterexample.
It is geometric collar admissibility, NOT row10's handle-extension theorem. -/
structure SixStageGeometry {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 4) N] {Q : LevelTree} (F : FramedTower N Q) where
  extendable : CoreCassonTarget.NoTerminalVertices Q
  zeroFraming : ZeroFramingCalibration Q
  spines : SpineData Q
  smoothStage : SmoothStage Q 5
  tower_smooth : letI := smoothStage.charts; ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ F.tower.e
  collarCut : ℝ
  collarCut_pos : 0 < collarCut
  collarCut_lt : collarCut < F.cut
  closedFrame : C(ClosedCollar Q collarCut,Stage Q 5)
  closedFrame_embedding : IsEmbedding closedFrame
  frame_eq : ∀ x : OpenCollar Q F.cut,
    F.tower.e (closedFrame (collarToClosed Q collarCut F.cut collarCut_lt x)) = F.frame x
  closed_root : ∀ a : FiniteKinkPorts.OuterTorus (rootKinks Q),
    ∀ x : ClosedCollar Q collarCut,
      x.val = (⟨a.1.val,sphere_subset_closedBall a.1.property⟩,a.2) →
        closedFrame x = rootAttaching Q 5 a

/-- Chosen geometric OUTPUT. K is the defined S-B quotient, not an arbitrary
compact space. No standard-open-handle homeomorphism or OpenCassonPlacement
is a field. Hard output geometry is explicit, never claimed constructed. -/
structure ControlledSBPlacement {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 4) N] {Q : LevelTree} {F : FramedTower N Q}
    (G : SixStageGeometry F) where
  tree : LevelTree
  defining : SBDefiningData tree
  retainedGeometry : SBRetainedGeometry defining
  root : RootCoordinates Q tree
  intoTower : C(defining.K,Stage Q 5)
  embedding : IsEmbedding intoTower
  negative_eq : ∀ a, intoTower (defining.closedAttaching (root.full a)) = rootAttaching Q 5 a
  frontier_eq : frontier (range (F.tower.e ∘ intoTower)) =
    (F.tower.e ∘ intoTower) '' defining.positiveFrontier ∪
      range (F.tower.e ∘ intoTower ∘ defining.openAttaching)
  frontier_boundary : frontier (range (F.tower.e ∘ intoTower)) ∩
      F.tower.e '' physicalBoundary Q 5 = F.tower.e '' range (rootAttaching Q 5)
  four_spines : ∀ j : Fin 4,
    intoTower '' (defining.q ''
      (fun x => (defining.finiteModel 5 x).val) ''
        lowerSpine tree defining.spines 5 ⟨j.val,by omega⟩) =
      lowerSpine Q G.spines 5 ⟨j.val,by omega⟩
  smooth_retained : letI := retainedGeometry.retainedCharts;
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞
      (fun x : defining.Retained => F.tower.e (intoTower x.val))
  smooth_regular : letI := retainedGeometry.regularCharts;
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞
      (fun x : retainedGeometry.regular => F.tower.e (intoTower x.val))
  collar : C(OpenCollar Q F.cut,defining.Retained)
  collar_embedding : IsEmbedding collar
  collar_root : ∀ a : CoreCassonTarget.OpenAttachingRegion Q,
    ∀ x : OpenCollar Q F.cut,
      x.val = CoreCassonTarget.standardAttachingMap Q a →
        (collar x).val = defining.openAttaching (root.openMap a)
  collar_frame : ∀ x, F.tower.e (intoTower (collar x).val) = F.frame x
  closedCollar : C(ClosedCollar Q G.collarCut,defining.K)
  closedCollar_embedding : IsEmbedding closedCollar
  closedCollar_eq : ∀ z, intoTower (closedCollar z) = G.closedFrame z
  collar_restrict : ∀ x,
    (collar x).val = closedCollar (collarToClosed Q G.collarCut F.cut G.collarCut_lt x)

/-- UNPROVED, model-qualified relative Theorem-5.1 output target.
Its universal input contains original-tower geometry/calibration only.
All new K/embedding/control/model/collar data must be constructed as OUTPUT.
This is stronger than the printed theorem until model/collar comparisons hold. -/
def controlledSBPlacementTarget : Prop :=
  ∀ (N : Type) [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanHalfSpace 4) N] [IsManifold (𝓡∂ 4) ∞ N]
    (Q : LevelTree) (F : FramedTower N Q) (G : SixStageGeometry F),
      Nonempty (ControlledSBPlacement G)

end Poincare4D.PlacementContract
end
