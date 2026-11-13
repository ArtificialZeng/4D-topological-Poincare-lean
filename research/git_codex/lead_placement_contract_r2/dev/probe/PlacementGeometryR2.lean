import PlacementProjection
import CollarEndpointTarget
import BlockAtlas
import Poincare4D.FinitePhysicalInteriorCover
import Poincare4D.PlumbingOrientationTransitions

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.PlacementContractR2
open FiniteBranchingPlumbingTower Consumers GlobalSelfPlumbing ThreadingContract

/-- Smooth embedding in the SELECTED structures, including full-rank derivative. -/
def SmoothEmbedding4 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 4) X] [ChartedSpace (EuclideanHalfSpace 4) Y]
    (f : X → Y) : Prop :=
  ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ f ∧ IsEmbedding f ∧
    ∀ x, Function.Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) f x)

abbrev PhysicalInterior (T : LevelTree) (m : ℕ) := (physicalBoundary T m)ᶜ

/-- Original finite spine data, restricted to visible layers, not an infinite-Q input. -/
structure FiniteSpines (T : LevelTree) (m : ℕ) where
  block : ∀ d : Fin (m+1), ∀ v, Poincare4D.PlacementContract.BlockSpine (T.sign d.val v)
  edge : ∀ d : Fin m, ∀ a : PortIndex T d.val,
    C(sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount T d.val a)),
      Poincare4D.PlacementContract.PositiveBoundary (T.sign d.val a.1))
  edge_eq : ∀ d a z, (edge d a z).val = Poincare4D.PlacementContract.generatorCircle T d.val a z

def connecting {T : LevelTree} {m : ℕ} (D : FiniteSpines T m) (d : Fin m)
    (a : PortIndex T d.val) :
    C(sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount T d.val a)) × unitInterval,
      Poincare4D.PlacementContract.Block (T.sign d.val a.1)) :=
  ⟨fun z => (D.block ⟨d.val,by omega⟩ a.1).cylinder
    (DifferentialGeometry.Topology.mappingCylinderProduct
      (D.block ⟨d.val,by omega⟩ a.1).collapse (D.edge d a z.1,z.2)), by fun_prop⟩

def lowerSpine {T : LevelTree} {m : ℕ} (D : FiniteSpines T m) (j : Fin (m+1)) :
    Set (Stage T m) :=
  (⋃ d : Fin (j.val+1), ⋃ v : Vertex T d.val,
    range ((Poincare4D.PlacementContract.blockIn T m d.val (by omega) v).comp (FiniteKinkCore.coreDisk (T.sign d.val v)))) ∪
  (⋃ d : Fin j.val, ⋃ a : PortIndex T d.val,
    range ((Poincare4D.PlacementContract.blockIn T m d.val (by omega) a.1).comp
      (connecting D ⟨d.val,by omega⟩ a)))

/-- Finite calibration only; no hypothesis on Q beyond the visible layers. -/
structure FiniteFraming (T : LevelTree) (m : ℕ) where
  fill : ∀ d : Fin (m+1), ∀ v, CoreCassonTarget.FilledParent (T.sign d.val v) ≃ₜ
    CoreCassonTarget.StandardCompactHandle (T.kinkCount d.val v)
  outer_eq : ∀ (d : Fin (m+1)) v (a : FiniteKinkPorts.OuterTorus (T.kinkCount d.val v)),
    fill d v (FiniteKinkActualChildren.parentInclusion (T.sign d.val v) (fun _ => 0)
      (fun _ => Fin.elim0) (FiniteCorrectedOuterMark.correctedMark (T.sign d.val v) a)) =
        (⟨a.1.val,sphere_subset_closedBall a.1.property⟩,a.2)
  edgeFill : ∀ d : Fin m, ∀ v, Poincare4D.PlacementContract.EdgeFilled T d.val v ≃ₜ
    CoreCassonTarget.StandardCompactHandle (T.kinkCount d.val v)
  edge_outer_eq : ∀ (d : Fin m) v (a : FiniteKinkPorts.OuterTorus (T.kinkCount d.val v)),
    edgeFill d v (Quot.mk (Poincare4D.PlacementContract.edgeFillRel T d.val v)
      (Sum.inl (FiniteCorrectedOuterMark.correctedMark (T.sign d.val v) a))) =
        (⟨a.1.val,sphere_subset_closedBall a.1.property⟩,a.2)

/-- Chosen rounded structure, compatible with actual certified INTERIOR charts.
No full-rank ambient inclusion of an unrounded corner is required. -/
structure SmoothStage (T : LevelTree) (m : ℕ) extends Poincare4D.PlacementContract.SmoothStage T m where
  interiorCharts : ChartedSpace (EuclideanHalfSpace 4) (PhysicalInterior T m)
  interiorManifold : letI := interiorCharts; IsManifold (𝓡∂ 4) ∞ (PhysicalInterior T m)
  interior_inclusion : letI := charts; letI := interiorCharts;
    SmoothEmbedding4 (Subtype.val : PhysicalInterior T m → Stage T m)
  physical_charts : ∀ d (hd : d ≤ m) v (i : FiniteOrientationTransitions.ChartIndex (T.kinkCount d v)),
    letI := charts;
    ∃ φ : PartialDiffeomorph 𝓘(ℝ,Ambient) (𝓡∂ 4) Ambient (Stage T m) ∞,
      φ.source = FiniteOrientationTransitions.sourceSet i ∧
      ∀ p hp, φ p = Poincare4D.PlacementContract.blockIn T m d hd v (FiniteOrientationTransitions.chartMap (T.sign d v) i ⟨p,hp⟩)
  block_charts : ∀ d (hd : d ≤ m) v (i : Option (FiniteKinkPorts.Label (T.kinkCount d v))),
    letI := charts;
    ∃ φ : PartialDiffeomorph 𝓘(ℝ,Ambient) (𝓡∂ 4) Ambient (Stage T m) ∞,
      φ.source = ThreeStageSmoothAtlas.blockSrc i ∧
      ∀ p hp, φ p = Poincare4D.PlacementContract.blockIn T m d hd v
        (ThreeStageSmoothAtlas.blockMap (T.sign d v) i ⟨p,hp⟩).val

/-- Changed bundle; the unchanged defining sequence/strict nesting is inherited.
Finite exterior smooth-map fields keep their chosen-atlas meaning. -/
structure SBDefiningData (T : LevelTree) extends Poincare4D.PlacementContract.SBDefiningData T where
  certifiedStages : ∀ n, SmoothStage T n
  charts_eq : ∀ n, (certifiedStages n).charts = (smoothStage n).charts

namespace SBDefiningData
variable {T : LevelTree} (D : SBDefiningData T)
abbrev K := D.toSBDefiningData.K
abbrev Retained := D.toSBDefiningData.Retained
abbrev positiveFrontier := D.toSBDefiningData.positiveFrontier
abbrev q := D.toSBDefiningData.q
abbrev limitSet := D.toSBDefiningData.limitSet
abbrev closedAttaching := D.toSBDefiningData.closedAttaching
abbrev openAttaching := D.toSBDefiningData.openAttaching
end SBDefiningData

/-- Geometric retained/regular data; no raw model comparison occurs here. -/
structure RetainedGeometry {T : LevelTree} (D : SBDefiningData T) where
  hausdorff : T2Space D.K
  retained_dense : DenseRange (Subtype.val : D.Retained → D.K)
  endPoint : D.limitSet
  openAttaching_mem : ∀ a, D.openAttaching a ∈ (D.positiveFrontier)ᶜ
  retainedCharts : ChartedSpace (EuclideanHalfSpace 4) D.Retained
  retainedManifold : letI := retainedCharts; IsManifold (𝓡∂ 4) ∞ D.Retained
  regular : Set D.K
  regular_eq : regular = {x | ∃ c : OpenPartialHomeomorph (EuclideanHalfSpace 4) D.K, x ∈ c.target}
  retained_regular : ∀ x : D.Retained, x.val ∈ regular
  regularCharts : ChartedSpace (EuclideanHalfSpace 4) regular
  regularManifold : letI := regularCharts; IsManifold (𝓡∂ 4) ∞ regular
  retained_inclusion_smooth : letI := retainedCharts; letI := regularCharts;
    SmoothEmbedding4 (fun x : D.Retained => (⟨x.val,retained_regular x⟩ : regular))

structure GeometricTower (Q : LevelTree) (m : ℕ) where
  visible_nonterminal : ∀ d : Fin (m+1), ∀ v, 0 < Q.kinkCount d.val v
  framing : FiniteFraming Q m
  spines : FiniteSpines Q m
  smoothStage : SmoothStage Q m
end Poincare4D.PlacementContractR2
end
