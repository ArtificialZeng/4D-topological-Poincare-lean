import ThreadingChartTarget
import Poincare4D.FiniteKinkCore
import Poincare4D.MappingCylinderHomotopy
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-! Concrete presentation interfaces only. No geometric presentation is constructed. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.PlacementContract
open FiniteBranchingPlumbingTower Consumers GlobalSelfPlumbing ThreadingContract
open DifferentialGeometry.Topology

abbrev FullHandle (T : LevelTree) := CoreCassonTarget.StandardCompactHandle (rootKinks T)
abbrev Block {n : ℕ} (s : Fin n → Bool) := FiniteKinkPlumbing.Space s

def negativeFace {n : ℕ} (s : Fin n → Bool) : Set (Block s) :=
  range (FiniteCorrectedOuterMark.correctedMark s)
def positiveFace {n : ℕ} (s : Fin n → Bool) : Set (Block s) :=
  closure (FiniteKinkBoundary.boundarySet s \ negativeFace s)

abbrev ActualCore {n : ℕ} (s : Fin n → Bool) := range (FiniteKinkCore.coreDisk s)
abbrev PositiveBoundary {n : ℕ} (s : Fin n → Bool) := positiveFace s

/-- The p.379 core is the literal immersed disk image, not a freely chosen subset.
The presentation is still an unproved geometric input/output datum. -/
structure BlockSpine {n : ℕ} (s : Fin n → Bool) where
  collapse : C(PositiveBoundary s, ActualCore s)
  cylinder : MappingCylinder collapse ≃ₜ Block s
  core_eq : ∀ (c : ActualCore s), cylinder (mappingCylinderOriginal collapse c) = c.val
  boundary_eq : ∀ (a : PositiveBoundary s), cylinder (MappingCylinderHomotopy.freeEnd collapse a) = a.val
  corner_eq : positiveFace s ∩ negativeFace s =
    FiniteCorrectedOuterMark.correctedMark s '' FiniteCorrectedOuterMark.torusBoundary n
  projection_edge : MapsTo collapse {a | a.val ∈ negativeFace s}
    {c | c.val ∈ range (fun z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius n) =>
      FiniteCorrectedOuterMark.correctedMark s (z,GlobalPlumbingCore.normalZero))}
  negative_eq : cylinder ''
    (mappingCylinderProduct collapse ''
      ({a : PositiveBoundary s | a.val ∈ negativeFace s} ×ˢ (univ : Set unitInterval)) ∪
     mappingCylinderOriginal collapse ''
      {c : ActualCore s | c.val ∈ range
        (fun z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius n) =>
          FiniteCorrectedOuterMark.correctedMark s (z,GlobalPlumbingCore.normalZero))}) = negativeFace s

/-- Full standard-generator core-circle parameters in the actual parent block. -/
def generatorCircle (T : LevelTree) (d : ℕ) (a : PortIndex T d) :
    C(sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount T d a)),
      Block (T.sign d a.1)) :=
  ⟨fun z => FiniteKinkGeneratorTubes.tube (T.sign d a.1) a.2
    (FiniteOuterCoordinates.torusCoordinates (childCount T d a)
      (FiniteKinkGeneratorTubes.radius (T.sign d a.1) a.2)
      (FiniteKinkGeneratorTubes.radius_pos (T.sign d a.1) a.2)
      (z,GlobalPlumbingCore.normalZero)), by fun_prop⟩

/-- Connecting cylinders are fixed by the SAME parent collapse/realization and
actual generator circle. They are not arbitrary extra subsets called spines. -/
structure SpineData (T : LevelTree) where
  block : ∀ d v, BlockSpine (T.sign d v)
  edge : ∀ d (a : PortIndex T d),
    C(sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount T d a)),
      positiveFace (T.sign d a.1))
  edge_eq : ∀ d a z, (edge d a z).val = generatorCircle T d a z

def stageIn (T : LevelTree) (d : ℕ) : ∀ m, d ≤ m → C(Stage T d,Stage T m) :=
  fun _ h => Nat.leRecOn (C := fun m => C(Stage T d,Stage T m)) h
    (fun {k} f => (step T k).comp f) (ContinuousMap.id _)

def blockIn (T : LevelTree) (m d : ℕ) (h : d ≤ m) (v : Vertex T d) :
    C(Block (T.sign d v),Stage T m) :=
  (stageIn T d m h).comp ((frontierInclusion T d).comp
    (⟨fun x => ⟨v,x⟩, @continuous_sigmaMk (Vertex T d)
      (fun w => Block (T.sign d w)) (fun _ => inferInstance) v⟩ :
        C(Block (T.sign d v),Frontier T d)))

def connecting (T : LevelTree) (D : SpineData T) (d : ℕ) (a : PortIndex T d) :
    C((sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount T d a))) × unitInterval,
      Block (T.sign d a.1)) :=
  ⟨fun z => (D.block d a.1).cylinder
    (mappingCylinderProduct (D.block d a.1).collapse (D.edge d a z.1,z.2)), by fun_prop⟩

/-- First j+1 cores AND the j intervening attaching-circle cylinders (p.379).
Stage 0 is the first layer. -/
def lowerSpine (T : LevelTree) (D : SpineData T) (m : ℕ) (j : Fin (m+1)) : Set (Stage T m) :=
  (⋃ d : Fin (j.val+1), ⋃ v : Vertex T d.val,
    range ((blockIn T m d.val (by omega) v).comp (FiniteKinkCore.coreDisk (T.sign d.val v)))) ∪
  (⋃ d : Fin j.val, ⋃ a : PortIndex T d.val,
    range ((blockIn T m d.val (by omega) a.1).comp (connecting T D d.val a)))

/-- Replace the actual child kinky handles by standard handles through their
CORRECTED parametrizations. The induced parent attachment includes the full
marking twist; the existing diagnostic forbids dropping this term. -/
abbrev EdgeFillSource (T : LevelTree) (d : ℕ) (v : Vertex T d) :=
  Block (T.sign d v) ⊕ (Σ k : Fin (T.kinkCount d v),
    CoreCassonTarget.StandardCompactHandle (childCount T d ⟨v,k⟩))

def edgeFillRel (T : LevelTree) (d : ℕ) (v : Vertex T d)
    (x y : EdgeFillSource T d v) : Prop :=
  ∃ k : Fin (T.kinkCount d v),
  ∃ a : FiniteKinkPorts.OuterTorus (childCount T d ⟨v,k⟩),
    let p := FiniteKinkActualChildren.attachMap (T.sign d v)
      (fun k => childCount T d ⟨v,k⟩) k
        (FiniteCorrectedOuterMark.markingTwist (childSign T d ⟨v,k⟩) a)
    let b := (⟨a.1.val,sphere_subset_closedBall a.1.property⟩,a.2)
    (x = Sum.inl p ∧ y = Sum.inr ⟨k,b⟩) ∨ (y = Sum.inl p ∧ x = Sum.inr ⟨k,b⟩)

abbrev EdgeFilled (T : LevelTree) (d : ℕ) (v : Vertex T d) := Quot (edgeFillRel T d v)

/-- Finite footnote-8 test on the literal corrected filling, for EVERY node.
These finite ball pairs are calibration data, never whole-CH recognition. -/
structure ZeroFramingCalibration (T : LevelTree) where
  fill : ∀ d v, CoreCassonTarget.FilledParent (T.sign d v) ≃ₜ
    CoreCassonTarget.StandardCompactHandle (T.kinkCount d v)
  outer_eq : ∀ d v (a : FiniteKinkPorts.OuterTorus (T.kinkCount d v)),
    fill d v (FiniteKinkActualChildren.parentInclusion (T.sign d v) (fun _ => 0)
      (fun _ => Fin.elim0) (FiniteCorrectedOuterMark.correctedMark (T.sign d v) a)) =
      (⟨a.1.val,sphere_subset_closedBall a.1.property⟩,a.2)
  edgeFill : ∀ d v, EdgeFilled T d v ≃ₜ
    CoreCassonTarget.StandardCompactHandle (T.kinkCount d v)
  edge_outer_eq : ∀ d v (a : FiniteKinkPorts.OuterTorus (T.kinkCount d v)),
    edgeFill d v (Quot.mk (edgeFillRel T d v)
      (Sum.inl (FiniteCorrectedOuterMark.correctedMark (T.sign d v) a))) =
        (⟨a.1.val,sphere_subset_closedBall a.1.property⟩,a.2)

/-- Smooth structure and physical boundary on the SAME finite carrier.
No smoothness of the old C0 atlas is inferred. -/
structure SmoothStage (T : LevelTree) (m : ℕ) where
  charts : ChartedSpace (EuclideanHalfSpace 4) (Stage T m)
  manifold : letI := charts; IsManifold (𝓡∂ 4) ∞ (Stage T m)
  boundary_eq : letI := charts; (𝓡∂ 4).boundary (Stage T m) = physicalBoundary T m

/-- Standard-side S-B defining data. The regions are actual standard-slice
handle images, their complements are the same finite signed tower carriers,
and ALL finite point comparisons commute. Construction/Whitehead smooth
recognition of this entire presentation remains an output obligation. -/
structure SBDefiningData (T : LevelTree) where
  infinite : CoreCassonTarget.NoTerminalVertices T
  zeroFraming : ZeroFramingCalibration T
  spines : SpineData T
  region : ∀ n, Vertex T (n+1) → Set (FullHandle T)
  slice : ∀ n v, FullHandle T ≃ₜ region n v
  region_compact : ∀ n v, IsCompact (region n v)
  region_nonempty : ∀ n v, (region n v).Nonempty
  nested : ∀ n v, region (n+1) v ⊆ interior (region n (T.children (n+1) v).1)
  disjoint : ∀ n, Pairwise (fun v w => Disjoint (region n v) (region n w))
  finiteModel : ∀ n, Stage T n ≃ₜ
    {x : FullHandle T | x ∉ ⋃ v, interior (region n v)}
  finite_coherent : ∀ n x,
    (finiteModel (n+1) (step T n x)).val = (finiteModel n x).val
  finite_root : ∀ n (a : FiniteKinkPorts.OuterTorus (rootKinks T)),
    (finiteModel n (rootAttaching T n a)).val =
      (⟨a.1.val,sphere_subset_closedBall a.1.property⟩,a.2)
  smoothStage : ∀ n, SmoothStage T n
  exteriorCharts : ∀ n, ChartedSpace (EuclideanHalfSpace 4)
    {x : FullHandle T | x ∉ ⋃ v, interior (region n v)}
  exteriorManifold : ∀ n, letI := exteriorCharts n;
    IsManifold (𝓡∂ 4) ∞ {x : FullHandle T | x ∉ ⋃ v, interior (region n v)}
  finite_forward_smooth : ∀ n, letI := (smoothStage n).charts; letI := exteriorCharts n;
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (finiteModel n)
  finite_inverse_smooth : ∀ n, letI := (smoothStage n).charts; letI := exteriorCharts n;
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (finiteModel n).symm
  finite_smooth : ∀ n, letI := (smoothStage n).charts;
    ContMDiff (𝓡∂ 4) 𝓘(ℝ,ℂ × ℂ) ∞
      (fun x : Stage T n => (((finiteModel n x).val.1 : ℂ),((finiteModel n x).val.2 : ℂ)))

namespace SBDefiningData
variable {T : LevelTree} (D : SBDefiningData T)
def limitSet : Set (FullHandle T) := ⋂ n, ⋃ v, D.region n v
def relation (x y : FullHandle T) : Prop :=
  x = y ∨ ∀ n, ∃ v, x ∈ D.region n v ∧ y ∈ D.region n v
abbrev K := Quot D.relation
def q : C(FullHandle T,D.K) := ⟨Quot.mk _,continuous_quot_mk⟩
def normalRim : Set (FullHandle T) := {x | ‖(x.2 : ℂ)‖ = normalRadius}
def positiveFrontier : Set D.K := D.q '' (normalRim (T := T) ∪ D.limitSet)
abbrev Retained := D.positiveFrontierᶜ

def closedAttaching (a : FiniteKinkPorts.OuterTorus (rootKinks T)) : D.K :=
  D.q (⟨a.1.val,sphere_subset_closedBall a.1.property⟩,a.2)
def openAttaching (a : CoreCassonTarget.OpenAttachingRegion T) : D.K :=
  D.q (⟨a.1.val,sphere_subset_closedBall a.1.property⟩,
    ⟨a.2.val,ball_subset_closedBall a.2.property⟩)
end SBDefiningData

/-- Comparison to the candidate is explicitly marked and never claimed to
follow from the definition of that raw candidate. The smooth regular locus
retains the stronger p.393 smoothness away from nonmanifold frontier points. -/
structure SBRetainedGeometry {T : LevelTree} (D : SBDefiningData T) where
  hausdorff : T2Space D.K
  retained_dense : DenseRange (Subtype.val : D.Retained → D.K)
  endPoint : D.limitSet
  model : CoreCassonTarget.CandidateCassonSpace T ≃ₜ D.Retained
  model_root : ∀ a, (model (CoreCassonTarget.attachingMap T a)).val = D.openAttaching a
  model_finite : ∀ n x (hx : InfiniteBranchingPlumbingTower.wholeInclusion T n x ∈
      CoreCassonTarget.retainedSet T),
    (model ⟨InfiniteBranchingPlumbingTower.wholeInclusion T n x,hx⟩).val =
      D.q (D.finiteModel n x).val
  retainedCharts : ChartedSpace (EuclideanHalfSpace 4) D.Retained
  retainedManifold : letI := retainedCharts; IsManifold (𝓡∂ 4) ∞ D.Retained
  regular : Set D.K
  regular_eq : regular = {x | ∃ c : OpenPartialHomeomorph (EuclideanHalfSpace 4) D.K,
    x ∈ c.target}
  retained_regular : ∀ x : D.Retained, x.val ∈ regular
  regularCharts : ChartedSpace (EuclideanHalfSpace 4) regular
  regularManifold : letI := regularCharts; IsManifold (𝓡∂ 4) ∞ regular
  retained_inclusion_smooth : letI := retainedCharts; letI := regularCharts;
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (fun x : D.Retained => (⟨x.val,retained_regular x⟩ : regular))

/-- Explicit radius comparison: no equality of finite/infinite trees. -/
structure RootCoordinates (Q T : LevelTree) where
  openMap : CoreCassonTarget.OpenAttachingRegion Q ≃ₜ CoreCassonTarget.OpenAttachingRegion T
  full : FiniteKinkPorts.OuterTorus (rootKinks Q) ≃ₜ FiniteKinkPorts.OuterTorus (rootKinks T)
  open_base : ∀ a, ((openMap a).1 : ℂ) =
    ((FiniteKinkPorts.outerRadius (rootKinks T) / FiniteKinkPorts.outerRadius (rootKinks Q) : ℝ) : ℂ) * a.1
  open_normal : ∀ a, (openMap a).2 = a.2
  full_base : ∀ a, ((full a).1 : ℂ) =
    ((FiniteKinkPorts.outerRadius (rootKinks T) / FiniteKinkPorts.outerRadius (rootKinks Q) : ℝ) : ℂ) * a.1
  full_normal : ∀ a, (full a).2 = a.2
  full_open : ∀ a, full (a.1,⟨a.2.val,ball_subset_closedBall a.2.property⟩) =
    ((openMap a).1,⟨(openMap a).2.val,ball_subset_closedBall (openMap a).2.property⟩)
end Poincare4D.PlacementContract
end
