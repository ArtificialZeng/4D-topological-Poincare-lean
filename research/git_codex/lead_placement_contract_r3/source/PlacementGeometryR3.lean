import CorrectedStageR3
import PlacementGeometryR2

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.PlacementContractR3
open FiniteBranchingPlumbingTower GlobalSelfPlumbing DifferentialGeometry.Topology
def SmoothEmbedding4 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 4) X] [ChartedSpace (EuclideanHalfSpace 4) Y]
    (f : X → Y) : Prop := PlacementContractR2.SmoothEmbedding4 f
abbrev FullHandle (T : LevelTree) := CoreCassonTarget.StandardCompactHandle (CoreCassonTarget.rootKinks T)

def standardMark (n : ℕ) (a : FiniteKinkPorts.OuterTorus n) : CoreCassonTarget.StandardCompactHandle n :=
  (⟨a.1.val,sphere_subset_closedBall a.1.property⟩,a.2)
abbrev EdgeSource {n : ℕ} (s : Fin n → Bool) (count : Fin n → ℕ) :=
  Block s ⊕ (Σ k : Fin n, CoreCassonTarget.StandardCompactHandle (count k))
def edgeRelation {n : ℕ} (s : Fin n → Bool) (count : Fin n → ℕ)
    (x y : EdgeSource s count) : Prop :=
  ∃ k : Fin n, ∃ a : FiniteKinkPorts.OuterTorus (count k),
    (x = Sum.inl (CoreFramedTubeBridge.explicitAttachMap s count k a) ∧ y = Sum.inr ⟨k,standardMark _ a⟩) ∨
    (y = Sum.inl (CoreFramedTubeBridge.explicitAttachMap s count k a) ∧ x = Sum.inr ⟨k,standardMark _ a⟩)
abbrev EdgeFilled {n : ℕ} (s : Fin n → Bool) (count : Fin n → ℕ) := Quot (edgeRelation s count)
structure CorrectedCalibration where
  fill : ∀ n (s : Fin n → Bool), CassonDesignRealization.ArbitraryFinite.Filled s ≃ₜ
    CoreCassonTarget.StandardCompactHandle n
  outer_eq : ∀ n s a, fill n s (CassonDesignRealization.ArbitraryFinite.outerIn s a) = standardMark n a
  edgeFill : ∀ n (s : Fin n → Bool) (count : Fin n → ℕ), EdgeFilled s count ≃ₜ
    CoreCassonTarget.StandardCompactHandle n
  edge_outer_eq : ∀ n s count a,
    edgeFill n s count (Quot.mk _ (Sum.inl (FiniteCorrectedOuterMark.correctedMark s a))) = standardMark n a

def correctedCalibrationTarget : Prop := Nonempty CorrectedCalibration

structure SmoothStage (T : LevelTree) (m : ℕ) where
  charts : ChartedSpace (EuclideanHalfSpace 4) (Stage T m)
  manifold : letI := charts; IsManifold (𝓡∂ 4) ∞ (Stage T m)
  boundary_eq : letI := charts; (𝓡∂ 4).boundary (Stage T m) = physicalBoundary T m
  block_charts : ∀ d (hd : d ≤ m) v (i : Option (FiniteKinkPorts.Label (T.kinkCount d v))),
    letI := charts;
    ∃ φ : PartialDiffeomorph 𝓘(ℝ,Ambient) (𝓡∂ 4) Ambient (Stage T m) ∞,
      φ.source = ThreeStageSmoothAtlas.blockSrc i ∧
      ∀ p hp, φ p = blockIn T m d hd v (ThreeStageSmoothAtlas.blockMap (T.sign d v) i ⟨p,hp⟩).val

structure GeometricTower (T : LevelTree) (m : ℕ) where
  nonterminal : ∀ d : Fin (m+1), ∀ v, 0 < T.kinkCount d.val v
  calibration : CorrectedCalibration
  spines : Spines T m
  smoothStage : SmoothStage T m

structure SBDefiningData (T : LevelTree) where
  infinite : CoreCassonTarget.NoTerminalVertices T
  calibration : CorrectedCalibration
  spines : Spines T 5
  region : ∀ n, Vertex T (n+1) → Set (FullHandle T)
  slice : ∀ n v, FullHandle T ≃ₜ region n v
  compact : ∀ n v, IsCompact (region n v)
  nonempty : ∀ n v, (region n v).Nonempty
  nested : ∀ n v, region (n+1) v ⊆ interior (region n (T.children (n+1) v).1)
  disjoint : ∀ n, Pairwise (fun v w => Disjoint (region n v) (region n w))
  finiteModel : ∀ n, Stage T n ≃ₜ {x : FullHandle T | x ∉ ⋃ v, interior (region n v)}
  finite_coherent : ∀ n x, (finiteModel (n+1) (stageMap T (Nat.le_succ n) x)).val = (finiteModel n x).val
  finite_root : ∀ n a, (finiteModel n (rootMark T n a)).val = standardMark _ a
  smoothStage : ∀ n, SmoothStage T n
  exteriorCharts : ∀ n, ChartedSpace (EuclideanHalfSpace 4) {x : FullHandle T | x ∉ ⋃ v, interior (region n v)}
  exteriorManifold : ∀ n, letI := exteriorCharts n; IsManifold (𝓡∂ 4) ∞ {x : FullHandle T | x ∉ ⋃ v, interior (region n v)}
  finite_forward : ∀ n, letI := (smoothStage n).charts; letI := exteriorCharts n;
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (finiteModel n)
  finite_inverse : ∀ n, letI := (smoothStage n).charts; letI := exteriorCharts n;
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (finiteModel n).symm

namespace SBDefiningData
variable {T : LevelTree} (D : SBDefiningData T)
def limitSet : Set (FullHandle T) := ⋂ n, ⋃ v, D.region n v
def relation (x y : FullHandle T) : Prop := x = y ∨ ∀ n, ∃ v, x ∈ D.region n v ∧ y ∈ D.region n v
abbrev K := Quot D.relation
def q : C(FullHandle T,D.K) := ⟨Quot.mk _,continuous_quot_mk⟩
def positiveFrontier : Set D.K := D.q '' ({x | ‖(x.2 : ℂ)‖ = normalRadius} ∪ D.limitSet)
abbrev Retained := D.positiveFrontierᶜ
def closedAttaching (a : RootTorus T) : D.K := D.q (standardMark _ a)
def openAttaching (a : OpenTorus (CoreCassonTarget.rootKinks T)) : D.K := D.closedAttaching (fullParameter _ a)
def finitePoint (n : ℕ) (x : Stage T n) : D.K := D.q (D.finiteModel n x).val
def retainedFiniteImage (n : ℕ) : Set D.Retained :=
  {x | x.val ∈ range (D.finitePoint n)}
def stableFinitePoint (n : ℕ) (x : Stage T n) : Prop :=
  ∃ y : D.Retained, y.val = D.finitePoint n x ∧ y ∈ interior (D.retainedFiniteImage n)
abbrev FiniteChart (n : ℕ) :=
  {c : OpenPartialHomeomorph (Stage T n) (EuclideanHalfSpace 4) | c ∈ (D.smoothStage n).charts.atlas}
end SBDefiningData

/-- The retained atlas is exactly the transported certified finite atlas. -/
structure RetainedGeometry {T : LevelTree} (D : SBDefiningData T) where
  hausdorff : T2Space D.K
  dense : DenseRange (Subtype.val : D.Retained → D.K)
  endPoint : D.limitSet
  attaching_mem : ∀ a, D.openAttaching a ∈ D.positiveFrontierᶜ
  finiteCharts : ∀ n, D.FiniteChart n → OpenPartialHomeomorph (EuclideanHalfSpace 4) D.Retained
  source_eq : ∀ n c, (finiteCharts n c).source = {p | p ∈ c.val.target ∧ D.stableFinitePoint n (c.val.symm p)}
  value_eq : ∀ n c p, p ∈ (finiteCharts n c).source →
    (finiteCharts n c p).val = D.finitePoint n (c.val.symm p)
  charts : ChartedSpace (EuclideanHalfSpace 4) D.Retained
  atlas_eq : charts.atlas = ⋃ n, range (fun c => (finiteCharts n c).symm)
  manifold : letI := charts; IsManifold (𝓡∂ 4) ∞ D.Retained
  regular : Set D.K
  regular_eq : regular = {x | ∃ c : OpenPartialHomeomorph (EuclideanHalfSpace 4) D.K, x ∈ c.target}
  retained_regular : ∀ x : D.Retained, x.val ∈ regular
  regularCharts : ChartedSpace (EuclideanHalfSpace 4) regular
  regularManifold : letI := regularCharts; IsManifold (𝓡∂ 4) ∞ regular
  regular_chart_eq : ∀ n c, ∃ r ∈ regularCharts.atlas,
    (finiteCharts n c).source ⊆ r.target ∧
    ∀ p, p ∈ (finiteCharts n c).source → (r.symm p).val = (finiteCharts n c p).val
  retained_smooth : letI := charts; letI := regularCharts;
    SmoothEmbedding4 (fun x : D.Retained => (⟨x.val,retained_regular x⟩ : regular))
end Poincare4D.PlacementContractR3
