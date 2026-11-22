import ControlledSBPlacementTargetR3
import ControlledSBPlacementTargetR2
import ActualSBDefiningData
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# R4 Retained-Geometry Contract Statements (FROZEN)

Lead decision (2026-11-21, DEFECT #7): replace `PlacementContractR3.RetainedGeometry.regular_eq`
(the intrinsic half-space manifold locus of `D.K`) by the explicit off-limit set
`(D.q '' D.limitSet)ᶜ`. Every other field of `RetainedGeometry` and every R3 statement mentioning
`RetainedGeometry` or `SourcePlacement.smooth_regular` is reproduced verbatim below.

Also frozen here by name are the exact open bridge/compatibility predicates needed when connecting
R4 to `ActualSBDefining.actualSBDefiningData` (whose `smoothStage` uses `Classical.choice` per
stage) or back to legacy R1/R2 consumers (`PlacementContract.SBDefiningData`,
`PlacementContractR2.SourcePlacement`).
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.PlacementContractR4
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open GlobalSelfPlumbing DifferentialGeometry.Topology
open PlacementContractR3
  (SmoothEmbedding4 Stage stageMap rootMark RootTorus OpenTorus fullParameter rootOpen
   physicalBoundary lowerSpine GeometricTower SBDefiningData AdmissibleCollar
   ClosedCollar collarRestriction)

/-- Revision 4 of `PlacementContractR3.RetainedGeometry`: ONLY `regular_eq` changes,
replacing the intrinsic manifold locus with the explicit off-limit set `(D.q '' D.limitSet)ᶜ`.
Every other field name, binder, and type is verbatim from `PlacementGeometryR3.lean:95-116`. -/
structure RetainedGeometryR4 {T : LevelTree} (D : SBDefiningData T) where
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
  regular_eq : regular = (D.q '' D.limitSet)ᶜ
  retained_regular : ∀ x : D.Retained, x.val ∈ regular
  regularCharts : ChartedSpace (EuclideanHalfSpace 4) regular
  regularManifold : letI := regularCharts; IsManifold (𝓡∂ 4) ∞ regular
  regular_chart_eq : ∀ n c, ∃ r ∈ regularCharts.atlas,
    (finiteCharts n c).source ⊆ r.target ∧
    ∀ p, p ∈ (finiteCharts n c).source → (r.symm p).val = (finiteCharts n c p).val
  retained_smooth : letI := charts; letI := regularCharts;
    SmoothEmbedding4 (fun x : D.Retained => (⟨x.val,retained_regular x⟩ : regular))

/-- Per-presentation R4 retained-geometry target. -/
def retainedGeometryTargetR4 {T : LevelTree} (D : SBDefiningData T) : Prop :=
  Nonempty (RetainedGeometryR4 D)

/-- Revision 4 of `PlacementContractR3.SourcePlacement` (`ControlledSBPlacementTargetR3.lean:11-26`),
verbatim except `geometry : RetainedGeometryR4 defining`. -/
structure SourcePlacementR4 {Q : LevelTree} (G : GeometricTower Q 5) where
  tree : LevelTree
  defining : SBDefiningData tree
  geometry : RetainedGeometryR4 defining
  intoTower : C(defining.K,Stage Q 5)
  embedding : IsEmbedding intoTower
  negative_eq : intoTower '' range defining.closedAttaching = range (rootMark Q 5)
  boundary_meet : range intoTower ∩ physicalBoundary Q 5 = range (rootMark Q 5)
  stage_frontier : frontier (range intoTower) = intoTower '' defining.positiveFrontier
  four_spines : ∀ j : Fin 4,
    intoTower '' (defining.q '' (fun x => (defining.finiteModel 5 x).val) ''
      lowerSpine defining.spines ⟨j.val,by omega⟩) = lowerSpine G.spines ⟨j.val,by omega⟩
  smooth_retained : letI := geometry.charts; letI := G.smoothStage.charts;
    SmoothEmbedding4 (fun x : defining.Retained => intoTower x.val)
  smooth_regular : letI := geometry.regularCharts; letI := G.smoothStage.charts;
    SmoothEmbedding4 (fun x : geometry.regular => intoTower x.val)

/-- OPEN Revision 4 source Theorem 5.1 target (`sourceTheorem51TargetR3` → R4). -/
def sourceTheorem51TargetR4 : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 5), Nonempty (SourcePlacementR4 G)

/-- Revision 4 of `PlacementContractR3.CollarLift` (`ControlledSBPlacementTargetR3.lean:52-61`). -/
structure CollarLiftR4 {Q : LevelTree} {G : GeometricTower Q 5} {cut : ℝ}
    (C : AdmissibleCollar Q cut) (S : SourcePlacementR4 G) where
  collar : C(ThreadingContract.OpenCollar Q cut,S.defining.Retained)
  embedding : IsEmbedding collar
  root_eq : ∀ a : OpenTorus (CoreCassonTarget.rootKinks Q),
    ∀ x : ThreadingContract.OpenCollar Q cut,
      x.val = CoreCassonTarget.standardAttachingMap Q a → S.intoTower (collar x).val = rootOpen Q 5 a
  closedCollar : C(ClosedCollar Q C.closedCut,S.defining.K)
  closed_embedding : IsEmbedding closedCollar
  closed_eq : ∀ z, S.intoTower (closedCollar z) = C.closedFrame z
  restrict_eq : ∀ x, (collar x).val = closedCollar (collarRestriction Q C.closedCut cut C.closedCut_lt x)

/-- OPEN Revision 4 collar-lift target (`collarLiftTarget` → R4). -/
def collarLiftTargetR4 {Q : LevelTree} {G : GeometricTower Q 5} {cut : ℝ}
    (C : AdmissibleCollar Q cut) (S : SourcePlacementR4 G) : Prop :=
  Nonempty (CollarLiftR4 C S)

/-- Revision 4 of `PlacementContractR3.ControlledSBPlacement` (`ControlledSBPlacementTargetR3.lean:66-69`). -/
structure ControlledSBPlacementR4 {Q : LevelTree} (G : GeometricTower Q 5) {cut : ℝ}
    (C : AdmissibleCollar Q cut) where
  source : SourcePlacementR4 G
  lift : CollarLiftR4 C source

/-- OPEN Revision 4 controlled placement target (`controlledSBPlacementTargetR3` → R4). -/
def controlledSBPlacementTargetR4 : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 5), ∃ cut : ℝ,
    ∃ C : AdmissibleCollar Q cut, Nonempty (ControlledSBPlacementR4 G C)

/-! ## Frozen Named Missing Facts / Legacy Bridge Interfaces -/

/-- Cross-stage local-diffeomorphism compatibility of `D.smoothStage` on the off-limit
open stage domains. Holds unconditionally for `ActualStableStage.definingData T hT`,
but is NOT derivable for `ActualSBDefining.actualSBDefiningData T hT` whose
`smoothStage n` is an independent `Classical.choice` from `Nonempty (SmoothStage T n)`. -/
def StageMapOffLimitLocalDiffeo {T : LevelTree} (D : SBDefiningData T) : Prop :=
  ∀ n m (h : n ≤ m) (x : Stage T n),
    (D.finiteModel n x).val ∉ ⋃ v, D.region n v →
    letI := (D.smoothStage n).charts
    letI := (D.smoothStage m).charts
    IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ (stageMap T h) x

/-- OPEN named specialization to `ActualSBDefining.actualSBDefiningData T hT`. -/
def ActualCertifiedStageCompat (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) : Prop :=
  StageMapOffLimitLocalDiffeo (ActualSBDefining.actualSBDefiningData T hT)

/-- OPEN DEFECT #7 identity: the intrinsic 4D half-space manifold locus of `D.K` equals
the off-limit set `(D.q '' D.limitSet)ᶜ`. Not needed by R4, and re-enters ONLY when
adapting R4 backward into frozen R2 `PlacementContractR2.RetainedGeometry` / `SourcePlacement`. -/
def IntrinsicRegularMatchesOffLimit {T : LevelTree} (D : SBDefiningData T) : Prop :=
  {x : D.K | ∃ c : OpenPartialHomeomorph (EuclideanHalfSpace 4) D.K, x ∈ c.target} =
    (D.q '' D.limitSet)ᶜ

/-- Coherent raw-to-corrected finite-stage homeomorphism family for all depths. -/
structure RawTowerComparison (T : LevelTree) where
  stageEquiv : ∀ n, FiniteBranchingPlumbingTower.Stage T n ≃ₜ Stage T n
  step_eq : ∀ n x, stageEquiv (n+1) (FiniteBranchingPlumbingTower.step T n x) =
    stageMap T (Nat.le_succ n) (stageEquiv n x)
  root_eq : ∀ n a, stageEquiv n (Consumers.rootAttaching T n a) = rootMark T n a
  boundary_eq : ∀ n,
    stageEquiv n '' FiniteBranchingPlumbingTower.physicalBoundary T n = physicalBoundary T n

/-- Minimal legacy bridge from R3 `SBDefiningData T` to R1 `PlacementContract.SBDefiningData T`.
(`PlacementContract.SpineData T` is omitted because `FiniteSpinesAssembly.allNodeSpines T`
supplies it unconditionally.) -/
structure RawSBDataBridge {T : LevelTree} (D : SBDefiningData T) where
  zeroFraming : PlacementContract.ZeroFramingCalibration T
  tower : RawTowerComparison T
  finite_smooth : ∀ n, letI := (D.smoothStage n).charts;
    ContMDiff (𝓡∂ 4) 𝓘(ℝ,ℂ × ℂ) ∞
      (fun x : Stage T n => (((D.finiteModel n x).val.1 : ℂ), ((D.finiteModel n x).val.2 : ℂ)))

/-- Minimal legacy bridge from R3 `SBDefiningData T` to R2 `PlacementContractR2.SBDefiningData T`. -/
structure RawSBDataBridgeR2 {T : LevelTree} (D : SBDefiningData T) extends RawSBDataBridge D where
  certifiedStages : ∀ n, PlacementContractR2.SmoothStage T n
  charts_eq : ∀ n, (certifiedStages n).charts =
    (letI := (D.smoothStage n).charts
     DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace (tower.stageEquiv n))

/-- Smooth stage-5 corrected-to-raw comparison between R3 and R2 geometric towers. -/
structure Stage5SmoothComparison {Q : LevelTree}
    (G3 : GeometricTower Q 5) (G2 : PlacementContractR2.GeometricTower Q 5) where
  toRaw : Stage Q 5 ≃ₜ FiniteBranchingPlumbingTower.Stage Q 5
  root_eq : ∀ a, toRaw (rootMark Q 5 a) = Consumers.rootAttaching Q 5 a
  boundary_eq : toRaw '' physicalBoundary Q 5 = FiniteBranchingPlumbingTower.physicalBoundary Q 5
  spine_eq : ∀ j : Fin 4,
    toRaw '' lowerSpine G3.spines ⟨j.val,by omega⟩ =
      PlacementContractR2.lowerSpine G2.spines ⟨j.val,by omega⟩
  smooth : letI := G3.smoothStage.charts; letI := G2.smoothStage.charts;
    PlacementContractR2.SmoothEmbedding4 toRaw

/-- Complete explicit bridge from `SourcePlacementR4 G3` back to legacy
`PlacementContractR2.SourcePlacement G2`. Every missing legacy/DEFECT #7 hypothesis is named. -/
structure SourcePlacementR4ToR2Bridge {Q : LevelTree}
    {G3 : GeometricTower Q 5} (S : SourcePlacementR4 G3)
    (G2 : PlacementContractR2.GeometricTower Q 5) where
  definingBridge : RawSBDataBridgeR2 S.defining
  intrinsicRegular_eq : IntrinsicRegularMatchesOffLimit S.defining
  towerBridge : Stage5SmoothComparison G3 G2
  spines_compat : ∀ j : Fin 4,
    definingBridge.tower.stageEquiv 5 ''
      PlacementContract.lowerSpine S.tree (FiniteSpinesAssembly.allNodeSpines S.tree) 5 ⟨j.val,by omega⟩ =
        lowerSpine S.defining.spines ⟨j.val,by omega⟩

end Poincare4D.PlacementContractR4
