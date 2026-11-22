import RGAStatements

/-!
# T3 (Part 1): Interface-Drift Adapters (DEFECT #9)

Provides:
1. `r3ToR1SBDefiningData`: `PlacementContractR3.SBDefiningData T → RawSBDataBridge D →
   PlacementContract.SBDefiningData T`, preserving `K`, `Retained`, `positiveFrontier`,
   `closedAttaching`, `openAttaching` DEFINITIONALLY (`rfl`), and supplying
   `PlacementContract.SpineData T` unconditionally from `FiniteSpinesAssembly.allNodeSpines`.
2. `r3ToR2SBDefiningData`, `r4ToR2RetainedGeometry`, and `r4ToR2SourcePlacement`:
   maps `SourcePlacementR4 G3` + explicit `SourcePlacementR4ToR2Bridge S G2` to
   `PlacementContractR2.SourcePlacement G2`, with every missing legacy/DEFECT #7 hypothesis
   (specifically `IntrinsicRegularMatchesOffLimit`) explicitly named.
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
  (Stage rootMark physicalBoundary lowerSpine GeometricTower SBDefiningData)
open DifferentialGeometry.Manifold.Homeomorph
  (pullbackChartedSpace instIsManifoldPullback contMDiff_pullback contMDiff_symm_pullback)

section Helpers

private theorem smoothEmbedding4_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [ChartedSpace (EuclideanHalfSpace 4) X]
    [ChartedSpace (EuclideanHalfSpace 4) Y] [ChartedSpace (EuclideanHalfSpace 4) Z]
    {f : X → Y} {g : Y → Z}
    (hg : PlacementContractR2.SmoothEmbedding4 g)
    (hf : PlacementContractR2.SmoothEmbedding4 f) :
    PlacementContractR2.SmoothEmbedding4 (g ∘ f) := by
  refine ⟨hg.1.comp hf.1, hg.2.1.comp hf.2.1, fun x => ?_⟩
  rw [mfderiv_comp x (hg.1.mdifferentiable (by simp) (f x)) (hf.1.mdifferentiable (by simp) x)]
  exact (hg.2.2 (f x)).comp (hf.2.2 x)

private def pullbackRawSmoothStage {T : LevelTree} (D : SBDefiningData T)
    (tw : RawTowerComparison T) (n : ℕ) : PlacementContract.SmoothStage T n :=
  letI : ChartedSpace (EuclideanHalfSpace 4) (Stage T n) := (D.smoothStage n).charts
  letI : IsManifold (𝓡∂ 4) ∞ (Stage T n) := (D.smoothStage n).manifold
  { charts := pullbackChartedSpace (H := EuclideanHalfSpace 4) (tw.stageEquiv n)
    manifold := instIsManifoldPullback (I := 𝓡∂ 4) (n := ∞) (tw.stageEquiv n)
    boundary_eq := by
      let : ChartedSpace (EuclideanHalfSpace 4) (FiniteBranchingPlumbingTower.Stage T n) :=
        pullbackChartedSpace (H := EuclideanHalfSpace 4) (tw.stageEquiv n)
      ext x
      have hiff : (𝓡∂ 4).IsBoundaryPoint x ↔
          @ModelWithCorners.IsBoundaryPoint ℝ _ _ _ _ _ _ (𝓡∂ 4) (Stage T n) _
            (D.smoothStage n).charts (tw.stageEquiv n x) := by
        simp only [ModelWithCorners.isBoundaryPoint_iff, extChartAt_coe]
        rfl
      change (𝓡∂ 4).IsBoundaryPoint x ↔ _
      rw [hiff]
      have hb : tw.stageEquiv n x ∈
          @ModelWithCorners.boundary ℝ _ _ _ _ _ _ (𝓡∂ 4) (Stage T n) _ (D.smoothStage n).charts ↔
          tw.stageEquiv n x ∈ physicalBoundary T n := by
        rw [(D.smoothStage n).boundary_eq]
      change tw.stageEquiv n x ∈
          @ModelWithCorners.boundary ℝ _ _ _ _ _ _ (𝓡∂ 4) (Stage T n) _ (D.smoothStage n).charts ↔ _
      rw [hb, ← tw.boundary_eq n, (tw.stageEquiv n).injective.mem_set_image] }

end Helpers

section SBDefiningAdapters
variable {T : LevelTree} (D : SBDefiningData T)

/-- Adapter 1 (DEFECT #9): R3 `SBDefiningData T` → R1 `PlacementContract.SBDefiningData T`,
parameterized by the minimal legacy bridge `RawSBDataBridge D`. -/
def r3ToR1SBDefiningData (B : RawSBDataBridge D) : PlacementContract.SBDefiningData T where
  infinite := D.infinite
  zeroFraming := B.zeroFraming
  spines := FiniteSpinesAssembly.allNodeSpines T
  region := D.region
  slice := D.slice
  region_compact := D.compact
  region_nonempty := D.nonempty
  nested := D.nested
  disjoint := D.disjoint
  finiteModel n := (B.tower.stageEquiv n).trans (D.finiteModel n)
  finite_coherent n x := by
    change (D.finiteModel (n+1) (B.tower.stageEquiv (n+1) (FiniteBranchingPlumbingTower.step T n x))).val = _
    rw [B.tower.step_eq n x]
    exact D.finite_coherent n (B.tower.stageEquiv n x)
  finite_root n a := by
    change (D.finiteModel n (B.tower.stageEquiv n (Consumers.rootAttaching T n a))).val = _
    rw [B.tower.root_eq n a]
    exact D.finite_root n a
  smoothStage := pullbackRawSmoothStage D B.tower
  exteriorCharts := D.exteriorCharts
  exteriorManifold := D.exteriorManifold
  finite_forward_smooth n := by
    let : ChartedSpace (EuclideanHalfSpace 4) (Stage T n) := (D.smoothStage n).charts
    let : IsManifold (𝓡∂ 4) ∞ (Stage T n) := (D.smoothStage n).manifold
    let : ChartedSpace (EuclideanHalfSpace 4) (FiniteBranchingPlumbingTower.Stage T n) :=
      pullbackChartedSpace (H := EuclideanHalfSpace 4) (B.tower.stageEquiv n)
    let : ChartedSpace (EuclideanHalfSpace 4)
        {x : PlacementContractR3.FullHandle T | x ∉ ⋃ v, interior (D.region n v)} :=
      D.exteriorCharts n
    exact (D.finite_forward n).comp (contMDiff_pullback (I := 𝓡∂ 4) (n := ∞) (B.tower.stageEquiv n))
  finite_inverse_smooth n := by
    let : ChartedSpace (EuclideanHalfSpace 4) (Stage T n) := (D.smoothStage n).charts
    let : IsManifold (𝓡∂ 4) ∞ (Stage T n) := (D.smoothStage n).manifold
    let : ChartedSpace (EuclideanHalfSpace 4) (FiniteBranchingPlumbingTower.Stage T n) :=
      pullbackChartedSpace (H := EuclideanHalfSpace 4) (B.tower.stageEquiv n)
    let : ChartedSpace (EuclideanHalfSpace 4)
        {x : PlacementContractR3.FullHandle T | x ∉ ⋃ v, interior (D.region n v)} :=
      D.exteriorCharts n
    change ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ ((B.tower.stageEquiv n).symm ∘ (D.finiteModel n).symm)
    exact (contMDiff_symm_pullback (I := 𝓡∂ 4) (n := ∞) (B.tower.stageEquiv n)).comp (D.finite_inverse n)
  finite_smooth n := by
    let : ChartedSpace (EuclideanHalfSpace 4) (Stage T n) := (D.smoothStage n).charts
    let : IsManifold (𝓡∂ 4) ∞ (Stage T n) := (D.smoothStage n).manifold
    let : ChartedSpace (EuclideanHalfSpace 4) (FiniteBranchingPlumbingTower.Stage T n) :=
      pullbackChartedSpace (H := EuclideanHalfSpace 4) (B.tower.stageEquiv n)
    exact (B.finite_smooth n).comp (contMDiff_pullback (I := 𝓡∂ 4) (n := ∞) (B.tower.stageEquiv n))

theorem r3ToR1_K_eq (B : RawSBDataBridge D) :
    (r3ToR1SBDefiningData D B).K = D.K := rfl

theorem r3ToR1_retained_eq (B : RawSBDataBridge D) :
    (r3ToR1SBDefiningData D B).Retained = D.Retained := rfl

theorem r3ToR1_positiveFrontier_eq (B : RawSBDataBridge D) :
    (r3ToR1SBDefiningData D B).positiveFrontier = D.positiveFrontier := rfl

theorem r3ToR1_closedAttaching_eq (B : RawSBDataBridge D) :
    (r3ToR1SBDefiningData D B).closedAttaching = D.closedAttaching := rfl

theorem r3ToR1_openAttaching_eq (B : RawSBDataBridge D) :
    (r3ToR1SBDefiningData D B).openAttaching = D.openAttaching := rfl

/-- R3 `SBDefiningData T` → R2 `PlacementContractR2.SBDefiningData T`. -/
def r3ToR2SBDefiningData (B : RawSBDataBridgeR2 D) : PlacementContractR2.SBDefiningData T where
  toSBDefiningData := r3ToR1SBDefiningData D B.toRawSBDataBridge
  certifiedStages := B.certifiedStages
  charts_eq := B.charts_eq

/-- R4 `RetainedGeometryR4 D` → legacy R2 `PlacementContractR2.RetainedGeometry`,
explicitly naming the DEFECT #7 equality `IntrinsicRegularMatchesOffLimit D`. -/
def r4ToR2RetainedGeometry (R : RetainedGeometryR4 D) (B : RawSBDataBridgeR2 D)
    (hreg : IntrinsicRegularMatchesOffLimit D) :
    PlacementContractR2.RetainedGeometry (r3ToR2SBDefiningData D B) where
  hausdorff := R.hausdorff
  retained_dense := R.dense
  endPoint := R.endPoint
  openAttaching_mem := R.attaching_mem
  retainedCharts := R.charts
  retainedManifold := R.manifold
  regular := R.regular
  regular_eq := R.regular_eq.trans hreg.symm
  retained_regular := R.retained_regular
  regularCharts := R.regularCharts
  regularManifold := R.regularManifold
  retained_inclusion_smooth := R.retained_smooth

end SBDefiningAdapters

section SourcePlacementAdapter
variable {Q : LevelTree} {G3 : GeometricTower Q 5} {G2 : PlacementContractR2.GeometricTower Q 5}

/-- Adapter 2 (DEFECT #9): `SourcePlacementR4 G3` → legacy `PlacementContractR2.SourcePlacement G2`
through the explicit bridge `SourcePlacementR4ToR2Bridge S G2`. -/
def r4ToR2SourcePlacement (S : SourcePlacementR4 G3) (B : SourcePlacementR4ToR2Bridge S G2) :
    PlacementContractR2.SourcePlacement G2 where
  tree := S.tree
  defining := r3ToR2SBDefiningData S.defining B.definingBridge
  retainedGeometry := r4ToR2RetainedGeometry S.defining S.geometry B.definingBridge B.intrinsicRegular_eq
  intoTower := (⟨B.towerBridge.toRaw, B.towerBridge.toRaw.continuous⟩ : C(_, _)).comp S.intoTower
  embedding := B.towerBridge.toRaw.isEmbedding.comp S.embedding
  negative_eq := by
    change (B.towerBridge.toRaw ∘ S.intoTower) '' range S.defining.closedAttaching = _
    rw [image_comp, S.negative_eq]
    ext y
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, (B.towerBridge.root_eq a).symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨rootMark Q 5 a, ⟨a, rfl⟩, B.towerBridge.root_eq a⟩
  boundary_meet := by
    change range (B.towerBridge.toRaw ∘ S.intoTower) ∩
      FiniteBranchingPlumbingTower.physicalBoundary Q 5 = range (Consumers.rootAttaching Q 5)
    rw [range_comp, ← B.towerBridge.boundary_eq,
        ← Set.image_inter B.towerBridge.toRaw.injective, S.boundary_meet]
    ext y
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, (B.towerBridge.root_eq a).symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨rootMark Q 5 a, ⟨a, rfl⟩, B.towerBridge.root_eq a⟩
  stage_frontier := by
    change frontier (range (B.towerBridge.toRaw ∘ S.intoTower)) =
      (B.towerBridge.toRaw ∘ S.intoTower) '' S.defining.positiveFrontier
    rw [range_comp, ← B.towerBridge.toRaw.image_frontier, S.stage_frontier, image_comp]
  four_spines j := by
    change (B.towerBridge.toRaw ∘ S.intoTower) ''
      (S.defining.q '' (fun x => (S.defining.finiteModel 5 (B.definingBridge.tower.stageEquiv 5 x)).val) ''
        PlacementContract.lowerSpine S.tree (FiniteSpinesAssembly.allNodeSpines S.tree) 5 ⟨j.val, by omega⟩) = _
    have hcomp :
        (fun x => (S.defining.finiteModel 5 (B.definingBridge.tower.stageEquiv 5 x)).val) ''
          PlacementContract.lowerSpine S.tree (FiniteSpinesAssembly.allNodeSpines S.tree) 5 ⟨j.val, by omega⟩ =
        (fun x => (S.defining.finiteModel 5 x).val) '' lowerSpine S.defining.spines ⟨j.val, by omega⟩ := by
      rw [← B.spines_compat j, ← image_comp]; rfl
    rw [hcomp, image_comp, S.four_spines j, B.towerBridge.spine_eq j]
  smooth_retained := by
    let : ChartedSpace (EuclideanHalfSpace 4) S.defining.Retained := S.geometry.charts
    let : ChartedSpace (EuclideanHalfSpace 4) (Stage Q 5) := G3.smoothStage.charts
    let : ChartedSpace (EuclideanHalfSpace 4) (FiniteBranchingPlumbingTower.Stage Q 5) := G2.smoothStage.charts
    exact smoothEmbedding4_comp
      (f := fun x : S.defining.Retained => S.intoTower x.val)
      (g := B.towerBridge.toRaw)
      B.towerBridge.smooth S.smooth_retained
  smooth_regular := by
    let : ChartedSpace (EuclideanHalfSpace 4) S.geometry.regular := S.geometry.regularCharts
    let : ChartedSpace (EuclideanHalfSpace 4) (Stage Q 5) := G3.smoothStage.charts
    let : ChartedSpace (EuclideanHalfSpace 4) (FiniteBranchingPlumbingTower.Stage Q 5) := G2.smoothStage.charts
    exact smoothEmbedding4_comp
      (f := fun x : S.geometry.regular => S.intoTower x.val)
      (g := B.towerBridge.toRaw)
      B.towerBridge.smooth S.smooth_regular

end SourcePlacementAdapter
end Poincare4D.PlacementContractR4
