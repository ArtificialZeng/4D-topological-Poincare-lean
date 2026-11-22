import RGXStatements
import RGXActual
import RGXSanity
import ControlledSBPlacementTargetR2
import BetaIntFieldsTarget
import BetaRecognitionAdapter

/-!
# T1 (Part 1): Canonical R4 Ports from RGA onto `RGXStatements`

Ports onto the canonical freeze `RGXStatements.lean`:
- `exists_actualSBDefiningData_with_retainedGeometryR4` (reusing `RGXActual.retainedGeometryR4_explicit`)
- `RetainedGeometryR4.nonempty_regular` and `RetainedGeometryR4.regular_subset_intrinsic`
- Lean R3→R1 pullback adapter (`RawTowerComparison`, `RawSBDataBridge`, `r3ToR1SBDefiningData`)
  and the five definitional `r3ToR1_*` equalities
- R1 beta client instantiations `beta_geometry_iff_interiorConditions_r3` and
  `beta_recognition_of_compact_core_r3`
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.PlacementContractR4
open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices)
open GlobalSelfPlumbing (normalRadius)
open PlacementContractR3 (Stage stageMap rootMark physicalBoundary SBDefiningData OpenTorus)
open CorrectedPresentation (definingRegion)
open ActualStableStage (definingData)
open DifferentialGeometry.Manifold.Homeomorph
  (pullbackChartedSpace instIsManifoldPullback contMDiff_pullback contMDiff_symm_pullback)

/-- Unconditional `SBDefiningData` witness carrying the original closed regions,
literal `actualFiniteModel`, and `Nonempty (RetainedGeometryR4 D)`, reusing `RGXActual.retainedGeometryR4_explicit`. -/
theorem exists_actualSBDefiningData_with_retainedGeometryR4 (T : LevelTree)
    (hT : NoTerminalVertices T) :
    ∃ D : SBDefiningData T, D.region = definingRegion T ∧
      (∀ n, HEq (D.finiteModel n) (CassonDesignRealization.ArbitraryTree.actualFiniteModel T n)) ∧
      Nonempty (RetainedGeometryR4 D) :=
  ⟨definingData T hT, rfl, fun _ => HEq.rfl, retainedGeometryR4_explicit hT⟩

private def sampleOpenTorus (n : ℕ) : OpenTorus n :=
  let r := FiniteKinkPorts.outerRadius n
  let hr := FiniteKinkPorts.outerRadius_pos n
  (⟨(r : ℂ), mem_sphere_zero_iff_norm.mpr (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr])⟩,
   ⟨0, mem_ball_self (by norm_num [normalRadius])⟩)

theorem RetainedGeometryR4.nonempty_regular {T : LevelTree} {D : SBDefiningData T}
    (R : RetainedGeometryR4 D) : Nonempty R.regular :=
  let a := sampleOpenTorus (CoreCassonTarget.rootKinks T)
  ⟨⟨D.openAttaching a, R.retained_regular ⟨D.openAttaching a, R.attaching_mem a⟩⟩⟩

/-- Every point of `R.regular` admits an open 4D half-space chart in `D.K`, so the R4 explicit
regular locus is always contained in the old R3 intrinsic half-space locus. -/
theorem RetainedGeometryR4.regular_subset_intrinsic {T : LevelTree} {D : SBDefiningData T}
    (R : RetainedGeometryR4 D) :
    R.regular ⊆ {x : D.K | ∃ c : OpenPartialHomeomorph (EuclideanHalfSpace 4) D.K, x ∈ c.target} := by
  intro y hy
  let : Nonempty R.regular := R.nonempty_regular
  let : ChartedSpace (EuclideanHalfSpace 4) R.regular := R.regularCharts
  let z : R.regular := ⟨y, hy⟩
  let e : OpenPartialHomeomorph (EuclideanHalfSpace 4) R.regular :=
    (chartAt (EuclideanHalfSpace 4) z).symm
  let j : OpenPartialHomeomorph R.regular D.K :=
    R.isOpen_regular.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
  let c : OpenPartialHomeomorph (EuclideanHalfSpace 4) D.K := e.trans j
  let p : EuclideanHalfSpace 4 := chartAt (EuclideanHalfSpace 4) z z
  have hz : z ∈ (chartAt (EuclideanHalfSpace 4) z).source := mem_chart_source _ z
  have hp_e : p ∈ e.source := (chartAt (EuclideanHalfSpace 4) z).map_source hz
  have hp_c : p ∈ c.source := by
    refine ⟨hp_e, ?_⟩
    change e p ∈ j.source
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]
    trivial
  refine ⟨c, ?_⟩
  have hmem := c.map_source hp_c
  have hval : c p = y := by
    change j (e p) = y
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply]
    change ((chartAt (EuclideanHalfSpace 4) z).symm (chartAt (EuclideanHalfSpace 4) z z)).val = y
    rw [(chartAt (EuclideanHalfSpace 4) z).left_inv hz]
  rwa [hval] at hmem

/-- Coherent raw-to-corrected finite-stage homeomorphism family for all depths. -/
structure RawTowerComparison (T : LevelTree) where
  stageEquiv : ∀ n, FiniteBranchingPlumbingTower.Stage T n ≃ₜ Stage T n
  step_eq : ∀ n x, stageEquiv (n+1) (FiniteBranchingPlumbingTower.step T n x) =
    stageMap T (Nat.le_succ n) (stageEquiv n x)
  root_eq : ∀ n a, stageEquiv n (Consumers.rootAttaching T n a) = rootMark T n a
  boundary_eq : ∀ n,
    stageEquiv n '' FiniteBranchingPlumbingTower.physicalBoundary T n = physicalBoundary T n

/-- Minimal legacy bridge from R3 `SBDefiningData T` to R1 `PlacementContract.SBDefiningData T`
(`PlacementContract.SpineData T` is supplied unconditionally by `FiniteSpinesAssembly.allNodeSpines T`,
and raw smooth stages are constructed via `pullbackChartedSpace`). -/
structure RawSBDataBridge {T : LevelTree} (D : SBDefiningData T) where
  zeroFraming : PlacementContract.ZeroFramingCalibration T
  tower : RawTowerComparison T
  finite_smooth : ∀ n, letI := (D.smoothStage n).charts;
    ContMDiff (𝓡∂ 4) 𝓘(ℝ,ℂ × ℂ) ∞
      (fun x : Stage T n => (((D.finiteModel n x).val.1 : ℂ), ((D.finiteModel n x).val.2 : ℂ)))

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

/-- Lean R3→R1 defining-data adapter using `pullbackChartedSpace` and `FiniteSpinesAssembly.allNodeSpines`. -/
def r3ToR1SBDefiningData {T : LevelTree} (D : SBDefiningData T) (B : RawSBDataBridge D) :
    PlacementContract.SBDefiningData T where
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

theorem r3ToR1_K_eq {T : LevelTree} (D : SBDefiningData T) (B : RawSBDataBridge D) :
    (r3ToR1SBDefiningData D B).K = D.K := rfl

theorem r3ToR1_retained_eq {T : LevelTree} (D : SBDefiningData T) (B : RawSBDataBridge D) :
    (r3ToR1SBDefiningData D B).Retained = D.Retained := rfl

theorem r3ToR1_positiveFrontier_eq {T : LevelTree} (D : SBDefiningData T) (B : RawSBDataBridge D) :
    (r3ToR1SBDefiningData D B).positiveFrontier = D.positiveFrontier := rfl

theorem r3ToR1_closedAttaching_eq {T : LevelTree} (D : SBDefiningData T) (B : RawSBDataBridge D) :
    (r3ToR1SBDefiningData D B).closedAttaching = D.closedAttaching := rfl

theorem r3ToR1_openAttaching_eq {T : LevelTree} (D : SBDefiningData T) (B : RawSBDataBridge D) :
    (r3ToR1SBDefiningData D B).openAttaching = D.openAttaching := rfl

/-- R1 beta interior-conditions client instantiated on R3 `SBDefiningData T` via `r3ToR1SBDefiningData`. -/
theorem beta_geometry_iff_interiorConditions_r3
    {T : LevelTree} (D : SBDefiningData T) (br : RawSBDataBridge D)
    (B : ActualBetaDesign.BetaPresentation (r3ToR1SBDefiningData D br))
    {Y X : Type} [MetricSpace Y] [MetricSpace X]
    (r : B.Space ≃ₜ Y) (m : X ≃ₜ D.Retained) (q : C(X, Y))
    (model_eq : ∀ x, q x = ActualBetaDesign.realizedBetaMap B r (m x)) :
    BetaInterior.BetaInteriorGeometry B ↔
      BetaLocalization.InteriorConditions q (m ⁻¹' B.Interior) :=
  BetaInterior.geometry_iff_interiorConditions B r m q model_eq

/-- R1 beta compact-core recognition client instantiated on R3 `SBDefiningData T` via `r3ToR1SBDefiningData`. -/
theorem beta_recognition_of_compact_core_r3
    {T : LevelTree} (D : SBDefiningData T) (br : RawSBDataBridge D)
    (B : ActualBetaDesign.BetaPresentation (r3ToR1SBDefiningData D br))
    {Y : Type} [MetricSpace Y] (r : B.Space ≃ₜ Y)
    (X : Type) [MetricSpace X] (m : X ≃ₜ D.Retained) (q : C(X, Y))
    (hq : ∀ x, q x = ActualBetaDesign.realizedBetaMap B r (m x))
    (U : Set X) (hproper : IsProperMap q) (hsur : Function.Surjective q)
    (hU : IsOpen U) (hV : IsOpen (q '' U)) (hsat : q ⁻¹' (q '' U) = U)
    (hsingle : ∀ x, x ∉ U → ∀ z, q z = q x → z = x)
    (S₀ T₀ : Type) [MetricSpace S₀] [CompactSpace S₀] [MetricSpace T₀] [CompactSpace T₀]
    (d : BetaSphereBridge.CompactCoreData q U (m ⁻¹' range B.collar) S₀ T₀)
    (happ : BetaSphereBridge.UniformRelative d.f d.C) :
    ActualBetaDesign.actualBetaRecognitionTarget B r :=
  BetaSphereBridge.beta_recognition_of_compact_core B r X m q hq U hproper hsur
    hU hV hsat hsingle S₀ T₀ d happ

end Poincare4D.PlacementContractR4
