import RGAStatements
import ActualOffLimitRetainedSmooth
import ActualRetainedDensity

/-!
# T2 (Part 1): Unconditional R4 Retained Geometry Closure on Explicit Smooth-Stage Data

`ActualStableStage.definingData T hT` agrees definitionally with `ActualSBDefining.actualSBDefiningData T hT`
on every non-atlas field (same regions, slices, finite models, quotient `K`, `Retained`,
`finitePoint`, `stableFinitePoint`) and uses the coherent explicit atlas `ActualExplicitSeam.smoothStage T`.
Here we close `RetainedGeometryR4 (ActualStableStage.definingData T hT)` unconditionally with ZERO
hypotheses beyond `T : LevelTree` and `hT : NoTerminalVertices T`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.PlacementContractR4
open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices)
open PlacementContractR3 (SBDefiningData)
open CorrectedPresentation
open ActualStableStage
  (definingData region_eq finiteChart finiteChart_source finiteChart_value
   retainedCharts retainedCharts_atlas retainedManifold)
open ActualOffLimitStage
  (offLimit retained_subset_offLimit offLimitChart offLimitCharts offLimitManifold
   retainedFiniteChart_extends retainedIntoOffLimit_smoothEmbedding)

variable (T : LevelTree) (hT : NoTerminalVertices T)

/-- Unconditional R4 retained geometry witness for `ActualStableStage.definingData T hT`. -/
def retainedGeometryR4_explicit_witness : RetainedGeometryR4 (definingData T hT) where
  hausdorff := definingQuotientT2 (definingData T hT) (region_eq hT)
  dense := actual_retained_dense (definingData T hT) (region_eq hT)
  endPoint := actualEndRepresentative (definingData T hT) (region_eq hT)
  attaching_mem := root_openAttaching_mem (definingData T hT) (region_eq hT)
  finiteCharts := finiteChart hT
  source_eq := finiteChart_source hT
  value_eq := finiteChart_value hT
  charts := retainedCharts hT
  atlas_eq := retainedCharts_atlas hT
  manifold := retainedManifold hT
  regular := offLimit hT
  regular_eq := rfl
  retained_regular x := retained_subset_offLimit hT x.property
  regularCharts := offLimitCharts hT
  regularManifold := offLimitManifold hT
  regular_chart_eq n c := by
    refine ⟨offLimitChart hT n c, ⟨⟨n, c⟩, rfl⟩, ?_, ?_⟩
    · exact (retainedFiniteChart_extends hT n c).1
    · exact (retainedFiniteChart_extends hT n c).2
  retained_smooth := retainedIntoOffLimit_smoothEmbedding hT

/-- T2 unconditional closure on `ActualStableStage.definingData T hT`:
NO hypotheses beyond `T` and `hT : NoTerminalVertices T`. -/
theorem retainedGeometryR4_explicit :
    Nonempty (RetainedGeometryR4 (definingData T hT)) :=
  ⟨retainedGeometryR4_explicit_witness T hT⟩

/-- Unconditional `SBDefiningData` witness carrying the original closed regions,
literal `actualFiniteModel`, and `Nonempty (RetainedGeometryR4 D)`. -/
theorem exists_actualSBDefiningData_with_retainedGeometryR4 (T : LevelTree)
    (hT : NoTerminalVertices T) :
    ∃ D : SBDefiningData T, D.region = definingRegion T ∧
      (∀ n, HEq (D.finiteModel n) (CassonDesignRealization.ArbitraryTree.actualFiniteModel T n)) ∧
      Nonempty (RetainedGeometryR4 D) :=
  ⟨definingData T hT, rfl, fun _ => HEq.rfl, retainedGeometryR4_explicit T hT⟩

end Poincare4D.PlacementContractR4
