import I4CReduction
import I4CSubExcision
import I4CCompactSideH0
import I4CObstruction

/-!
# I4 Assembly — plugging all five unconditionally proved leaves into the chain (`I4CAssembly`)

Proves:
- `i4FiniteGenH2_of_compactH1FG`: reduces all of I4a (`Module.Finite ℤ (H_2(X, ∂⁻_n X))`)
  to the single remaining leaf `I4CompactH1FG U`.
- `i4GeometryWR21_of_remaining_leaves`: reduces frozen `i4GeometryWR21 R` from 9 leaves
  to the 4 remaining open leaves (`I4CompactH1FG`, `I4TraceH1Zero`, `I4GeneratorBatch`,
  `I4PreservesInv123`).
- `i4GeometryR21_of_remaining_leaves` and `improveTarget_three_of_remaining_leaves`:
  non-vacuous forms via `handleNeatTargetR2_holds .attach`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- I4a reduced to a single open leaf: `I4CompactH1FG U → I4FiniteGenH2 R`. -/
theorem i4FiniteGenH2_of_compactH1FG (R : OriginalRealization U)
    (hH1 : I4CompactH1FG U) : I4FiniteGenH2 R :=
  i4FiniteGenH2_of_leaves R i4CollarExcisionTail_holds i4CollarExcisionCompact_holds
    (i4TripleCommensurability_holds R) hH1 i4CompactSideH0FG_holds

/-- `i4GeometryWR21 R` reduced to the 4 remaining open leaves (5 leaves discharged unconditionally). -/
theorem i4GeometryWR21_of_remaining_leaves (R : OriginalRealization U)
    (hH1 : I4CompactH1FG U)
    (hTraceH1 : I4TraceH1Zero U)
    (hBatch : I4GeneratorBatch R)
    (hInv123 : I4PreservesInv123 R) :
    i4GeometryWR21 R :=
  i4GeometryWR21_of_leaves R i4CollarExcisionTail_holds i4CollarExcisionCompact_holds
    (i4TripleCommensurability_holds R) hH1 i4CompactSideH0FG_holds
    i4SubtractionExcision_holds hTraceH1 hBatch hInv123

/-- Official non-vacuous `i4GeometryR21 R` from the 4 remaining open leaves via `handleNeatTargetR2_holds`. -/
theorem i4GeometryR21_of_remaining_leaves (R : OriginalRealization U)
    (hH1 : I4CompactH1FG U)
    (hTraceH1 : I4TraceH1Zero U)
    (hBatch : I4GeneratorBatch R)
    (hInv123 : I4PreservesInv123 R) :
    i4GeometryR21 R :=
  improvementGeometryIf_mono (seqR2_of_seqW (handleNeatTargetR2_holds .attach) i4Allowed)
    (i4GeometryWR21_of_remaining_leaves R hH1 hTraceH1 hBatch hInv123)

/-- `improveTarget R 3` from `stagesMeetFrontier R` and the 4 remaining open leaves. -/
theorem improveTarget_three_of_remaining_leaves (R : OriginalRealization U)
    (hC : stagesMeetFrontier R)
    (hH1 : I4CompactH1FG U)
    (hTraceH1 : I4TraceH1Zero U)
    (hBatch : I4GeneratorBatch R)
    (hInv123 : I4PreservesInv123 R) :
    improveTarget R 3 :=
  improveTarget_three_of_WR21 R (handleNeatTargetR2_holds .attach) hC
    (i4GeometryWR21_of_remaining_leaves R hH1 hTraceH1 hBatch hInv123)

end Poincare4D.H1.Handle.I4C
