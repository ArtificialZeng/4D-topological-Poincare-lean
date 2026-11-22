import I5CReduction
import I5CNullHomotopy
import I5CDiskApproxReduce
import I5CPeelFinite
import I5CPi1Sphere
import H1I2Status

/-!
# §10 H1 Improvement 5 (`I5C`) — Consolidated Reduction Status

Discharges all unconditionally proved leaves and compiled sub-leaf reductions inside `I5C` and
wires the resulting reduction directly into the downstream consumer `H1I2.improveTargets_of_geometry`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I5C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport H1I2

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Consolidated reduction of `i5GeometryW R` after discharging proved leaf L2
(`finiteFrontierNullHomotopyLeaf_holds`), the Risk #1 (XL) split (`transverseDiskApproximationLeaf_of_subleaves`),
and the Risk #2 (L) finiteness proof (`innermostDiskPeelingLeaf_of_subdisk`). -/
theorem i5GeometryW_of_open_leaves (R : OriginalRealization U)
    (hFG : FrontierPi1FGLeaf U)
    (hL3a : FrontierEmbeddedGeneratorsLeaf U)
    (hL3b : SmoothEmbeddedDisksLeaf U)
    (hL3c : DisjointInteriorTransversalityLeaf U)
    (hSubdisk : InnermostSubdiskLeaf U)
    (hPi1 : InteriorTwoHandlePi1Leaf U)
    (hInv123 : InteriorTwoHandleInv123Leaf U)
    (hInv4 : InteriorTwoHandleInv4Leaf U) :
    i5GeometryW R :=
  i5GeometryW_of_leaves R hFG (finiteFrontierNullHomotopyLeaf_holds R)
    (transverseDiskApproximationLeaf_of_subleaves hL3a hL3b hL3c)
    (innermostDiskPeelingLeaf_of_subdisk hSubdisk) hPi1 hInv123 hInv4

theorem i5GeometryR2_of_open_leaves (R : OriginalRealization U)
    (hFG : FrontierPi1FGLeaf U)
    (hL3a : FrontierEmbeddedGeneratorsLeaf U)
    (hL3b : SmoothEmbeddedDisksLeaf U)
    (hL3c : DisjointInteriorTransversalityLeaf U)
    (hSubdisk : InnermostSubdiskLeaf U)
    (hPi1 : InteriorTwoHandlePi1Leaf U)
    (hInv123 : InteriorTwoHandleInv123Leaf U)
    (hInv4 : InteriorTwoHandleInv4Leaf U) :
    i5GeometryR2 R :=
  i5GeometryR2_of_leaves R hFG (finiteFrontierNullHomotopyLeaf_holds R)
    (transverseDiskApproximationLeaf_of_subleaves hL3a hL3b hL3c)
    (innermostDiskPeelingLeaf_of_subdisk hSubdisk) hPi1 hInv123 hInv4

/-- Direct wiring into the frozen downstream consumer `H1I2.improveTargets_of_geometry`. -/
theorem improveTargets_of_i5_open_leaves (R : OriginalRealization U)
    (h2 : i2GeometryW R) (h3 : i3GeometryW R) (h4 : i4GeometryWR21 R)
    (hmeet : stagesMeetFrontier R)
    (hFG : FrontierPi1FGLeaf U)
    (hL3a : FrontierEmbeddedGeneratorsLeaf U)
    (hL3b : SmoothEmbeddedDisksLeaf U)
    (hL3c : DisjointInteriorTransversalityLeaf U)
    (hSubdisk : InnermostSubdiskLeaf U)
    (hPi1 : InteriorTwoHandlePi1Leaf U)
    (hInv123 : InteriorTwoHandleInv123Leaf U)
    (hInv4 : InteriorTwoHandleInv4Leaf U) :
    ∀ k, k < 5 → improveTarget R k :=
  improveTargets_of_geometry R h2 h3 h4
    (i5GeometryW_of_open_leaves R hFG hL3a hL3b hL3c hSubdisk hPi1 hInv123 hInv4) hmeet

end Poincare4D.H1.Handle.I5C
