import I3AMarkedStripGerm
import I3AInv2Subtract

/-!
# H1 Improvement 3 — Final Compiled Reduction with L2 and L5 Unconditionally Discharged (`I3AProvedChain`)

Combines:
* `i3GeometryW_of_split_leaves` (`I3AL3Split`),
* `markedStripGermLeaf_holds : MarkedStripGermLeaf U` (L2 proved unconditionally in `I3AMarkedStripGerm`),
* `twoHandleInv2PreservationLeaf_holds : TwoHandleInv2PreservationLeaf U` (L5 proved unconditionally in `I3AInv2Subtract`).
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I3A
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- `i3GeometryW R` with BOTH L2 (`MarkedStripGermLeaf U`) and L5 (`TwoHandleInv2PreservationLeaf U`)
unconditionally proved and discharged. Residual open leaves: L1, L3b, L3c, L4, L6. -/
theorem i3GeometryW_of_remaining_leaves (R : OriginalRealization U)
    (hL1 : FiniteRelPi1GenLeaf R)
    (hL3b : RelativeDiskInteriorEmbeddingLeaf R)
    (hL3c : DiskFrontierTransversalityLeaf R)
    (hL4 : InnermostSubdiskSiteLeaf R)
    (hL6 : TwoHandleRelPi1TransportLeaf U) :
    i3GeometryW R :=
  i3GeometryW_of_split_leaves R hL1 markedStripGermLeaf_holds hL3b hL3c hL4
    twoHandleInv2PreservationLeaf_holds hL6

/-- Official non-vacuous `i3GeometryR2 R` with L2, L5, and the handle model unconditionally discharged. -/
theorem i3GeometryR2_of_remaining_leaves (R : OriginalRealization U)
    (hL1 : FiniteRelPi1GenLeaf R)
    (hL3b : RelativeDiskInteriorEmbeddingLeaf R)
    (hL3c : DiskFrontierTransversalityLeaf R)
    (hL4 : InnermostSubdiskSiteLeaf R)
    (hL6 : TwoHandleRelPi1TransportLeaf U) :
    i3GeometryR2 R :=
  i3GeometryR2_of_leaves R hL1
    (embeddedTransverseDiskFamily_of_L3b_L3c R hL3b hL3c)
    hL4 twoHandleInv2PreservationLeaf_holds hL6

/-- `improveTarget R 2` (H1 improvement 3) from the 5 remaining open leaves. -/
theorem improveTarget_two_of_remaining_leaves (R : OriginalRealization U)
    (hL1 : FiniteRelPi1GenLeaf R)
    (hL3b : RelativeDiskInteriorEmbeddingLeaf R)
    (hL3c : DiskFrontierTransversalityLeaf R)
    (hL4 : InnermostSubdiskSiteLeaf R)
    (hL6 : TwoHandleRelPi1TransportLeaf U) :
    improveTarget R 2 :=
  improveTarget_two_of_R2 R (i3GeometryR2_of_remaining_leaves R hL1 hL3b hL3c hL4 hL6)

end Poincare4D.H1.Handle.I3A
