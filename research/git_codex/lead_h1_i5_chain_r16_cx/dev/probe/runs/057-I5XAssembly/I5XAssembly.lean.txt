import I5XReduction
import I5XRankOne
import I5XNoncompact
import I5XInteriorLoops
import I5XTailAdjunction
import I5XRelativeH2
import I5XFrontierFG

noncomputable section
set_option autoImplicit false

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

theorem i5GeometryW_of_remaining_leaves (R : OriginalRealization U)
    (hFG : compactFrontierFGTarget U)
    (hDisks : interiorInitialDiskFamilyTarget U) (hRank : rankedTradeCostAtLeastTwoTarget U)
    (hTwo : twoDiskAdjunctionTarget) (hThree : threeDiskAdjunctionTarget)
    (hTriple : relativeTripleVanishingTarget) (hExc : tradeExcisionTarget U)
    (hLow : tradeTraceLowHomologyTarget U) : i5GeometryW R :=
  i5GeometryW_of_leaves R hFG interiorLoopFamilyTarget_holds
    (initialDiskFamilyTarget_of_interior hDisks) (rankedTradeTarget_of_costAtLeastTwo hRank)
    (frontierTradePi1Target_of_diskAdjunctions hTwo hThree)
    (tailTradePi1Target_of_diskAdjunctions hTwo hThree)
    inv123TradeTarget_holds (inv4TradeTarget_of_triangle hTriple hExc hLow)

/-- Strongest current reduction, with compact-frontier finite generation supplied. -/
theorem i5GeometryW_of_disk_trade_leaves (R : OriginalRealization U)
    (hDisks : interiorInitialDiskFamilyTarget U) (hRank : rankedTradeCostAtLeastTwoTarget U)
    (hTwo : twoDiskAdjunctionTarget) (hThree : threeDiskAdjunctionTarget)
    (hTriple : relativeTripleVanishingTarget) (hExc : tradeExcisionTarget U)
    (hLow : tradeTraceLowHomologyTarget U) : i5GeometryW R :=
  i5GeometryW_of_remaining_leaves R compactFrontierFGTarget_holds hDisks hRank hTwo hThree
    hTriple hExc hLow

end Poincare4D.H1.Handle.I5X
