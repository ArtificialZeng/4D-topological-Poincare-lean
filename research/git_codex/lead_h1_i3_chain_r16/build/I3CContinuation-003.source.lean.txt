import I3CPairedObstruction
import I3CFiniteLoopAssembly
import I3CScalarRegular
import I3CHalfTwoAttach
import I3CHalfTwoSubtract
import I3CRetainedDisks

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

theorem i3GeometryW_of_remaining_three_leaves (R : OriginalRealization U)
    (hMarked : MarkedRelativeGeneralPosition U)
    (hInterior : AdmittedInteriorGeneralPosition U)
    (hRouting : AdmittedExchangeRoutingLeaf R) :
    i3GeometryW R :=
  i3GeometryW_of_loop_and_geometry_leaves R (finiteLoopPresentationLeaf_holds R)
    hMarked hInterior hRouting

/-- For any actual singleton subtraction result with support inside the band,
the canonical placements both preserve the first two invariants. -/
theorem i3_two_subtract_preserves_invUpTo_two_in_band
    (R : OriginalRealization U) (m b n : ℕ) {X : Set (W U)} {N : NeatFrontier U X}
    (S : HandleSiteR2 X N .subtract) (hk : S.k = 2)
    (O : Set (W U)) (hO : O ⊆ H1.band R m b)
    (Res : HandleResultR2 X N .subtract (fun _ : Fin 1 => S) O)
    (hInv : InvUpTo 2 n X) :
    InvUpTo 2 n Res.tail := by
  cases hp : S.placement with
  | interior => exact interior_two_subtract_preserves_invUpTo_two_in_band R m b n S hk hp O hO Res hInv
  | half s =>
    exact half_two_subtract_preserves_invUpTo_two S hk s hp O
      ((I5X.isCompact_closure_band R m b).of_isClosed_subset isClosed_closure (closure_mono hO))
      Res hInv
  | mixed s => exact (mixed_handleSiteR2_impossible S s hp).elim

end Poincare4D.H1.Handle.I3C
