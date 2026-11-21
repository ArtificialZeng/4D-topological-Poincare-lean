import I3UInteriorRepack
import I3CExchangeSelection

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The original cut-update interface with actual marking comparisons at
both ends so it can be iterated. -/
def LinkedInteriorCutUpdateLeaf (R : OriginalRealization U) : Prop :=
  ∀ (m b n : ℕ) (X : Set (W U)) (N : NeatFrontier U X)
    (S : ExchangeState (H1.band R m b) n N), ExchangeGeometry.MarkedReads S.geometry →
    ∀ (i : Fin S.geometry.presentation.count) (C : InteriorCutCircle N (S.geometry.disk i).read)
      (mode : Mode) (Q : InteriorDiskRequest (H1.band R m b) X N mode),
      Q.seed '' cutDisk = (S.geometry.disk i).read '' C.closedCut →
      ∃ M : InteriorExchange (H1.band R m b) N, M.mode = mode ∧ M.site.disk = Q.seed '' cutDisk ∧
        ∀ r : M.Result, InvUpTo 2 n r.tail →
          ∃ S' : ExchangeState (H1.band R m b) n r.neat, S'.complexity < S.complexity ∧
            ExchangeGeometry.MarkedReads S'.geometry

/-- Algebraic rebasing of the actual marked reads; all geometric work and the
strict count decrease are separate from this transport assertion. -/
def InteriorMarkedPresentationTransportLeaf (R : OriginalRealization U) : Prop :=
  ∀ (m b n : ℕ) (X : Set (W U)) (N : NeatFrontier U X)
    (S : ExchangeState (H1.band R m b) n N), ExchangeGeometry.MarkedReads S.geometry →
    ∀ (i : Fin S.geometry.presentation.count) (C : InteriorCutCircle N (S.geometry.disk i).read)
      (M : InteriorExchange (H1.band R m b) N) (r : M.Result),
      M.site.disk = (S.geometry.disk i).read '' C.closedCut →
      closure M.window ⊆ interiorStratum U →
      Disjoint (observedDiskBoundaries S.geometry) (closure M.window) →
      InvUpTo 2 n r.tail → Nonempty (RebasedDiskPresentation S.geometry r.tail)

theorem linkedInteriorCutUpdate_of_markedPresentationTransport (R : OriginalRealization U)
    (hTransport : InteriorMarkedPresentationTransportLeaf R) : LinkedInteriorCutUpdateLeaf R := by
  intro m b n X N S hLink i C mode Q hQ
  have hB := I5X.isOpen_band R m b
  obtain ⟨M,hMode,hDisk,hPhys,hBoundary,hSafe,hFront⟩ :=
    isolated_signed_interior_exchange S.geometry hB i C mode Q hQ
  have hCore := hDisk.trans hQ
  refine ⟨M,hMode,hDisk,fun r hInv => ?_⟩
  obtain ⟨A⟩ := hTransport m b n X N S hLink i C M r hCore hPhys hBoundary hInv
  exact interior_state_of_rebased_marked_disks S hB i C M r hInv hCore hBoundary hSafe (hFront r) A

end Poincare4D.H1.Handle.I3U
