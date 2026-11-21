import I3UHalfIsolation
import I3UInteriorUpdate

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

/-- The original two moves, keeping the updated data linked to their marks. -/
def LinkedHalfCutUpdateLeaf (R : OriginalRealization U) : Prop :=
  ∀ (m b n : ℕ) (X : Set (W U)) (N : NeatFrontier U X)
    (S : ExchangeState (H1.band R m b) n N), ExchangeGeometry.MarkedReads S.geometry →
    ∀ C : BoundaryCut S.geometry,
      ∃ M : HalfExchange (H1.band R m b) N,
        M.side = (S.geometry.presentation.mark C.i).side ∧
        M.site.disk = (S.geometry.boundary C.i).upper '' Icc C.a C.d ∧
        ∀ r : M.Result, InvUpTo 2 n r.tail →
          ∃ (E' : ExchangeGeometry (H1.band R m b) r.neat) (i : Fin E'.presentation.count)
            (D : InteriorCutCircle r.neat (E'.disk i).read)
            (M' : InteriorExchange (H1.band R m b) r.neat),
            M'.mode = M.mode ∧ M'.site.disk = (E'.disk i).read '' D.closedCut ∧
            ∀ r' : M'.Result, InvUpTo 2 n r'.tail →
              ∃ S' : ExchangeState (H1.band R m b) n r'.neat, S'.complexity < S.complexity ∧
                ExchangeGeometry.MarkedReads S'.geometry

/-- Given the isolated first move, rebuild the linked family so the flat
cut becomes an interior cut of the same sign without increasing complexity. -/
def HalfToInteriorBridgeLeaf (R : OriginalRealization U) : Prop :=
  ∀ (m b n : ℕ) (X : Set (W U)) (N : NeatFrontier U X)
    (S : ExchangeState (H1.band R m b) n N), ExchangeGeometry.MarkedReads S.geometry →
    ∀ C : BoundaryCut S.geometry,
      ∃ M : HalfExchange (H1.band R m b) N,
        M.side = (S.geometry.presentation.mark C.i).side ∧
        M.site.disk = (S.geometry.boundary C.i).upper '' Icc C.a C.d ∧
        (∀ j, j ≠ C.i → Disjoint ((S.geometry.disk j).read '' cutDisk) (closure M.window)) ∧
        Disjoint (range (lowerBoundaryRead S.geometry C.i)) (closure M.window) ∧
        ∀ r : M.Result, InvUpTo 2 n r.tail →
          ∃ (T : ExchangeState (H1.band R m b) n r.neat)
            (i : Fin T.geometry.presentation.count)
            (D : InteriorCutCircle r.neat (T.geometry.disk i).read)
            (Q : InteriorDiskRequest (H1.band R m b) r.tail r.neat M.mode),
            Q.seed '' cutDisk = (T.geometry.disk i).read '' D.closedCut ∧
            T.complexity ≤ S.complexity ∧ ExchangeGeometry.MarkedReads T.geometry

theorem linkedHalfCutUpdate_of_bridge_and_interior (R : OriginalRealization U)
    (hBridge : HalfToInteriorBridgeLeaf R) (hInterior : LinkedInteriorCutUpdateLeaf R) :
    LinkedHalfCutUpdateLeaf R := by
  intro m b n X N S hLink C
  obtain ⟨M,hSide,hFlat,_,_,hFirst⟩ := hBridge m b n X N S hLink C
  refine ⟨M,hSide,hFlat,fun r hInv => ?_⟩
  obtain ⟨T,i,D,Q,hQ,hCost,hT⟩ := hFirst r hInv
  obtain ⟨M',hMode,hSite,hSecond⟩ := hInterior m b n r.tail r.neat T hT i D M.mode Q hQ
  refine ⟨T.geometry,i,D,M',hMode,hSite.trans hQ,fun r' hInv' => ?_⟩
  obtain ⟨S',hLoss,hS'⟩ := hSecond r' hInv'
  exact ⟨S',hLoss.trans_le hCost,hS'⟩

end Poincare4D.H1.Handle.I3U
