import I3USettledSide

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

/-- A side-to-side obstruction that survives any modification within the band. -/
def BandSideObstruction (B X : Set (W U)) : Prop :=
  ∀ Y, Y \ B = X \ B → ¬ SideRepresentatives Y

theorem equal_off_band_of_equal_off_window {T : Type*} {X Y B O : Set T}
    (h : Y \ O = X \ O) (hOB : O ⊆ B) : Y \ B = X \ B := by
  ext x
  constructor
  · rintro ⟨hx,hxB⟩
    exact ⟨(h ▸ (show x ∈ Y \ O from ⟨hx,fun ho => hxB (hOB ho)⟩)).1,hxB⟩
  · rintro ⟨hx,hxB⟩
    exact ⟨(h.symm ▸ (show x ∈ X \ O from ⟨hx,fun ho => hxB (hOB ho)⟩)).1,hxB⟩

/-- A complexity-one test for the frozen interior cut leaf. -/
theorem interior_cut_update_conflicts_with_band_obstruction (R : OriginalRealization U)
    (m b n : ℕ) {X : Set (W U)} {N : NeatFrontier U X}
    (S : ExchangeState (H1.band R m b) n N) (hOne : S.complexity = 1)
    (i : Fin S.geometry.presentation.count) (C : InteriorCutCircle N (S.geometry.disk i).read)
    (mode : Mode) (Q : InteriorDiskRequest (H1.band R m b) X N mode)
    (hQ : Q.seed '' cutDisk = (S.geometry.disk i).read '' C.closedCut)
    (hOb : BandSideObstruction (H1.band R m b) X) : ¬ InteriorCutUpdateLeaf R := by
  intro h
  obtain ⟨M,_,_,hM⟩ := h m b n X N S i C mode Q hQ
  obtain ⟨r⟩ := M.result_nonempty
  obtain ⟨T,hT⟩ := hM r (M.invUpTo_two R m b n r S.inv)
  exact hOb r.tail (equal_off_band_of_equal_off_window r.outside M.band_in)
    (settled_exchange_supplies_side_representatives (strictly_smaller_than_one_is_settled S T hOne hT))

/-- The same test applies to both moves of the frozen half cut leaf. -/
theorem half_cut_update_conflicts_with_band_obstruction (R : OriginalRealization U)
    (m b n : ℕ) {X : Set (W U)} {N : NeatFrontier U X}
    (S : ExchangeState (H1.band R m b) n N) (hOne : S.complexity = 1)
    (C : BoundaryCut S.geometry) (hOb : BandSideObstruction (H1.band R m b) X) :
    ¬ HalfCutUpdateLeaf R := by
  intro h
  obtain ⟨M,_,_,hM⟩ := h m b n X N S C
  obtain ⟨r⟩ := M.result_nonempty
  have hi := M.invUpTo_two R m b n r S.inv
  obtain ⟨E,j,D,K,_,_,hK⟩ := hM r hi
  obtain ⟨r'⟩ := K.result_nonempty
  obtain ⟨T,hT⟩ := hK r' (K.invUpTo_two R m b n r' hi)
  have he : r'.tail \ H1.band R m b = X \ H1.band R m b :=
    (equal_off_band_of_equal_off_window r'.outside K.band_in).trans
      (equal_off_band_of_equal_off_window r.outside M.band_in)
  exact hOb r'.tail he
    (settled_exchange_supplies_side_representatives (strictly_smaller_than_one_is_settled S T hOne hT))

end Poincare4D.H1.Handle.I3U
