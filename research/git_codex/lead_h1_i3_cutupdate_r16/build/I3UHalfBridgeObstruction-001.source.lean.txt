import I3UArcSideObstructions
import I3UHalfTraceRetraction
import I3UHalfUpdate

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

/-- The attached arc preserves an old obstruction on its side and produces
a new obstruction on the opposite side, for every result of the move. -/
theorem half_attach_has_two_side_obstructions {B X : Set (W U)}
    {N : NeatFrontier U X} [PathConnectedSpace X] {Z : Type} [TopologicalSpace Z]
    (M : HalfExchange B N) (r : M.Result) (hm : M.mode = .attach)
    (A : HalfArcAttachment X M.site.disk .bottom)
    (D : SideLoopDetector X .bottom Z) (q : SidePart .top X) :
    (¬ SideHasRepresentatives r.tail .bottom) ∧ (¬ SideHasRepresentatives r.tail .top) := by
  have hX := neat_isClosed N
  have hA : IsClosed M.site.disk := by
    have h : range (Subtype.val ∘ A.chart : unitInterval → W U) = M.site.disk := by
      ext x
      constructor
      · rintro ⟨t,rfl⟩
        exact (A.chart t).property
      · intro hx
        refine ⟨A.chart.symm ⟨x,hx⟩,?_⟩
        change (A.chart (A.chart.symm ⟨x,hx⟩)).val = x
        rw [A.chart.apply_symm_apply]
    rw [← h]
    exact (isCompact_range (continuous_subtype_val.comp A.chart.continuous)).isClosed
  obtain ⟨F,hFix,hSide⟩ := half_attach_retracts_to_core_union M r hm
  have hXY : X ⊆ r.tail := by simpa only [hm,Nested] using r.nested
  have hAY : M.site.disk ⊆ r.tail := by
    have hd := r.core_done (0 : Fin 1)
    have hInt : M.site.disk ⊆ interior r.tail := by simpa only [hm,CoreDone] using hd
    exact hInt.trans interior_subset
  let h : X ∪ M.site.disk ⊆ r.tail := union_subset hXY hAY
  have hF (x : (X ∪ M.site.disk : Set (W U))) : F (inc _ _ h x) = x :=
    Subtype.ext (hFix (inc _ _ h x) x.property)
  obtain ⟨db⟩ := old_side_detector_on_arc_union D hX hA A.side
  obtain ⟨dt⟩ := new_opposite_side_detector_on_arc_union (by decide : Side.bottom ≠ Side.top)
    A hX hA q (D.loop.map D.map.continuous) D.essential
  exact ⟨(db.alongRetraction h F hF (hSide .bottom)).obstructs,
    (dt.alongRetraction h F hF (hSide .top)).obstructs⟩

/-- Refutation criterion for the frozen half bridge. One old contour is
insufficient for its linked intermediate state after a bottom attachment. -/
theorem half_bridge_conflicts_with_opposite_side_obstruction (R : OriginalRealization U)
    (m b n : ℕ) {X : Set (W U)} {N : NeatFrontier U X} [PathConnectedSpace X]
    {Z : Type} [TopologicalSpace Z]
    (S : ExchangeState (H1.band R m b) n N) (hLink : ExchangeGeometry.MarkedReads S.geometry)
    (hOne : S.complexity = 1) (C : BoundaryCut S.geometry)
    (hBot : (S.geometry.presentation.mark C.i).side = .bottom)
    (hOut : ∀ t ∈ Ioo C.a C.d, (S.geometry.boundary C.i).upper t ∉ X)
    (D : SideLoopDetector X .bottom Z) (q : SidePart .top X) :
    ¬ HalfToInteriorBridgeLeaf R := by
  intro h
  obtain ⟨M,hSide,hDisk,_,_,hNext⟩ := h m b n X N S hLink C
  obtain ⟨hm,⟨A⟩⟩ := outward_half_cut_has_attached_arc C hOut M hSide hDisk
  obtain ⟨r⟩ := M.result_nonempty
  have A' : HalfArcAttachment X M.site.disk .bottom := hSide.trans hBot ▸ A
  have hBoth := half_attach_has_two_side_obstructions M r hm A' D q
  obtain ⟨T,_,_,_,_,hCost,hT⟩ := hNext r (M.invUpTo_two R m b n r S.inv)
  have hTwo := two_side_obstructions_require_two_contours T hT hBoth.1 hBoth.2
  omega

end Poincare4D.H1.Handle.I3U
