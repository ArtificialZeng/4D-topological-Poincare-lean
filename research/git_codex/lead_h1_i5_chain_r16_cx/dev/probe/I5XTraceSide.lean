import I5XCompactExcision
import I4CCompactSideH0

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem neat_frontier_subset_on_side {X Y : Set (W U)} (N : NeatFrontier U X)
    (hY : IsClosed Y) {s : Side} (hside : X ∩ sideSet U s = Y ∩ sideSet U s)
    {w : W U} (hs : w ∈ sideSet U s) (hX : w ∈ frontier X) :
    w ∈ frontier Y := by
  have hmem : w ∈ Y := (Set.ext_iff.mp hside w |>.mp ⟨(neat_isClosed N).frontier_subset hX, hs⟩).1
  by_contra h
  have hInt : w ∈ interior Y := by
    by_contra hi
    exact h ⟨subset_closure hmem, hi⟩
  have hLevel : N.ρ w = N.c := (Set.ext_iff.mp (neat_frontier_eq N) w).mp hX
  have hlevel_for {v : W U} (hv : v ∈ interior Y) (hvs : v ∈ sideSet U s) :
      N.c ≤ N.ρ v := by
    have hvx := (Set.ext_iff.mp hside v |>.mpr ⟨interior_subset hv, hvs⟩).1
    rwa [N.eq] at hvx
  cases s with
  | bottom =>
    obtain ⟨p, rfl⟩ := hs
    apply N.bottom_regular p hLevel
    apply H1Neat_isCriticalPointAt_of_isLocalMin 𝓘(ℝ,Euclidean4)
    · simp [ModelWithCorners.IsInteriorPoint]
    · filter_upwards [(isOpen_interior.preimage (bottom (U : Set P)).continuous).mem_nhds hInt] with q hq
      exact hLevel ▸ hlevel_for hq (mem_range_self q)
  | top =>
    obtain ⟨p, rfl⟩ := hs
    apply N.top_regular p hLevel
    apply H1Neat_isCriticalPointAt_of_isLocalMin 𝓘(ℝ,Euclidean4)
    · simp [ModelWithCorners.IsInteriorPoint]
    · filter_upwards [(isOpen_interior.preimage (top (U : Set P)).continuous).mem_nhds hInt] with q hq
      exact hLevel ▸ hlevel_for hq (mem_range_self q)

theorem closed_paritySection {X : Set (W U)} (hX : IsClosed X) (n : ℕ) :
    IsClosed (paritySection n X) := by
  rw [paritySection_eq_inter_sideSet]
  exact hX.inter (I4C.isClosed_sideSet_uncond (minusSide n))

theorem trade_trace_inter_parity_subset {B X : Set (W U)} {N : NeatFrontier U X}
    {mode : Mode} (n : ℕ) (M : TradeMove B X N mode) (Res : M.Result) :
    trace mode X Res.tail ∩ paritySection n X ⊆
      match mode with
      | .attach => frontier Res.tail
      | .subtract => frontier X := by
  have hside := M.inter_side_eq Res (minusSide n)
  have hS := paritySection_trade_eq (n := n) M Res
  cases mode with
  | attach =>
    rintro w ⟨hw, hp⟩
    rw [paritySection_eq_inter_sideSet] at hp
    exact neat_frontier_subset_on_side N Res.closed hside hp.2 ⟨subset_closure hp.1, hw.2⟩
  | subtract =>
    rintro w ⟨hw, hp⟩
    rw [hS, paritySection_eq_inter_sideSet] at hp
    exact neat_frontier_subset_on_side Res.neat (neat_isClosed N) hside.symm hp.2
      ⟨subset_closure hp.1, hw.2⟩

theorem disjoint_interior_paritySection (n : ℕ) (X : Set (W U)) :
    Disjoint (interiorStratum U) (paritySection n X) := by
  rw [paritySection_eq_inter_sideSet]
  apply disjoint_left.mpr
  intro w hw hv
  cases he : minusSide n with
  | top => exact hw (Or.inr (by simpa only [he, sideSet] using hv.2))
  | bottom => exact hw (Or.inl (by simpa only [he, sideSet] using hv.2))

end Poincare4D.H1.Handle.I5X
