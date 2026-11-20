import I5XRelativeH2
import I5XClearContours
import I4CSubExcision

/-! Apply accepted I4 collar excision at the actual compact frontiers of the I5 program. -/

noncomputable section
set_option autoImplicit false

open Set Function Topology TopologicalSpace CategoryTheory
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

theorem paritySection_eq_inter_sideSet (n : ℕ) (X : Set (W U)) :
    paritySection n X = X ∩ sideSet U (minusSide n) := by
  unfold paritySection minusSide
  split <;> rfl

theorem compact_frontier_after_trade {B X : Set (W U)} {N : NeatFrontier U X}
    {mode : Mode} (M : TradeMove B X N mode) (Res : M.Result)
    (hB : IsCompact (closure B)) (hX : IsCompact (frontier X)) :
    IsCompact (frontier Res.tail) := by
  apply (hX.union hB).of_isClosed_subset isClosed_frontier
  intro w hw
  by_cases h : w ∈ closure B
  · exact Or.inr h
  · have hO : w ∉ closure M.support := fun hz =>
      h (closure_mono (M.within.trans inter_subset_left) hz)
    exact Or.inl ((M.frontier_eq_off_closure Res hO).mpr hw)

theorem tradeExcision_of_compact_frontiers (n : ℕ) {B X : Set (W U)}
    {N : NeatFrontier U X} {mode : Mode} (M : TradeMove B X N mode) (Res : M.Result)
    (hX : IsCompact (frontier X)) (hY : IsCompact (frontier Res.tail)) :
    let S := paritySection n X
    let T := trace mode X Res.tail
    match mode with
    | .attach => Nonempty (relH 2 X (frontier X ∪ S) ≅ relH 2 Res.tail (T ∪ S))
    | .subtract => Nonempty (relH 2 Res.tail (frontier Res.tail ∪ S) ≅ relH 2 X (T ∪ S)) := by
  cases mode with
  | attach =>
    have hmap := I4C.i4SubtractionExcision_holds n 2 Res.tail X Res.neat N Res.nested hX
    let e := LinearEquiv.ofBijective _ hmap
    have heq := paritySection_trade_eq (n := n) M Res
    dsimp [trace]
    rw [heq]
    -- The source uses the same parity section by `heq`.
    have hbase : I4C.minusBoundary n X =
        {x : X | x.val ∈ frontier X ∪ paritySection n Res.tail} := by
      rw [← heq, paritySection_eq_inter_sideSet]
      rfl
    have htrace : I4C.traceMinus n Res.tail X =
        {y : Res.tail | y.val ∈ (Res.tail \ interior X) ∪ paritySection n Res.tail} := by
      rw [paritySection_eq_inter_sideSet]
      rfl
    exact ⟨(eqToIso (congrArg (integralRelativeHomology 2) hbase)).symm ≪≫
      e.toModuleIso ≪≫ eqToIso (congrArg (integralRelativeHomology 2) htrace)⟩
  | subtract =>
    have hmap := I4C.i4SubtractionExcision_holds n 2 X Res.tail N Res.neat Res.nested hY
    let e := LinearEquiv.ofBijective _ hmap
    have heq := paritySection_trade_eq (n := n) M Res
    dsimp [trace]
    have hbase : I4C.minusBoundary n Res.tail =
        {x : Res.tail | x.val ∈ frontier Res.tail ∪ paritySection n X} := by
      rw [heq, paritySection_eq_inter_sideSet]
      rfl
    have htrace : I4C.traceMinus n X Res.tail =
        {y : X | y.val ∈ (X \ interior Res.tail) ∪ paritySection n X} := by
      rw [paritySection_eq_inter_sideSet]
      rfl
    exact ⟨(eqToIso (congrArg (integralRelativeHomology 2) hbase)).symm ≪≫
      e.toModuleIso ≪≫ eqToIso (congrArg (integralRelativeHomology 2) htrace)⟩

end Poincare4D.H1.Handle.I5X
