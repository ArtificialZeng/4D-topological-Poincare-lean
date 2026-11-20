import I5XDiskSites

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff BigOperators

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem inv5_of_frontierTrade_kills {B X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    (M : TradeMove B X N mode) (Res : M.Result) (hπ : frontierTradePi1 M Res)
    (hgen : ∀ x, Subgroup.normalClosure
      (boundaryLoops (diskBoundary M.core.core M.core.smooth.continuous M.core.attaching) x) = ⊤) :
    Inv5 Res.tail := by
  obtain ⟨hX, hY, hin, hout, hker⟩ := hπ
  intro y
  let T := trace mode X Res.tail
  let ty := inc (frontier Res.tail) T hY y
  obtain ⟨x, ⟨p⟩⟩ := hin.1 ty
  have ht : Subsingleton (FundamentalGroup T (inc (frontier X) T hX x)) := by
    apply _root_.subsingleton_of_forall_eq 1
    intro z
    obtain ⟨q, rfl⟩ := hin.2.2 x z
    have hq : q ∈ (FundamentalGroup.map (inc (frontier X) T hX) x).ker := by
      rw [hker, hgen]
      exact Subgroup.mem_top q
    exact hq
  let := ht
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath p
  let : Subsingleton (FundamentalGroup T ty) := e.symm.injective.subsingleton
  exact (hout.2.2 y).injective.subsingleton

private theorem diskFamily_empty_of_inv5 {B X : Set (W U)} (N : NeatFrontier U X)
    (h : Inv5 X) : ∃ D : DiskFamily B X N, D.cost = 0 := by
  let D : DiskFamily B X N := {
    count := 0
    disk := Fin.elim0
    disjoint := fun i => Fin.elim0 i
    generates := by
      intro x
      ext g
      let := h x
      have hg : g = 1 := Subsingleton.elim _ _
      simp [hg] }
  exact ⟨D, by simp [DiskFamily.cost, D]⟩

private theorem count_eq_one_of_cost_eq_one {B X : Set (W U)} {N : NeatFrontier U X}
    (D : DiskFamily B X N) (hcost : D.cost = 1) : D.count = 1 := by
  unfold DiskFamily.cost at hcost
  by_contra hne
  have hzero : D.count = 0 := by omega
  let : IsEmpty (Fin D.count) := ⟨fun i => by have hi := i.isLt; omega⟩
  have hsum : (∑ j, Nat.card (ConnectedComponents (innerLevel N (D.disk j).core))) = 0 :=
    Finset.sum_eq_zero (fun i _ => isEmptyElim i)
  omega

theorem rankedTrade_of_cost_eq_one {B X : Set (W U)} (hB : IsOpen B) {N : NeatFrontier U X}
    (D : DiskFamily B X N) (hcost : D.cost = 1) :
    ∃ mode, ∃ M : TradeMove B X N mode, ∀ Res : M.Result, frontierTradePi1 M Res →
      ∃ D' : DiskFamily B Res.tail Res.neat, D'.cost < D.cost := by
  have hcount := count_eq_one_of_cost_eq_one D hcost
  let i : Fin D.count := ⟨0, by omega⟩
  have hterm : Nat.card (ConnectedComponents (innerLevel N (D.disk i).core)) ≤
      ∑ j, Nat.card (ConnectedComponents (innerLevel N (D.disk j).core)) :=
    Finset.single_le_sum (f := fun j : Fin D.count =>
      Nat.card (ConnectedComponents (innerLevel N (D.disk j).core)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hno : innerLevel N (D.disk i).core = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    let := (D.disk i).finitely_many
    let : Nonempty (ConnectedComponents (innerLevel N (D.disk i).core)) :=
      ⟨ConnectedComponents.mk ⟨z, hz⟩⟩
    have hp : 0 < Nat.card (ConnectedComponents (innerLevel N (D.disk i).core)) := Nat.card_pos
    unfold DiskFamily.cost at hcost
    omega
  obtain ⟨mode, M, hM⟩ := exists_tradeMove_of_uncut_disk hB (D.disk i) hno
  refine ⟨mode, M, fun Res hπ => ?_⟩
  have hb : diskBoundary M.core.core M.core.smooth.continuous M.core.attaching =
      (D.disk i).boundary := by
    apply ContinuousMap.ext
    intro z
    exact Subtype.ext (congrFun hM (z : Disk 2))
  have hgen (x : frontier X) : Subgroup.normalClosure
      (boundaryLoops (D.disk i).boundary x) = ⊤ := by
    have he : (⋃ j, boundaryLoops (D.disk j).boundary x) = boundaryLoops (D.disk i).boundary x := by
      ext q
      constructor
      · intro hq
        obtain ⟨j, hj⟩ := mem_iUnion.mp hq
        have hji : j = i := by
          apply Fin.ext
          have hjlt := j.isLt
          change j.val = 0
          omega
        simpa only [hji] using hj
      · intro hq
        exact mem_iUnion.mpr ⟨i, hq⟩
    rw [← he]
    exact D.generates x
  obtain ⟨D', hz⟩ := diskFamily_empty_of_inv5 Res.neat
    (inv5_of_frontierTrade_kills M Res hπ (fun x => by rw [hb]; exact hgen x))
  exact ⟨D', by rw [hz, hcost]; decide⟩

variable (U) in
/-- Remaining trade configurations after proving the complete cost-one result. -/
def rankedTradeCostAtLeastTwoTarget : Prop :=
  ∀ (B X : Set (W U)) (_ : IsOpen B) (N : NeatFrontier U X)
    (D : DiskFamily B X N), 2 ≤ D.cost →
    ∃ mode, ∃ M : TradeMove B X N mode, ∀ Res : M.Result,
      frontierTradePi1 M Res →
        ∃ D' : DiskFamily B Res.tail Res.neat, D'.cost < D.cost

theorem rankedTradeTarget_of_costAtLeastTwo
    (h : rankedTradeCostAtLeastTwoTarget U) : rankedTradeTarget U := by
  intro B X hB N D hpos
  by_cases hc : D.cost = 1
  · exact rankedTrade_of_cost_eq_one hB D hc
  · exact h B X hB N D (by omega)

end Poincare4D.H1.Handle.I5X
