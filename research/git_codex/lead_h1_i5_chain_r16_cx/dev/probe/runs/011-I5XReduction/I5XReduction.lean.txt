import I5XEndControl

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

theorem inv5_of_zero_cost {B X : Set (W U)} {N : NeatFrontier U X}
    (D : DiskFamily B X N) (hz : D.cost = 0) : Inv5 X := by
  have hcount : D.count = 0 := by
    unfold DiskFamily.cost at hz
    omega
  intro x
  have hempty : (⋃ i, boundaryLoops (D.disk i).boundary x) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro g hg
    obtain ⟨i, _⟩ := mem_iUnion.mp hg
    have hi := i.isLt
    omega
  have hgen := D.generates x
  rw [hempty, Subgroup.normalClosure_empty] at hgen
  apply _root_.subsingleton_of_forall_eq (1 : FundamentalGroup (frontier X) x)
  intro g
  apply Subgroup.mem_bot.mp
  rw [hgen]
  exact Subgroup.mem_top g

private theorem invUpTo5_of_invUpTo4_of_inv5 {n : ℕ} {X : Set (W U)}
    (h : InvUpTo 4 n X) (h5 : Inv5 X) : InvUpTo 5 n X :=
  ⟨fun _ => h.1 (by decide), fun _ => h.2.1 (by decide),
    fun _ => h.2.2.1 (by decide), fun _ => h.2.2.2.1 (by decide), fun _ => h5⟩

private theorem stepW_empty {B X : Set (W U)} (N : NeatFrontier U X)
    (Q : (Y : Set (W U)) → NeatFrontier U Y → Prop)
    (h : ∀ N' : NeatFrontier U X, Q X N') : stepW i5Allowed B X N Q := by
  refine ⟨.attach, 0, Fin.elim0, (fun i => Fin.elim0 i), ?_, ∅, isOpen_empty, (fun i => Fin.elim0 i),
    empty_subset _, ?_⟩
  · intro i
    exact Fin.elim0 i
  · intro Res
    have heq : Res.tail = X := by simpa using Res.outside
    have hcast (Y : Set (W U)) (NY : NeatFrontier U Y) (hY : Y = X) : Q Y NY := by
      subst Y
      exact h NY
    exact hcast _ Res.neat heq

private theorem iter_goal (L n : ℕ) {B X : Set (W U)} (N : NeatFrontier U X)
    (h : InvUpTo 5 n X) :
    iterProg (stepW i5Allowed) L B X N (fun Y _ => InvUpTo 5 n Y) := by
  induction L generalizing N with
  | zero => exact h
  | succ L ih =>
    exact stepW_empty N _ (fun N' => ih N')

private theorem move_stepW {B X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    (M : TradeMove B X N mode) (Q : (Y : Set (W U)) → NeatFrontier U Y → Prop)
    (h : ∀ Res : M.Result, Q Res.tail Res.neat) : stepW i5Allowed B X N Q := by
  refine ⟨mode, 1, M.sites, (fun _ => ⟨rfl, rfl⟩), ?_, M.support,
    M.open_support, (fun _ => M.contains_core), fun _ hx => (M.within hx).1, h⟩
  intro i j hij
  exact (hij (Subsingleton.elim i j)).elim

/-- A fixed natural budget works uniformly under all choices of intermediate results. -/
theorem i5Program_of_rankedTrade
    (hRank : rankedTradeTarget U) (hFrontierPi1 : frontierTradePi1Target U)
    (hTailPi1 : tailTradePi1Target U) (h123 : inv123TradeTarget U)
    (h4 : inv4TradeTarget U) (n : ℕ) {B : Set (W U)}
    (hB : IsOpen B) (hc : IsCompact (closure B)) :
    ∀ (L : ℕ) (X : Set (W U)) (N : NeatFrontier U X) (D : DiskFamily B X N),
      D.cost ≤ L → InvUpTo 4 n X →
      iterProg (stepW i5Allowed) L B X N (fun Y _ => InvUpTo 5 n Y) := by
  intro L
  induction L with
  | zero =>
    intro X N D hcost hInv
    exact invUpTo5_of_invUpTo4_of_inv5 hInv (inv5_of_zero_cost D (Nat.eq_zero_of_le_zero hcost))
  | succ L ih =>
    intro X N D hcost hInv
    by_cases hz : D.cost = 0
    · exact iter_goal (L+1) n N (invUpTo5_of_invUpTo4_of_inv5 hInv (inv5_of_zero_cost D hz))
    · obtain ⟨mode, M, hnew⟩ := hRank B X hB N D (Nat.pos_of_ne_zero hz)
      apply move_stepW M
      intro Res
      obtain ⟨D', hlt⟩ := hnew Res (hFrontierPi1 B X N mode M Res)
      obtain ⟨h1', h2', h3'⟩ := h123 n B X hc N mode M Res (hTailPi1 B X N mode M Res) hInv
      have h4' := h4 n B X N mode M Res (hInv.2.2.2.1 (by decide))
      refine ih Res.tail Res.neat D' (by omega) ⟨fun _ => h1', fun _ => h2',
        fun _ => h3', fun _ => h4', ?_⟩
      intro h
      omega

/-- Conditional reduction to the finite-generator, disk, and trade leaves. -/
theorem i5GeometryW_of_leaves (R : OriginalRealization U)
    (hFG : compactFrontierFGTarget U) (hLoops : interiorLoopFamilyTarget U)
    (hDisks : initialDiskFamilyTarget U) (hRank : rankedTradeTarget U)
    (hFrontierPi1 : frontierTradePi1Target U) (hTailPi1 : tailTradePi1Target U)
    (h123 : inv123TradeTarget U) (h4 : inv4TradeTarget U) : i5GeometryW R := by
  refine ⟨1, ?_⟩
  intro m n _ X N hX hInv hdeep h htail
  have hc := H1I2.frontier_compact_of_upper_tail R h htail
  obtain ⟨G, hG⟩ := hLoops X N hc (hFG X N hc)
  obtain ⟨b, hb, F, hF⟩ := ambientContractionsTarget_holds R m h X hX hdeep G
  have hB := isOpen_band R m b
  obtain ⟨D, _⟩ := hDisks (band R m b) X hB N G hG (fun i => ⟨F i, hF i⟩)
  exact ⟨b, hb, D.cost, i5Program_of_rankedTrade hRank hFrontierPi1 hTailPi1 h123 h4 n hB
    (isCompact_closure_band R m b) D.cost X N D le_rfl hInv⟩

end Poincare4D.H1.Handle.I5X
