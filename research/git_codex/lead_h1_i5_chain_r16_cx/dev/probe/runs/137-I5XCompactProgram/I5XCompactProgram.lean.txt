import I5XAssembly
import I5XTraceLowHomology
import I5XRelativeTriple
import I5XPairedContour
import I5XTwoDiskAdjunction
import I5XMarkedDisks

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace CategoryTheory
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem subsingleton_of_iso {M N : ModuleCat ℤ} (e : M ≅ N)
    (h : Subsingleton M) : Subsingleton N := by
  let := h
  have hi : Injective e.inv := by
    intro x y hxy
    have he := congrArg (fun x : M => e.hom x) hxy
    simpa using he
  exact hi.subsingleton

/-- Assembly of the two modes for the exact parity-dependent `Inv4`. -/
theorem inv4Trade_of_compact_frontiers (n : ℕ) {B X : Set (W U)} {N : NeatFrontier U X}
    {mode : Mode} (M : TradeMove B X N mode) (Res : M.Result)
    (hX : IsCompact (frontier X)) (hY : IsCompact (frontier Res.tail))
    (hOld : Inv4 n X) : Inv4 n Res.tail := by
  let Y := Res.tail
  let T := trace mode X Y
  let S := paritySection n X
  have hS : paritySection n Y = S := (paritySection_trade_eq M Res).symm
  have hS₀ : S ⊆ X := inter_subset_left
  have hS₁ : S ⊆ Y := by
    rw [← hS]
    exact inter_subset_left
  have h₀ : Subsingleton (relH 2 X (frontier X ∪ S)) := hOld
  have hnecc (h : Subsingleton (relH 2 Y (frontier Y ∪ S))) : Inv4 n Y := by
    change Subsingleton (relH 2 Y (frontier Y ∪ paritySection n Y))
    rwa [hS]
  cases mode with
  | attach =>
    have hT : T ⊆ Y := sdiff_subset
    have hFY : frontier Y ⊆ T :=
      subset_union_left.trans Res.retract_cocore.1
    obtain ⟨e⟩ := tradeExcision_of_compact_frontiers n M Res hX hY
    exact hnecc ((relativeTripleVanishingTarget_holds (frontier Y ∪ S) (T ∪ S) Y
      (union_subset_union hFY Subset.rfl) (union_subset hT hS₁)).1
      (tradeTraceLowHomologyTarget_holds n B X N .attach M Res) (subsingleton_of_iso e h₀))
  | subtract =>
    have hT : T ⊆ X := sdiff_subset
    have hFX : frontier X ⊆ T :=
      subset_union_left.trans Res.retract_core.1
    obtain ⟨e⟩ := tradeExcision_of_compact_frontiers n M Res hX hY
    have h₁ := (relativeTripleVanishingTarget_holds (frontier X ∪ S) (T ∪ S) X
      (union_subset_union hFX Subset.rfl) (union_subset hT hS₀)).2
      h₀ (tradeTraceLowHomologyTarget_holds n B X N .subtract M Res)
    exact hnecc (subsingleton_of_iso e.symm h₁)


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
theorem i5Program_of_compact_frontier
    (hRank : rankedTradeTarget U) (hFrontierPi1 : frontierTradePi1Target U)
    (hTailPi1 : tailTradePi1Target U) (h123 : inv123TradeTarget U)
    (n : ℕ) {B : Set (W U)}
    (hB : IsOpen B) (hc : IsCompact (closure B)) :
    ∀ (L : ℕ) (X : Set (W U)) (N : NeatFrontier U X) (D : DiskFamily B X N),
      IsCompact (frontier X) → D.cost ≤ L → InvUpTo 4 n X →
      iterProg (stepW i5Allowed) L B X N (fun Y _ => InvUpTo 5 n Y) := by
  intro L
  induction L with
  | zero =>
    intro X N D hcompact hcost hInv
    exact invUpTo5_of_invUpTo4_of_inv5 hInv (inv5_of_zero_cost D (Nat.eq_zero_of_le_zero hcost))
  | succ L ih =>
    intro X N D hcompact hcost hInv
    by_cases hz : D.cost = 0
    · exact iter_goal (L+1) n N (invUpTo5_of_invUpTo4_of_inv5 hInv (inv5_of_zero_cost D hz))
    · obtain ⟨mode, M, hnew⟩ := hRank B X hB N D (Nat.pos_of_ne_zero hz)
      apply move_stepW M
      intro Res
      obtain ⟨D', hlt⟩ := hnew Res (hFrontierPi1 B X N mode M Res)
      obtain ⟨h1', h2', h3'⟩ := h123 n B X hc N mode M Res (hTailPi1 B X N mode M Res) hInv
      have hcompact' := compact_frontier_after_trade M Res hc hcompact
      have h4' := inv4Trade_of_compact_frontiers n M Res hcompact hcompact' (hInv.2.2.2.1 (by decide))
      refine ih Res.tail Res.neat D' hcompact' (by omega) ⟨fun _ => h1', fun _ => h2',
        fun _ => h3', fun _ => h4', ?_⟩
      intro h
      omega

/-- The original target on the actual compact bands. Only the disk supply and innermost
smooth planar subdisk remain. -/
theorem i5GeometryW_of_initial_disks_and_innermost_subdisk (R : OriginalRealization U)
    (hDisks : interiorInitialDiskFamilyTarget U) (hSubdisk : I5C.InnermostSubdiskLeaf U) :
    i5GeometryW R := by
  refine ⟨1, ?_⟩
  intro m n _ X N hX hInv hdeep h htail
  have hc := H1I2.frontier_compact_of_upper_tail R h htail
  obtain ⟨b, hb, D⟩ := actual_disk_family_of_initial R hDisks m h X N hX hdeep htail
  obtain ⟨D⟩ := D
  exact ⟨b, hb, D.cost, i5Program_of_compact_frontier
    (rankedTradeTarget_of_paired_subdisk hSubdisk)
    (frontierTradePi1Target_of_diskAdjunctions twoDiskAdjunctionTarget_holds threeDiskAdjunctionTarget_holds)
    (tailTradePi1Target_of_diskAdjunctions twoDiskAdjunctionTarget_holds threeDiskAdjunctionTarget_holds)
    inv123TradeTarget_holds n (isOpen_band R m b) (isCompact_closure_band R m b)
    D.cost X N D hc le_rfl hInv⟩

theorem i5GeometryW_of_marked_continuation_leaves (R : OriginalRealization U)
    (hMarks : markedFrontierEmbeddedCirclesLeaf U)
    (hFill : I5C.SmoothEmbeddedDisksLeaf U) (hReg : I5C.DisjointInteriorTransversalityLeaf U)
    (hSubdisk : I5C.InnermostSubdiskLeaf U) : i5GeometryW R :=
  i5GeometryW_of_initial_disks_and_innermost_subdisk R
    (interiorInitialDiskFamilyTarget_of_marked_circles hMarks hFill hReg) hSubdisk

end Poincare4D.H1.Handle.I5X
