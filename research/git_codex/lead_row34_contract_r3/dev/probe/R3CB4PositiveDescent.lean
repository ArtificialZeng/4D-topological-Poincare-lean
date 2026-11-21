import R3CB4InitialCrossings
import R3CB4B5Pipeline

noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.Row34R3
open Thm51Rows34 PlacementContractR3
open Thm51Rows34.R2 (RootChartsCompatible)
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

theorem lemma31MovesTarget_of_weakStep (hstep : B4WeakWhitneyStepTarget) :
    lemma31MovesTarget :=
  lemma31MovesTarget_of_descent b4InitialConfigurationTarget_holds hstep

/-- A Casson move which only adds self-incidences preserves a positive
normal-crossing count on each core, with the original parameters retained. -/
theorem B4Configuration.positive_crossings_of_preserved_self_incidence
    {Q : LevelTree} {E : Row3Geometry Q} (S S' : B4Configuration E)
    (hS : ∀ a, 0 < (S.crossings a).count)
    (hretain : ∀ a x y, S.core a x = S.core a y → S'.core a x = S'.core a y) :
    ∀ a, 0 < (S'.crossings a).count := by
  intro a
  let i : Fin (S.crossings a).count := ⟨0,hS a⟩
  obtain ⟨j,_⟩ := ((S'.crossings a).complete _ _ ((S.crossings a).distinct i)).mp
    (hretain a _ _ ((S.crossings a).transverse i).incidence)
  exact Nat.zero_lt_of_lt j.isLt

/-- The version of descent preserving positivity needed by the literal B5
crossing tree. The stronger step is pointwise in the chosen Row 3 geometry.
It uses the self-incidence retention of the geometric moves. -/
theorem positive_movedCores_of_births {Q : LevelTree} (hQ : LowNonterminal Q 2)
    {R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)} {E : Row3Geometry Q}
    (hc : ∀ a, Nonempty (NormalCrossings (E.core_immersion a))) (A : Row3AlgebraicDualOutput R E)
    (step : ∀ (S : B4Configuration E), S.HasExcessPair →
      ∃ S' : B4Configuration E, S'.weight < S.weight ∧
        (∀ a, Nonempty (SupportedCoreHomotopy (S.core a) (S'.core a))) ∧
        ∀ a x y, S.core a x = S.core a y → S'.core a x = S'.core a y) :
    ∃ M : MovedCores E, ∀ a, 0 < (M.crossings a).count := by
  classical
  let Reach (n : ℕ) := ∃ S : B4Configuration E, S.weight = n ∧
    (∀ a, Nonempty (SupportedCoreHomotopy (E.core a) (S.core a))) ∧
    (∀ a, 0 < (S.crossings a).count)
  have hseed : ∃ n, Reach n := by
    let cross (a : PortIndex Q 1) := (hc a).some
    let S := B4Configuration.original A cross
    refine ⟨S.weight,S,rfl,fun a => ⟨SupportedCoreHomotopy.stationary (E.core a)⟩,fun a => ?_⟩
    exact originalCore_crossing_count_positive hQ E a (cross a)
  obtain ⟨S,hn,htrack,hpos⟩ := Nat.find_spec hseed
  have hno : ¬ S.HasExcessPair := by
    intro hp
    obtain ⟨S',hweight,hmove,hretain⟩ := step S hp
    have hreach : Reach S'.weight :=
      ⟨S',rfl,fun a => ⟨(htrack a).some.trans (hmove a).some⟩,
        S.positive_crossings_of_preserved_self_incidence S' hpos hretain⟩
    exact (not_lt_of_ge (Nat.find_min' hseed hreach)) (hn ▸ hweight)
  exact ⟨S.toMovedCores hno (fun a => (htrack a).some),hpos⟩

abbrev b4PinnedUnary := pinnedTower SmoothStageLead.unaryTree 2 (unary_low 2)

def b4PinnedUnaryPort : PortIndex SmoothStageLead.unaryTree 1 := ⟨(0 : Fin 1),(0 : Fin 1)⟩

theorem b4PinnedUnary_has_port :
    BlockPin b4PinnedUnary ∧ Nonempty (PortIndex SmoothStageLead.unaryTree 1) :=
  ⟨pinnedTower_pin _ _ _,⟨b4PinnedUnaryPort⟩⟩

/-- The actual unary extended core contains both occupied axis disks at its
positive child kink. It provides a nonempty test of the original-image
geometry even before the A9 immersion is supplied. -/
theorem b4PinnedUnary_crossing :
    let Q := SmoothStageLead.unaryTree
    let a := b4PinnedUnaryPort
    let k : Fin (FiniteBranchingPlumbingTower.childCount Q 1 a) := (0 : Fin 1)
    (∀ b, range (initialKinkDisk Q a k b) ⊆ extendedCoreSet Q a) ∧
      range (initialKinkDisk Q a k false) ∩ range (initialKinkDisk Q a k true) =
        {initialKinkDisk Q a k false kinkDiskZero} := by
  dsimp only
  refine ⟨fun b => initialKinkDisk_subset_extendedCore _ _ _ b,?_⟩
  apply Subset.antisymm
  · rintro x ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    have hz := ((initialKinkDisk_cross _ _ _ u v).mp (hu.trans hv.symm)).1
    simpa only [mem_singleton_iff,hz] using hu.symm
  · rintro _ rfl
    exact ⟨mem_range_self _,⟨kinkDiskZero,
      ((initialKinkDisk_cross _ _ _ kinkDiskZero kinkDiskZero).mpr ⟨rfl,rfl⟩).symm⟩⟩

/-- On the actual pinned unary input, the named A9 Whitney family on the
proved R2 output and a birth-only weak step suffice for both the positive
moved cores and the literal B4b conclusion. -/
theorem b4PinnedUnary_negligible_of_births
    (E : Row3Geometry SmoothStageLead.unaryTree)
    (hc : ∀ a, Nonempty (NormalCrossings (E.core_immersion a)))
    (W : Row3WhitneyDual (suppliedRow3Output SmoothStageLead.unaryTree (unary_low 2)) E)
    (step : ∀ (S : B4Configuration E), S.HasExcessPair →
      ∃ S' : B4Configuration E, S'.weight < S.weight ∧
        (∀ a, Nonempty (SupportedCoreHomotopy (S.core a) (S'.core a))) ∧
        ∀ a x y, S.core a x = S.core a y → S'.core a x = S'.core a y) :
    ∃ M : MovedCores E, M.Negligible ∧ ∀ a, 0 < (M.crossings a).count := by
  obtain ⟨M,hpos⟩ := positive_movedCores_of_births (unary_low 2) hc W.toOutput step
  exact ⟨M,geometricDualNegligibleTarget_holds _ (unary_low 2) E M,hpos⟩

end Poincare4D.Row34R3
