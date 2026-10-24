import CollarSurjectivity
import LowSpinePi1Raw

/-! Milestone producer for CL-ACTUAL-LOW-SPINE-COMPLEMENT-PI1 (Freedman 1982 Lemma 4.1).

PROVED here, with no premise:
- the nonemptiness checkpoint `lowSpineNonemptyTarget` (`lowSpineNonemptyTarget_holds`);
- the SURJECTIVITY checkpoint `lowSpineSurjectivityTarget` at EVERY basepoint (`lowSpineSurjectivityTarget_holds`).
  The proof:
  - the root-collar reduction (`LowSpineCollar`);
  - the block-local path pushoff off the kinky core in flat convex chart pieces (`BlockFlatPieces`, `PathPushoff`);
  - relative openness of child pieces in the collar-free part (`CollarSurjectivity`).

Also proved: the injectivity checkpoint and the main target conditional ONLY on `CollarInjObligation`.

NOT proved: `CollarInjObligation` (general position of null-homotopy disks against the depth-1 cores), hence NOT the
injectivity checkpoint and NOT the main target `lowSpineComplementPi1Target`. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualLowSpinePi1Proof
open Set Topology Function
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex)
open ThreeStageMeridian
open ActualLowSpinePi1Next

/-- **Fully supplied checkpoint.** -/
theorem lowSpineNonemptyTarget_holds : lowSpineNonemptyTarget := fun T hT => lowSpine_nonempty T hT

/-- Injectivity at every basepoint, conditional ONLY on the collar-free injectivity obligation. -/
theorem injectivity_of_collarObligation
    (h : ∀ T : LevelTree, CoreCassonTarget.NoTerminalVertices T → CollarInjObligation T) :
    lowSpineInjectivityTarget := fun T hT y => injective_of_collar T (h T hT) y

/-- The main target, conditional ONLY on the collar-free INJECTIVITY obligation (surjectivity is supplied). -/
theorem main_of_injObligation
    (hi : ∀ T : LevelTree, CoreCassonTarget.NoTerminalVertices T → CollarInjObligation T) :
    lowSpineComplementPi1Target := fun T hT =>
  ⟨lowSpine_nonempty T hT, fun y => ⟨injective_of_collar T (hi T hT) y,
    lowSpineSurjectivityTarget_holds T hT y⟩⟩

/-- **The milestone, as one statement** (the gate audits its closure). -/
theorem lowSpineMilestone :
    lowSpineNonemptyTarget ∧ lowSpineSurjectivityTarget ∧
    ((∀ T : LevelTree, CoreCassonTarget.NoTerminalVertices T → CollarInjObligation T) →
      lowSpineInjectivityTarget) ∧
    ((∀ T : LevelTree, CoreCassonTarget.NoTerminalVertices T → CollarInjObligation T) →
      lowSpineComplementPi1Target) ∧
    -- interpretation of the obligation: off the open root collar, `C₁₋₂` is EXACTLY the union of the depth-1 cores
    (∀ (T : LevelTree) (x : RootComplement T), x.val ∉ collarSet T →
      (x.val ∈ lowSpine T ↔ ∃ w : Vertex T 1, x.val ∈ coreImage T 1 w)) ∧
    (∀ (T : LevelTree) (w : Vertex T 1) (x : CassonDesignRealization.ArbitraryTree.InfiniteCorrected.BlockUnion T),
      x ∈ coreImage T 1 w → x ∉ collarSet T) :=
  ⟨lowSpineNonemptyTarget_holds, lowSpineSurjectivityTarget_holds, injectivity_of_collarObligation,
    main_of_injObligation, fun T x hx => collarFree_lowSpine_iff T x hx,
    fun T w _ hx => childCore_not_collar T w hx⟩

/-- The exact frozen nonemptiness raw consumer, applied to the real producer. -/
theorem exact_nonempty_consumer : lowSpineNonemptyTarget := exactNonemptyRaw lowSpineNonemptyTarget_holds

/-- The exact frozen surjectivity raw consumer, applied to the real producer. -/
theorem exact_surj_consumer : lowSpineSurjectivityTarget := exactSurjRaw lowSpineSurjectivityTarget_holds

/-- The exact frozen main raw consumer, applied to the CONDITIONAL producer (NOT a proof of the main target). -/
theorem exact_main_consumer_conditional
    (hi : ∀ T : LevelTree, CoreCassonTarget.NoTerminalVertices T → CollarInjObligation T) :
    lowSpineComplementPi1Target := exactRaw (main_of_injObligation hi)

end Poincare4D.ActualLowSpinePi1Proof

#print axioms Poincare4D.ActualLowSpinePi1Proof.lowSpineMilestone
