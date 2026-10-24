import LowSpineCollar
import LowSpinePi1Raw

/-! Milestone producer for CL-ACTUAL-LOW-SPINE-COMPLEMENT-PI1 (Freedman 1982 Lemma 4.1).

PROVED here, with no premise:
- the nonemptiness checkpoint `lowSpineNonemptyTarget` (`lowSpineNonemptyTarget_holds`);
- the reduction of the surjectivity and injectivity checkpoints, at EVERY basepoint, to the collar-free obligations
  `CollarSurjObligation` and `CollarInjObligation` (`LowSpineCollar`).

The reduction uses the actual root mapping-cylinder chart, pushes the open root collar to time one, and derives the
seam compatibility from the original seams. In the collar-free part the low spine is EXACTLY the union of the depth-1
cores (`collarFree_lowSpine_iff`).

NOT proved: the two obligations themselves (child-core general position / local comparison), hence NOT the main
target `lowSpineComplementPi1Target`, and NOT either checkpoint unconditionally. -/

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

/-- Surjectivity at every basepoint, conditional ONLY on the collar-free obligation. -/
theorem surjectivity_of_collarObligation
    (h : ∀ T : LevelTree, CoreCassonTarget.NoTerminalVertices T → CollarSurjObligation T) :
    lowSpineSurjectivityTarget := fun T hT y => surjective_of_collar T (h T hT) y

/-- Injectivity at every basepoint, conditional ONLY on the collar-free obligation. -/
theorem injectivity_of_collarObligation
    (h : ∀ T : LevelTree, CoreCassonTarget.NoTerminalVertices T → CollarInjObligation T) :
    lowSpineInjectivityTarget := fun T hT y => injective_of_collar T (h T hT) y

/-- The main target, conditional ONLY on the two collar-free obligations. -/
theorem main_of_collarObligations
    (hs : ∀ T : LevelTree, CoreCassonTarget.NoTerminalVertices T → CollarSurjObligation T)
    (hi : ∀ T : LevelTree, CoreCassonTarget.NoTerminalVertices T → CollarInjObligation T) :
    lowSpineComplementPi1Target := fun T hT =>
  ⟨lowSpine_nonempty T hT, fun y => ⟨injective_of_collar T (hi T hT) y, surjective_of_collar T (hs T hT) y⟩⟩

/-- **The milestone, as one statement** (the gate audits its closure). -/
theorem lowSpineMilestone :
    lowSpineNonemptyTarget ∧
    ((∀ T : LevelTree, CoreCassonTarget.NoTerminalVertices T → CollarSurjObligation T) →
      lowSpineSurjectivityTarget) ∧
    ((∀ T : LevelTree, CoreCassonTarget.NoTerminalVertices T → CollarInjObligation T) →
      lowSpineInjectivityTarget) ∧
    ((∀ T : LevelTree, CoreCassonTarget.NoTerminalVertices T → CollarSurjObligation T) →
      (∀ T : LevelTree, CoreCassonTarget.NoTerminalVertices T → CollarInjObligation T) →
      lowSpineComplementPi1Target) ∧
    -- interpretation of the obligations: off the open root collar, `C₁₋₂` is EXACTLY the union of the depth-1 cores
    (∀ (T : LevelTree) (x : RootComplement T), x.val ∉ collarSet T →
      (x.val ∈ lowSpine T ↔ ∃ w : Vertex T 1, x.val ∈ coreImage T 1 w)) ∧
    (∀ (T : LevelTree) (w : Vertex T 1) (x : CassonDesignRealization.ArbitraryTree.InfiniteCorrected.BlockUnion T),
      x ∈ coreImage T 1 w → x ∉ collarSet T) :=
  ⟨lowSpineNonemptyTarget_holds, surjectivity_of_collarObligation, injectivity_of_collarObligation,
    main_of_collarObligations, fun T x hx => collarFree_lowSpine_iff T x hx,
    fun T w _ hx => childCore_not_collar T w hx⟩

/-- The exact frozen nonemptiness raw consumer, applied to the real producer. -/
theorem exact_nonempty_consumer : lowSpineNonemptyTarget := exactNonemptyRaw lowSpineNonemptyTarget_holds

/-- The exact frozen main raw consumer, applied to the CONDITIONAL producer (NOT a proof of the main target). -/
theorem exact_main_consumer_conditional
    (hs : ∀ T : LevelTree, CoreCassonTarget.NoTerminalVertices T → CollarSurjObligation T)
    (hi : ∀ T : LevelTree, CoreCassonTarget.NoTerminalVertices T → CollarInjObligation T) :
    lowSpineComplementPi1Target := exactRaw (main_of_collarObligations hs hi)

end Poincare4D.ActualLowSpinePi1Proof

#print axioms Poincare4D.ActualLowSpinePi1Proof.lowSpineMilestone
