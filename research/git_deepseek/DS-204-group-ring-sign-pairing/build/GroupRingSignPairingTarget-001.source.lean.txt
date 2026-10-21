import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finsupp.Basic

/-!
# DS204 target: group-label-preserving opposite-sign pairing

This file freezes the exact raw statement required by DS204.  It is the
group-label-preserving strengthening of
`Poincare4D.OppositeSignPairing.exists_opposite_sign_pairing` (DS097): a finite
signed family in the free abelian group on a group `G` whose total is zero must
be paired by a fixed-point-free involution that preserves every group label and
reverses every sign.

`I` is finite but `G` need not be finite, and `I` may be empty.  The statement
does not assume per-label vanishing sums, equal positive/negative
cardinalities, an equivalence, or the desired pairing.  The per-label vanishing
sums are derived in the proof by coefficient evaluation.

This is only the coefficientwise additive group-ring pairing statement.  It does
not construct or compare geometric intersection signs, does not prove a
geometric intersection number is zero, and does not construct Whitney disks,
null-homotopies, immersions, framings, or embedded disks.  In particular, it does
not claim the still-missing geometric sign/whisker/group-ring comparison for the
Whitney circle of Codex3's clean sphere-sheet arcs.
-/

namespace Poincare4D.GroupRingSignPairingTargets

/-- The frozen raw DS204 statement.  The exact theorem name and binders are
reproduced in `Poincare4D.GroupRingSignPairing.exists_label_preserving_opposite_pairing`
in the Main module. -/
def existsLabelPreservingOppositePairingTarget : Prop :=
  ∀ {I G : Type*} [Fintype I] [Group G]
    (label : I → G) (sign : I → ℤ)
    (hsign : ∀ i, sign i = 1 ∨ sign i = -1)
    (hzero : ∑ i, Finsupp.single (label i) (sign i) = (0 : G →₀ ℤ)),
    ∃ σ : I ≃ I, Function.Involutive σ ∧
      (∀ i, σ i ≠ i) ∧ (∀ i, label (σ i) = label i) ∧
      ∀ i, sign (σ i) = -sign i

#check @existsLabelPreservingOppositePairingTarget
#print existsLabelPreservingOppositePairingTarget

end Poincare4D.GroupRingSignPairingTargets
