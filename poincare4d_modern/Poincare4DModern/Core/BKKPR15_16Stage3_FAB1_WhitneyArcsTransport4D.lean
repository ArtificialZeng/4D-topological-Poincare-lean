import Poincare4DModern.Core.BKKPR15_16Stage3CassonReduction4D
import Poincare4DModern.Core.BKKPR15_16Stage3AmbientWhitneyArcs4D
import Poincare4DModern.Core.BKKPR15_16Stage3OrientedStripCollars4D
import Poincare4DModern.Core.BKKPR15_16Stage3PendingPairBookkeeping4D

/-! ## FAB1 — transport of the mixed Whitney arcs across a radius weakening

The owner's *pending-label* machinery (`Stage3SelectedMixedWhitneyFamily`
and `Stage3SelectedMixedWhitneyFamily.PendingLabelCancellationRule`) lives
at the **prepared Casson radius**, because the states it quantifies over are
`Stage2BalancedDETData P (p1aPreparedCassonRadius η)`.

The owner's *actual-master* machinery (`exists_stage3_actual_master_local`
and `Stage3ActualMasterLocalOutput.exists_next_balanced_state`) lives at the
radius of the state `S` it is instantiated with, and its `E` hypothesis
(`hEsmall : ∀ i, HasControlDiameter r δ (E i)`) is stated at that same
radius.  The only radius at which the fixed envelope
`stage3WhitneyEnvelope (Stage3InitialCarrier S) T.carrier` is known to have
control diameter is the **Casson radius**: `Stage3SelectedMixedWhitneyFamily.
control_envelopes` is the owner's compiled producer of that control
statement, and it is instantiated at `p1aPreparedCassonRadius η` (see
`Core/BKKPR15_16Stage3_FAB1_PendingRule4D.lean`,
`P1AFAB1_pendingCarrier_subset_envelope`).

So the actual master must be run at the **Casson radius**, i.e. on the
weakened state `S.weakenForCasson (p1aPreparedBalancedRadius_le_casson η)`.
That requires a `Stage3MixedWhitneyArcs` over the weakened state.

The owner's `Stage2BalancedDETData.weakenForCasson` changes **only** the
diameter bounds; `F₁`, `G₁` and `diag_dual_pt` are literally unchanged.
Consequently every field of `Stage3MixedWhitneyArcs` — which refers to the
state only through `F₁`, `G₁`, `diag_dual_pt`, `discCrossBad` and
`sphereCrossBad` — is *literally* the same after the weakening, and the
mixed pairing, the label points and the pending mixed sets are literally
the same sets.

This file records that transport:

* `P1AFAB1_transportCrossPair` — a `Stage3CrossWhitneyPair` transported to
  the weakened state;
* `P1AFAB1_transportArcs` — a `Stage3MixedWhitneyArcs` transported to the
  weakened state;
* `P1AFAB1_transportArcs_labelPoints`, `P1AFAB1_transportArcs_pendingMixed` —
  the two derived mixed sets are literally equal before and after.

Nothing is weakened or added: this is a pure re-indexing of the same
geometric data at the larger radius. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Transport
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ δ' : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}

/-- **The `F₁` family is literally unchanged by the weakening.** -/
theorem P1AFAB1_weaken_F1 (h : ∀ t : HalfLine, δ t ≤ δ' t) (i : ι) :
    (S.weakenForCasson h).F₁ i = S.F₁ i := rfl

/-- **The `G₁` family is literally unchanged by the weakening.** -/
theorem P1AFAB1_weaken_G1 (h : ∀ t : HalfLine, δ t ≤ δ' t) (i : ι) :
    (S.weakenForCasson h).G₁ i = S.G₁ i := rfl

/-- **The distinguished diagonal point is literally unchanged by the
weakening.** -/
theorem P1AFAB1_weaken_diag (h : ∀ t : HalfLine, δ t ≤ δ' t) (i : ι) :
    ((S.weakenForCasson h).diag_dual_pt i).1 = (S.diag_dual_pt i).1 := rfl

/-- **The forbidden disc points are literally unchanged by the weakening.**

`discCrossBad` is built from the `F₁` family and the distinguished diagonal
point only, both of which the weakening leaves literally unchanged, so the
two sets are definitionally equal. -/
theorem P1AFAB1_weaken_discCrossBad (h : ∀ t : HalfLine, δ t ≤ δ' t) (i : ι) :
    (S.weakenForCasson h).discCrossBad i = S.discCrossBad i := rfl

/-- **The forbidden sphere points are literally unchanged by the
weakening.** -/
theorem P1AFAB1_weaken_sphereCrossBad (h : ∀ t : HalfLine, δ t ≤ δ' t) (i : ι) :
    (S.weakenForCasson h).sphereCrossBad i = S.sphereCrossBad i := rfl

/-- **The initial carrier of a weakened state is the original one.**

This is stated at an *abstract* radius pair, which is essential: a statement
that compares a weakened state at a *concrete* radius with a state variable
makes the unifier unfold the concrete radius term — an infimum over
`HalfLine` — and the `isDefEq` search does not terminate. -/
theorem P1AFAB1_weaken_carrier (h : ∀ t : HalfLine, δ t ≤ δ' t) (i : ι) :
    Stage3InitialCarrier (S.weakenForCasson h) i
      = Set.range (S.F₁ i).framing ∪ Set.range (S.G₁ i).framing := by
  unfold Stage3InitialCarrier
  rw [P1AFAB1_weaken_F1 h i, P1AFAB1_weaken_G1 h i]

/-- **Transport of a cross Whitney pairing to the weakened state.**

The pairing is a purely *algebraic* object: it records, for a mixed
coincidence, the two source sheet indices and the two source parameters,
together with the coincidence and its sign.  None of these depends on the
diameter bounds, so the pairing is transported literally. -/
def P1AFAB1_transportCrossPair (h : ∀ t : HalfLine, δ t ≤ δ' t)
    (p : Stage3CrossWhitneyPair S) : Stage3CrossWhitneyPair (S.weakenForCasson h) where
  disc := p.disc
  sphere := p.sphere
  discPoint := p.discPoint
  spherePoint := p.spherePoint
  same_image := p.same_image
  signed := p.signed
  disc_interior := p.disc_interior
  disc_away_diag := p.disc_away_diag
  sphere_away_diag := p.sphere_away_diag

/-- **Transport of the mixed Whitney arcs to the weakened state.**

Every field of `Stage3MixedWhitneyArcs` refers to the state only through
`F₁`, `G₁`, `diag_dual_pt`, `discCrossBad` and `sphereCrossBad`, all of which
are literally unchanged by `weakenForCasson`; the pairing itself is
transported by `P1AFAB1_transportCrossPair`. -/
def P1AFAB1_transportArcs (h : ∀ t : HalfLine, δ t ≤ δ' t)
    (D : Stage3MixedWhitneyArcs S) : Stage3MixedWhitneyArcs (S.weakenForCasson h) where
  κ := D.κ
  pair := fun k => P1AFAB1_transportCrossPair h (D.pair k)
  covers := fun i j x u he hn => D.covers i j x u he hn
  finiteDisc := D.finiteDisc
  finiteSphere := D.finiteSphere
  discMap := D.discMap
  discY := D.discY
  discMargin := D.discMargin
  discMargin_pos := D.discMargin_pos
  discSmooth := D.discSmooth
  discInverseSmooth := D.discInverseSmooth
  discMap_fix := D.discMap_fix
  discLo := D.discLo
  discHi := D.discHi
  discRect := fun k u h1 h2 => D.discRect k u h1 h2
  discMap_same := D.discMap_same
  discSep := D.discSep
  sphereMap := D.sphereMap
  sphereNorth := D.sphereNorth
  sphereRadius := D.sphereRadius
  sphereY := D.sphereY
  sphereMargin := D.sphereMargin
  sphereRadius_pos := D.sphereRadius_pos
  sphereMargin_pos := D.sphereMargin_pos
  sphereSmooth := D.sphereSmooth
  sphereInverseSmooth := D.sphereInverseSmooth
  sphereMap_fix := D.sphereMap_fix
  sphereLo := D.sphereLo
  sphereHi := D.sphereHi
  sphereRect := fun k u h1 h2 => D.sphereRect k u h1 h2
  sphereMap_same := D.sphereMap_same
  sphereSep := D.sphereSep

/-- **The transported pair has literally the same sheet indices and source
parameters.** -/
theorem P1AFAB1_transportArcs_pair (h : ∀ t : HalfLine, δ t ≤ δ' t)
    (D : Stage3MixedWhitneyArcs S) (k : D.κ) :
    (P1AFAB1_transportArcs h D).pair k = P1AFAB1_transportCrossPair h (D.pair k) := rfl

/-- **The transported disc strip map is literally the original one.**

The strip maps are built from `S.F₁` and `S.G₁` alone, and those families
are literally unchanged by the weakening. -/
theorem P1AFAB1_transportArcs_discStripMap (h : ∀ t : HalfLine, δ t ≤ δ' t)
    (D : Stage3MixedWhitneyArcs S) (k : D.κ) :
    (P1AFAB1_transportArcs h D).discStripMap k = D.discStripMap k := rfl

/-- **The transported sphere strip map is literally the original one.** -/
theorem P1AFAB1_transportArcs_sphereStripMap (h : ∀ t : HalfLine, δ t ≤ δ' t)
    (D : Stage3MixedWhitneyArcs S) (k : D.κ) :
    (P1AFAB1_transportArcs h D).sphereStripMap k = D.sphereStripMap k := rfl

/-- **The transported oriented disc strip map is literally the original one.** -/
theorem P1AFAB1_transportArcs_orientedDiscStripMap (h : ∀ t : HalfLine, δ t ≤ δ' t)
    (D : Stage3MixedWhitneyArcs S) (k : D.κ) (b : Bool) :
    (P1AFAB1_transportArcs h D).orientedDiscStripMap k b = D.orientedDiscStripMap k b := rfl

/-- **The transported ambient image is literally the original one.** -/
theorem P1AFAB1_transportArcs_image (h : ∀ t : HalfLine, δ t ≤ δ' t)
    (D : Stage3MixedWhitneyArcs S) (k : D.κ) :
    (P1AFAB1_transportArcs h D).image k = D.image k := rfl

/-- **The disc index of the transported pair is the disc index of the
original pair.** -/
theorem P1AFAB1_transportArcs_pairDisc (h : ∀ t : HalfLine, δ t ≤ δ' t)
    (D : Stage3MixedWhitneyArcs S) (k : D.κ) :
    ((P1AFAB1_transportArcs h D).pair k).disc = (D.pair k).disc := rfl

/-- **The sphere index of the transported pair is the sphere index of the
original pair.** -/
theorem P1AFAB1_transportArcs_pairSphere (h : ∀ t : HalfLine, δ t ≤ δ' t)
    (D : Stage3MixedWhitneyArcs S) (k : D.κ) :
    ((P1AFAB1_transportArcs h D).pair k).sphere = (D.pair k).sphere := rfl

/-- **The label points of a label are literally unchanged by the
transport.** -/
theorem P1AFAB1_transportArcs_labelPoints (h : ∀ t : HalfLine, δ t ≤ δ' t)
    (D : Stage3MixedWhitneyArcs S) (k : D.κ) :
    (P1AFAB1_transportArcs h D).labelPoints k = D.labelPoints k := by
  ext p
  simp only [Stage3MixedWhitneyArcs.labelPoints, Set.mem_range]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s, rfl⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s, rfl⟩

/-- **The pending mixed sets of a label set are literally unchanged by the
transport.** -/
theorem P1AFAB1_transportArcs_pendingMixed (h : ∀ t : HalfLine, δ t ≤ δ' t)
    (D : Stage3MixedWhitneyArcs S) (L : Set D.κ) (i j : ι) :
    (P1AFAB1_transportArcs h D).pendingMixed L i j = D.pendingMixed L i j := by
  ext p
  constructor
  · rintro ⟨k, hk, hd, hg, hp⟩
    exact ⟨k, hk, hd, hg, hp⟩
  · rintro ⟨k, hk, hd, hg, hp⟩
    exact ⟨k, hk, hd, hg, hp⟩

/-- **The excess mixed sets of the weakened state are literally the excess
mixed sets of the original state.**  This is the owner's compiled
`Stage2BalancedDETData.excessMixed_weakenForCasson`, restated here so that
the transport above and the radius argument below live in one place. -/
theorem P1AFAB1_transportArcs_excessMixed (h : ∀ t : HalfLine, δ t ≤ δ' t)
    (D : Stage3MixedWhitneyArcs S) (i j : ι) :
    (S.weakenForCasson h).excessMixed i j = S.excessMixed i j :=
  S.excessMixed_weakenForCasson h i j

end Transport

#print axioms P1AFAB1_weaken_F1
#print axioms P1AFAB1_weaken_G1
#print axioms P1AFAB1_weaken_diag
#print axioms P1AFAB1_weaken_discCrossBad
#print axioms P1AFAB1_weaken_sphereCrossBad
#print axioms P1AFAB1_transportArcs_discStripMap
#print axioms P1AFAB1_transportArcs_sphereStripMap
#print axioms P1AFAB1_transportArcs_orientedDiscStripMap
#print axioms P1AFAB1_transportArcs_image
#print axioms P1AFAB1_weaken_carrier
#print axioms P1AFAB1_transportArcs_pairDisc
#print axioms P1AFAB1_transportArcs_pairSphere
#print axioms P1AFAB1_transportArcs_labelPoints
#print axioms P1AFAB1_transportArcs_pendingMixed
#print axioms P1AFAB1_transportArcs_excessMixed

end Poincare4DModern.Core
