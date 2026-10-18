# Literal endpoint and body-level construction target

This is a specification, not a claimed Lean theorem. All hypotheses below are
only the existing objects and the sign `b : Bool`; no recognition witness is
an input. Work is on the physical boundary of the actual cut four-ball.

Use the unchanged definitions
```
s := IndependentSignedClasp.oneSign b
r := FiniteSingleCancellation.tubeRadius s
K := StandardDottedComplement.Space (1/2)
O := FiniteKinkPorts.OuterTorus 1
F := SingleKinkCancellation.parentComparison b
Omark := ClaspRelativeCut.originalMark b
W := IndependentSignedClasp.correctedCandidate b
R := IndependentSignedClasp.actualReferenceGenerator b
J := ReferenceCancellation.attachingInclusion r
H := ReferenceCancellation.Disk × ReferenceCancellation.NormalDisk r
U := loopCircle × ReferenceCancellation.NormalDisk r
```
The intended final theorem, with a sufficient parameter normalization selected
for construction (not asserted necessary for the published pair statement), is
```
∀ b : Bool, ∃ (A : K ≃ₜ K) (B : H ≃ₜ H) (alpha : U ≃ U),
  (∀ a : O, A (F (Omark a)) = W a) ∧
  (∀ u : U, B (J u) = J (alpha u)) ∧
  (∀ u : U, A (R u) = R (alpha u))
```
Here the retained torus reparameterization is explicitly `Homeomorph.refl O`.
Consequently it preserves the full frozen corrected parameter, its center
curve and reflected normal parallel pointwise. If this normalization fails,
the construction must instead give an actual reparameterization and its proved
framing effect, not assume it. Both seam equations are on the complete closed
normal disk, not merely its center or boundary. The three outputs above feed
`adjunctionHomeomorph J R J R alpha B A`, then the existing
`SingleKinkCancellation.filledToReference b (tubeRadius_pos s)
(tubeRadius_le s)`, on exactly the original `RestrictedFilled`. Its retained
restriction must then be proved by the literal adjunctionLower formula.

## Map being attacked before the chosen straightening

Construct one boundary homeomorphism from the original cross sphere to the
boundary of `StandardSliceCut.CutSpace (1/2)`. Required restrictions are:

1. Both normalized `ClaspRelativeCut.sourceCrossBand b side p`, for every
   `side : Bool` and `p : Band side`, go to the existing
   `ClaspBandShear.mixedBand b side p`.
2. Both complete `CutParentCocore.crossCocore b side x` go to
   `StandardSliceCut.feet (1/2) side (T x)` for ONE actual foot homeomorphism T.
3. The complete original cut generator at the actual finite radius goes to an
   actual seam action which extends over the attaching handle. This action
   must be compatible at the two ends, not independently selected on pieces.

The map and inverse must be constructed on the complement of these pieces as
well. Radial extension through the actual ball charts then gives the cut-ball
map. Its foot compatibility is precisely what permits descent to the SAME K.
Conjugation uses only proved full restrictions of `actualCutComparison`; its
chosen dumbbell straightening is never assigned a new coordinate formula.
After descent compose with frozen009 `ClaspBandShear.ambient b |>.symm` to
recover W, whose independent definition stays unchanged.

The current concrete construction attempt is an explicit straightening of the
original two Hopf-coordinate solid tori and the target two clasp bands, retaining
the intervening feet/generator. Before claiming such an extension, the angular
charts, their full disk restrictions, and the action of the generator in those
charts must agree. The first intended inverse identities are the angular radial
projection and its positive-ray quadratic inverse; these are to be realized by
an actual ambient cross homeomorphism, not just equations on the band core.

## Provenance and scope

008 is ROOT_ACCEPTED, exact peer objects:
`../proper_flow_review/resume-004/objects` (relative to the author task parent).
009 is now ROOT_ACCEPTED_BOUNDED_SCOPE at
`proper_flow_review/resume-006/root-acceptance.json` (receipt checked after the010
native gate). New010 mathematical sources do not import009.
007 original ZeroFraming is ROOT_ACCEPTED and is not a premise gap.
No framed recognition, Casson standardness or Poincare completion is claimed.
Only resume-010 is writable; all prior sources and evidence stay frozen.
