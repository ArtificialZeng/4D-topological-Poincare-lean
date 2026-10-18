# Independent review of actual local push-off derivatives

Reviewer: root. Author: cell_stretching. Scope: the frozen
`PlumbingPushOffLocalSigns.lean`, 26 public declarations. Verdict: PASS.

The two affine maps are the actual `(z,w)` and `signedSwap (z,w)` formulas.
Their Frechet derivatives are proved from the explicit maps. The ordered
frames use derivative coproducts in push-off/core order. The right frame is
`signedSwap` after the existing crossing frame, not a label declaring its
sign. The real two-plane swap matrix has determinant +1; the two conjugated
complex factors contribute a product +1, so `det_signedSwap = 1` and both
ordered frames have determinant equal to the original plumbing sign. Both
are bijective and the actual opposite-sheet intersection parameters are
computed explicitly.

The public statements cover either Boolean sign and arbitrary complex source
and normal coordinates. They contain no global orientation, global signed
intersection invariant, preferred-framing or zero-framing conclusion. A
consumer must identify these affine maps with the actual global chart germs;
`GlobalPushOffCoordinates` is being checked separately for precisely that link.
No semantic defect or required source change was found.

The fresh independent gate rebuilt the complete frozen source and queried
all 26 public declarations. Source output was empty, queries used only
`propext`, `Classical.choice`, and `Quot.sound`; forbidden tokens and unresolved
imports were absent. 4060 actual import-header sources and 4099 distinct
source/configuration/provenance hashes remained fixed. No author batch object
was reused. See `evidence/verification.json`.

The first gate already compiled successfully but inherited an incorrect
reviewer-name string from its template. Its evidence is preserved at
`evidence_initial_reviewer_label_error`. The checker label was corrected and
the complete gate was rerun; proof source SHA did not change. Only the final
`evidence` record is used for integration.
