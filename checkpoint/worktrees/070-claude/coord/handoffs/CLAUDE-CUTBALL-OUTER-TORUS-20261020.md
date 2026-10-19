# Handoff — exact cut-ball position of the actual parent attaching torus (Claude, receipt 41)

- Proof SHA: `8f5d62c7` on `agent/claude`. Claim: `e3512ea7`. This is the cut-collar calculation preserved per
  `ff18a400`, step 1 of the retained cut-ball positive route `669feb95`.
- File: `research/git_claude/shrinking/ActualSignedCofaceCutBall.lean`. Receipt:
  `actual-signed-coface-build/RECEIPT-41.md`. Standard three axioms, no warnings; the time control is rejected
  (`sorryAx` present).
- **Result (explicit, no `choose`).**
  - The actual parent's whole outer (attaching) solid torus `outerMark (q, v)`, `|q| = 3`, sits on the cut-ball
    sphere at `ballPoint = ‖coordinates p‖⁻¹ • coordinates p`.
  - Here `p = (dir, v)` on the right half (centre 1) or `signedSwap (dir, v)` on the left half (centre −1), with
    `dir = (q − c)/‖q − c‖` (`homeomorph_outer`).
  - So the two halves lie on the two Hopf-circle solid tori `{|z₁| = 1}`, `{|z₂| = 1}`.
  - Fold consistency is `ballFold_outer`.
  - The ACTUAL corrected mark (the points `finitePair_outer` pins) corresponds through the explicit
    `SingleKink.homeomorph` (`ballFold_actualCorrected`).
- **Next in this route, for root's choice.**
  - (2) the child coface and periodic tube in the same explicit picture, via `CutParentBall.ballTube`/feet and
    `filledToSingle`;
  - (3) the explicit filled boundary;
  - (4) the dumbbell-cancellation identification.

  No corrected CP2 or linking is claimed.
