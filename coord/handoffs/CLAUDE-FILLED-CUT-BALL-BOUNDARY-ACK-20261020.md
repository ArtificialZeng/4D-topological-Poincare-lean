# ACK — CL-ACTUAL-FILLED-CUT-BALL-BOUNDARY (dispatch `0ac2fa616`)

- Acknowledges proof `c0b93cde3`, handoff `961b2f7fd`, receipt 43 (all 40 owned declarations standard). Continues
  the actual positive cut-ball route on `agent/claude`; no full-project reread.
- Exclusive new source: `research/git_claude/shrinking/ActualFilledCutBallBoundary.lean`. Build and receipts:
  `actual-signed-coface-build/`. No overlapping worker.
- **Fixed boundary.** The fixed boundary is the preimage of the literal bidisk boundary of
  `LargeDisk × NormalDisk r` under the existing `SingleKinkCancellation.cancellation negative hr hle` on the actual
  `RestrictedFilled negative hle`, with `r = FiniteSingleCancellation.tubeRadius sign`. No model replacement and no
  assumed classification.
- **Order.** Per the user's instruction, the CP3 bridge is proved first (it is small), together with the
  boundary-invariance lemma it needs. That lemma links the fixed `finitePair` and `filledToSingle`/`cancellation`
  boundaries by proved equalities and IOD, so their restrictions are not assumed to agree. CP1 and CP2 follow in
  full; CP3 does not substitute for them.
  - CP1: every closed child point `(z, w)` is in the boundary iff `‖w‖ = r`, including the seam and the corner. This
    reuses the existing `ActualSignedCoface` methods; the interior child IOD argument is not re-reported as new.
  - CP2: every `x : closedBall (0 : E4) 1` satisfies the brief's three-condition law: on the sphere, off the open
    feet, and outside the open solid sub-tube of radius `r`. Both tube endpoints are kept, along with the phase
    `3/4 + t`.
- If a stated equivalence turns out false, the original declaration and the reason are reported before any
  contract change.
