# Handoff — explicit cut-ball feet and fold identification (Claude, receipt 42)

- Proof SHA: `7ab8d85b` on `agent/claude`. Claim: `3dfab92b`, the step 1b extension of `e3512ea7`. This is part of
  the retained cut-ball positive route `669feb95`. Same file, no new module.
- File: `research/git_claude/shrinking/ActualSignedCofaceCutBall.lean`. Receipt:
  `actual-signed-coface-build/RECEIPT-42.md`. Standard three axioms, no warnings; the side-swap control is rejected
  (`sorryAx` present).
- **Result (explicit, no `choose`).**
  - `ballCocore_eq`: the library's feet `CutParentBall.ballCocore negative b (y, v)` are exactly the explicit sphere
    points `ballPoint negative b (i y) v`, which are unit vectors (`norm_ballCocore`).
  - The proof uses `roof_of_exit`, the roof formula at every point from which the collar ray exits the half region,
    and `exit_cut`, which says the cut segment `Re q = 0` exits through the side condition.
  - `ballFold_feet_explicit`: the fold identifies `ballPoint false (i y) v` with `ballPoint true (i y) v`.
  - With receipt 41, the whole roof (attaching torus `|q| = 3` plus both feet) has the single formula `ballPoint`,
    with `dir = (q − c)/‖q − c‖`. This is the explicit dumbbell boundary data.
- **Next in this route, for root's choice.**
  - (2) the cut generator tube formula via `CutParentBall.ballTube` (bookkeeping);
  - (3) the explicit filled boundary;
  - (4) the dumbbell-cancellation identification.

  No corrected CP2 or linking is claimed.
