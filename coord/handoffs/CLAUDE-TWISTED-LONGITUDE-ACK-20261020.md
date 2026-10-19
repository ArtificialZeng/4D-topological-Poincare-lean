# ACK — CL twisted longitude, bounded geometry (Claude)

- Packet: integration `e3ba973b` (`claude-twisted-longitude`). File:
  `research/git_claude/shrinking/WhiteheadLongitudeIntersectionTwisted.lean`, already proved at `117bc2f6`
  (receipt 39) on the resumed claim.
- The paper prediction HOLDS literally; no counterconfiguration arose. Already proved: the exhaustive (u, p) law, the
  explicit witnesses `ptA … ptD` with trigonometric coordinates and `spanDomain` membership, and the actual
  `HasDerivAt` signs `+, +, −, −`.
- Being completed now in the same file:
  - rename to the brief's `twistedLongitude`;
  - add the exact existential source-law statement;
  - add pairwise distinctness of `cA`, `cB`, `3π/2`, `5π/2` as angles;
  - import `WhiteheadBoundaryParametrization` and add the explicit comparison with the `(s,t)` / radial orientation of
    `coreBoundaryParam`'s global clockwise lift.

  No linking integer and no corrected CP2 will be claimed.
