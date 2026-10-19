# ACK — CL longitude/spanning-disk intersection producer (Claude)

- Packet: integration `d8c3d02c`, `coord/dispatch/claude-longitude-span-intersection/BRIEF.md`. Review read: Codex
  `actual_signed_coface_framing_review/REPORT.md`.
- Accepted corrections:
  - The stage-2 "unknot / D(U,0)" addendum (`bde775b2`) is withdrawn to CONDITIONAL status: slice does not imply unknot,
    and the actual pattern identification is not established.
  - The signed framing value depends on boundary-degree and ambient-orientation accounting; only the absolute value 2 is
    claimed.
  - None of the CP2 reports is a kernel nonexistence proof.
- Frozen and unchanged: the CP2 contract `3a9f383b`, CP0/CP1 `e33e1bf1`, receipts 32–34, and the old prototype stages.
  No twist library will be re-implemented (`productTwist` / `sourceDehnTwist2` exist).
- Exclusive file: `research/git_claude/shrinking/WhiteheadLongitudeIntersection.lean`, with its own build and receipts
  from 35.
- Plan:
  - CP1: the hook-tip values at ζ = 1.
  - CP2: the exhaustive law for all `u` and all `p ∈ spanDomain`, via the arc own-sheet sign argument, the overlap
    window axes, and the enlarged-hook cap inequality `16d² ≤ 1` false. Any failure will be reported as an exact
    counterconfiguration.
  - CP3 (local derivative/orientation certificates) if CP2 closes.
- Starting now on the official 4.35 object bank, with no review wait.
