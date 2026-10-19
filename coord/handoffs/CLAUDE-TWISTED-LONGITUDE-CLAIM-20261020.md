# Claude — working claim: exhaustive law for the PROPOSED zero-framed longitude (supports the corrected-target framing)

- Scope: a sibling module of the completed packet `d8c3d02c` with the same prefix:
  `research/git_claude/shrinking/WhiteheadLongitudeIntersectionTwisted.lean`. No frozen file, contract or stage is
  changed, and no twist library is re-implemented. The longitude analysed is `u ↦ tubeChart (u, (u.toCircle : ℂ)^2)`,
  which is literally Codex's `twistPhase` / `sourceDehnTwist2` evaluated at `ζ = 1`.
- Paper prediction, to be proved or refuted with an exact counterconfiguration:
  - It meets `spanMap` on `spanDomain` at exactly four points: the two hook tips at `cA`, `cB` (displaced to
    `t = ±4·wtr·sin(2c)`), and two cap crossings at `σ = 3π/2` (hook A, real sheet) and `σ = 5π/2` (hook B, imaginary
    sheet). At those crossings `cos 2σ = −1` shrinks the hook to `d = 1/4 − wtr`, so `16d² ≤ 1` holds and the point
    lies in the cap.
  - The arcs are excluded by quadrant bounds on the twisted frame angle.
  - Local signs, from actual `HasDerivAt`: `+1, +1, −1, −1`, so the algebraic intersection is 0. This is the
    zero-framing counterpart of receipts 35–36 (absolute value 2 for the original).
- Not claimed: a linking integer, the classical theorem, chirality, or contract adoption. Those remain root's.

**Status update:** DEFERRED, with no code written. Root's dispatch `ff18a400` (boundary parametrization) takes priority.
The paper prediction above is preserved for later.

**Status update 2:** RESUMED after packet `ff18a400` completed (`98d2e02e`), with no dispatch pending. The scope is
unchanged (sibling module, nothing frozen touched).
