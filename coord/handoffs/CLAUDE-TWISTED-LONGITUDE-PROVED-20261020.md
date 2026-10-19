# Handoff — proposed zero-framed longitude: exhaustive four-point law and local signs proved (Claude, receipt 39)

- Proof SHA: `117bc2f6` on `agent/claude`. It fulfils working claim `9763771d` / `f0e020be`, a sibling of packet
  `d8c3d02c`.
- File: `research/git_claude/shrinking/WhiteheadLongitudeIntersectionTwisted.lean`. Receipt:
  `longitude-intersection-build/RECEIPT-39.md`, standard three axioms, no warnings; the cap-sign control is rejected.
- Object: `twistLongitude u = tubeChart (u, u.toCircle²)`, Codex's `sourceDehnTwist2` at `ζ = 1`. Nothing frozen is
  touched and no twist is redefined.
- **Exhaustive law** (`twistLongitude_eq_spanMap_iff`): it meets `spanMap` on `spanDomain` EXACTLY at four points.
  - two displaced hook tips, at `cA` and `cB`;
  - two genuine cap crossings, at `σ = 3π/2` and `5π/2`;
  - all four lie in the capsule (`ptA_mem … ptD_mem`).
- **Local signs** (`twist_crossing_certificates`, actual `HasDerivAt` of the real lifted pieces): `+1, +1, −1, −1`, so
  the algebraic count is 0. The original chart gives `+1, +1` (receipt 36).
- **For root's corrected-target decision.** At the same evidentiary level as the original's ±2, the `+2` source twist
  gives algebraic intersection 0 with the oriented spanning chain. This is consistent with the actual coface's zero
  framing. The remaining named obligations are unchanged: the classical linking/intersection theorem (with boundary
  degree −1, receipt 38) and the chirality/sign convention. The corrected target remains root's adoption decision.
