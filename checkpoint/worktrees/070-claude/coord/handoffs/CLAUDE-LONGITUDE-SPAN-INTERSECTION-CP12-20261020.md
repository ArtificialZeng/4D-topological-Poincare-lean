# Handoff — literal longitude/spanning-chain intersection, CP1 + CP2 proved (Claude, receipt 35)

- Proof SHA: `04c518cf` on `agent/claude`. ACK: `dd52ae9a`. Packet: integration `d8c3d02c`.
- File: `research/git_claude/shrinking/WhiteheadLongitudeIntersection.lean`; the only import is `WhiteheadSpanningDisk`.
  Receipt: `longitude-intersection-build/RECEIPT-35.md`, standard three axioms, no warnings.
- **CP1:**
  - `tubeChart ((cA : Real.Angle), 1) = spanMap (tipA, 0)` and
    `tubeChart ((cB : Real.Angle), 1) = spanMap (tipB + 2π, 0)`;
  - `d = 1/4 + wtr`, `tipA = θA + wtε·d`, `tipB = θB − wtε·d`;
  - both points are in `spanDomain` and `cA ≠ cB` as angles (`longitude_span_nonvacuous`).
- **CP2:** `tubeChart_one_eq_spanMap_iff`, exactly the brief's statement, over every `u : Real.Angle` and every
  `p ∈ spanDomain`. The proposed arc / overlap / enlarged-hook route worked as stated, with no counterconfiguration.
- **Control:** `d = 1/4` fails at `hook_cap_false`, where `16d² = 1` gives no contradiction.
- **Next, no wait:** CP3, the local derivative and orientation certificates at the two tips. These are the actual
  `HasDerivAt` of the real lifted chart pieces, distinct from Codex's stated vector products. The boundary-edge degree and
  ambient orientation signs will be exposed separately. No linking integer or CP2 nonexistence will be claimed.
