# Compile and axiom receipt 35 — WhiteheadLongitudeIntersection.lean, CP1 + CP2 (exhaustive intersection law)

- Packet: integration `d8c3d02c` (`claude-longitude-span-intersection`). ACK: `dd52ae9a`.
- Source: `research/git_claude/shrinking/WhiteheadLongitudeIntersection.lean`, 559 lines, sha256 `16228a614704cbc6bf259a8a3b85a182bbafbcb7b1c71ec48749ae98c2357175`.
  The only import is `WhiteheadSpanningDisk`, and through it `WhiteheadTube`, all in the ORIGINAL
  `BingShrinking.Whitehead` coordinates.
- Compiler: official Lean 4.35.0 via `longitude-intersection-build/compile.sh`. It uses the same official object banks
  as receipts 32–34, with Claude's `.lake/dev-objects` and its own objects first. Exit 0, with no warnings.
  `compile-cp12.txt` holds the two terminal queries, each `[propext, Classical.choice, Quot.sound]`. There is no
  `sorry`, `admit` or `axiom`.
- Deliberate-error control: `ControlLongitude-lonD.lean.txt` replaces the enlarged radius `d = 1/4 + wtr` by the core
  radius `1/4`. The compiler gives exit 1 (`control-lonD.txt`). Among the errors, the final `nlinarith` of
  `hook_cap_false` fails, because `16 d² = 1` gives no contradiction. The strict enlargement is load-bearing, and
  with `d = 1/4` the law is genuinely false, since the core meets the chain along its cap edge.

## Proved

Constants: `lonD = 1/4 + wtr = 65/256`, `tipA = θA + wtε·lonD = 1/8 + 1/8192`,
`tipB = θB − wtε·lonD = −1/8 − 1/8192`. The source hook centres are `cA` and `cB` of `WhiteheadTube`.

- **CP1.**
  - `tubeChart_cA_one : tubeChart ((cA : Real.Angle), 1) = spanMap (tipA, 0)`
  - `tubeChart_cB_one : tubeChart ((cB : Real.Angle), 1) = spanMap (tipB + 2π, 0)`
  - `tipA_mem_spanDomain`, `tipB_mem_spanDomain`, `cA_ne_cB`, bundled as `longitude_span_nonvacuous`.
- **CP2.** `tubeChart_one_eq_spanMap_iff`: for all `u : Real.Angle` and `p ∈ spanDomain`,
  `tubeChart (u, 1) = spanMap p ↔ (u = cA ∧ p = (tipA, 0)) ∨ (u = cB ∧ p = (tipB + 2π, 0))`.
- Piece lemmas, from the literal chart formulas:
  - `tubeChart_one_arcI/arcIII/hookA/hookB`;
  - `arcI_ne_spanMap`, `arcIII_ne_spanMap`: the own sheet is excluded by the `Re + Im` sign, through
    `cos_add_sin_AI_pos`; the overlap sheets are excluded by the axis coordinate `±(1/4 + wtr)`;
  - `hookA_eq_spanMap`, `hookB_eq_spanMap`: on the own cap, `hook_cap_false` gives `16d² ≤ 1`, which is false; on
    the other sheet `sin φ = 0`, which forces the tip;
  - `int_mem_of_abs_lt`: winding `k ∈ {−1, 0, 1}`.
  The proposed route of report `6ae1904d` worked as stated, so no counterconfiguration arose.

## Not claimed

Derivative and orientation certificates (CP3), an oriented boundary degree, any linking number, and nonexistence of
the frozen CP2 of `ActualSignedCofaceContract`.
