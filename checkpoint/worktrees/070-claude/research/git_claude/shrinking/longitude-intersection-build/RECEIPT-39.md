# Compile and axiom receipt 39 — WhiteheadLongitudeIntersectionTwisted.lean (proposed zero-framed longitude)

- Working claim `9763771d`, resumed at `f0e020be`. This is a sibling module of packet `d8c3d02c`.
- Source: `research/git_claude/shrinking/WhiteheadLongitudeIntersectionTwisted.lean`, 917 lines, sha256 `9b9710761c05b1aa601a5b1934a61124b2cf07a3e8fa014a716107105bdb2c9a`.
  The only import is `WhiteheadLongitudeIntersection`. The longitude analysed is
  `twistLongitude u = tubeChart (u, (u.toCircle : ℂ)^2)`, which is literally the `ζ = 1` longitude of Codex's
  `sourceDehnTwist2`. No twist library is redefined, and the original chart, spanning map and frozen CP2 are untouched.
- Compiler: official Lean 4.35.0 via `longitude-intersection-build/compile.sh`. Exit 0, with no warnings.
  `compile-twist.txt` holds two terminal queries, both `[propext, Classical.choice, Quot.sound]`. There is no
  `sorry`, `admit` or `axiom`.
- Control: `ControlTwist-capSign.lean.txt` claims the hook-A cap crossing has volume `+wtr/2`. The compiler gives
  exit 1, and `sorryAx` appears in `twist_crossing_certificates` (`control-twist-capSign.txt`).

## Proved

- **`twistLongitude_eq_spanMap_iff` (the exhaustive law).** For all `u : Real.Angle` and `p ∈ spanDomain`, the
  coincidences are EXACTLY four:
  - `(cA, ptA)`: the hook-A tip on the imaginary sheet, `t = 4·wtr·sin(2cA)`;
  - `(cB, ptB)`: the hook-B tip on the real sheet;
  - `(3π/2, ptC)`: the hook-A cap crossing on the real sheet;
  - `(5π/2, ptD)`: the hook-B cap crossing on the imaginary sheet.
- **How each piece is handled.**
  - Arc I: the twisted frame angle `AI + 2σ` lies in `(3π/2, 5π/2)` (`arcI_twist_cos_pos`), so the own sheet is
    excluded; the overlap windows are excluded because `1/4 + wtr·cos 2σ > 0`.
  - Arc III: `AI − 2σ + 4π ∈ (−π/2, π)` misses the third quadrant (`arcIII_twist_pos`).
  - Hooks: `sin 2σ = 0` pins `σ = 3π/2` or `5π/2` (`hookA_sin_pin`, `hookB_sin_pin`); on the other sheet
    `sin φ = 0` forces the tip.
- **Nonvacuity.** `ptA_mem … ptD_mem`: all four lie in `spanDomain`. The cap crossings use `shrunk_in_cap` with
  `d = 1/4 − wtr`, so `16d² ≤ 1`.
- **`twist_crossing_certificates`.** The real lifts `liftA`/`liftB` equal the actual chart pieces, have actual
  `HasDerivAt`, and match the lifted sheets at the four points. The oriented volumes are `+κH·d/4`, `+κH·d/4`,
  `−wtr/2`, `−wtr/2`, so the local signs are `+1, +1, −1, −1` and the algebraic count is 0.

## Meaning

This is the zero-framing counterpart, at the same evidentiary level, of the original's `+1, +1` (receipts 35–36).
With the boundary degree −1 (receipt 36 locally, receipt 38 globally) and the classical linking/intersection theorem
(NOT formalized), it would give `lk(ℓ₀, core) = 0`. That matches the actual coface. Not claimed: the linking theorem,
a framing integer, chirality/sign convention, or adoption of the corrected target.
