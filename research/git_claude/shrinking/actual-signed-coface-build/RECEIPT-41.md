# Compile and axiom receipt 41 — ActualSignedCofaceCutBall.lean (cut-ball route, step 1)

- Claim `e3512ea7`. This is the cut-collar calculation root asked to preserve (`ff18a400`), part of the retained
  cut-ball positive route (`669feb95`).
- Source: `research/git_claude/shrinking/ActualSignedCofaceCutBall.lean`, 240 lines, sha256 `9ecece052cb6f925b4e5533d64b65d20401ae420f6fe742c57b679f9fdcf5383`. Imports:
  canonical `Poincare4D.CutParentBall` and `…FiniteCancellation.FiniteSingleCancellation`.
- Compiler: official Lean 4.35.0 via `actual-signed-coface-build/compile.sh`. Exit 0, with no warnings.
  `compile-cutball.txt` holds three terminal queries, all `[propext, Classical.choice, Quot.sound]`.
- Control: `ControlCutBall-time.lean.txt` claims the collar time of an outer point is 0. The compiler gives exit 1,
  and `sorryAx` appears (`control-cutball-time.txt`).

## Proved (explicit; no `choose` anywhere in the chain)

- `roof_outer`: for `|q| = 3` on side `b`, the collar ray from the hole centre `c` leaves the half-disk exactly at
  `q`, so `roof = ‖q − c‖/portRadius`. The upper bound uses the reverse triangle inequality
  `‖λq + (1−λ)c‖ ≥ 2λ + 1 > 3` for `λ > 1`.
- `collarTime_outer`: the collar time is exactly 1.
- `cutCross_outer`: the extended-cross image is `(dir, v)` on the right half, or `signedSwap (dir, v)` on the left,
  with `dir = (q − c)/‖q − c‖`.
- `crossGauge_crossPoint`: the cross gauge there is 1.
- `homeomorph_outer`: the EXACT cut-ball image of `outerMark (q, v)` is
  `ballPoint = ‖coordinates p‖⁻¹ • coordinates p`, a unit vector (`norm_ballPoint`).
- `ballFold_outer`: folding the explicit point returns `outerMark (q, v)`.
- `ballFold_actualCorrected`: for the ACTUAL one-kink parent of `ArbitraryFinite`, the corrected outer mark at
  `a` (the points pinned by `finitePair_outer`) is carried by the explicit `SingleKink.homeomorph` to the fold of the
  explicit sphere point at `outerCoordinates (markingTwist a)`.

## Not claimed

The child coface in this picture, the dumbbell cancellation, an explicit filled boundary, a corrected CP2, or linking.
