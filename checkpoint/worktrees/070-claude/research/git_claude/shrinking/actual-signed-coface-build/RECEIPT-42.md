# Compile and axiom receipt 42 — ActualSignedCofaceCutBall.lean (cut-ball route, step 1b: the feet)

- Claim `3dfab92b` (step 1b extension of claim `e3512ea7`). It extends the cut-collar calculation root asked to
  preserve (`ff18a400`), as part of the retained cut-ball positive route (`669feb95`). Same file and namespace; no
  new module.
- Source: `research/git_claude/shrinking/ActualSignedCofaceCutBall.lean`, 454 lines, sha256
  `12ee21598a5fb2d7406dcb156d76c957148a9674eec05f9f2719b075b6e46b4b`. Imports are unchanged (canonical
  `Poincare4D.CutParentBall` and `…FiniteCancellation.FiniteSingleCancellation`).
- Compiler: official Lean 4.35.0 via `actual-signed-coface-build/compile.sh`. Exit 0, with no warnings.
  `compile-cutball-feet.txt` holds seven terminal queries, all `[propext, Classical.choice, Quot.sound]`.
  Grep for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by` and `extern` finds nothing.
- Control: `ControlCutBall-feet.lean.txt` claims that the foot `ballCocore negative b p` is the explicit point on the
  WRONG side, `ballPoint negative (!b) (i y) v`. The compiler gives exit 1 with a type mismatch, and `sorryAx`
  appears in `ballCocore_eq` and `norm_ballCocore` (`control-cutball-feet.txt`).

## Proved (explicit; still no `choose` in the chain)

- `roof_of_exit`: the roof formula `roof b z = ‖q − c‖/portRadius` holds at EVERY half-region point `q` from which
  the collar ray `c + λ(q − c)`, `λ > 1`, leaves the half region (`c` = hole centre, `z` = the port point on that ray).
- `exit_cut`: on the cut segment `Re q = 0` the ray leaves by the side condition, since
  `Re(λq + (1−λ)c) = (1−λ) Re c` has the wrong sign. `dist_center_ge_one_of_re` gives `‖q − c‖ ≥ 1` there.
- `homeomorph_of_time_one`: the exact cut-ball image of any half-outside point with collar time 1 is
  `ballPoint negative b q v`. This generalizes `homeomorph_outer`. `norm_ballPoint'` and `crossGauge_crossPoint'`
  are the general versions.
- `collarTime_foot`: the foot points `(i y, v)`, `y ∈ [−3, 3]`, have collar time exactly 1.
- `ballCocore_eq`: **the library's feet** `CutParentBall.ballCocore negative b (y, v)` are exactly the explicit
  sphere points `ballPoint negative b (i y) v`. `norm_ballCocore`: these are unit vectors.
- `feet_fold` and `ballFold_feet_explicit`: the fold identifies `ballPoint negative false (i y) v` with
  `ballPoint negative true (i y) v`, as an explicit pointwise statement.

Together with receipt 41, the whole roof of the cut parent (the outer torus `|q| = 3` and the two feet `Re q = 0`)
now has the single explicit formula `ballPoint`, with `dir = (q − c)/‖q − c‖`. Each piece lies on the right Hopf
solid torus of the sphere for its half: `{|z₁| = 1}` (b = false) or, after `signedSwap`, `{|z₂| = 1}` (b = true).

## Not claimed

The child coface in this picture, the cut generator tube formula (step 2), the dumbbell cancellation (steps 3–4),
an explicit filled boundary, a corrected CP2, or linking.
