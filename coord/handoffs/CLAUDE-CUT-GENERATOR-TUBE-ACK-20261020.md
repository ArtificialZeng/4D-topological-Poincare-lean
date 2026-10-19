# ACK — CL-ACTUAL-CUT-GENERATOR-TUBE (dispatch `911eca168`, reuse correction `ecdb8c24a`)

- Owner: Claude, branch `agent/claude`, continuing after `7ab8d85b` / `9a9fa310` (receipt 42). No full-project
  reread.
- Exclusive new file: `research/git_claude/shrinking/ActualCutGeneratorBallTube.lean`. Build:
  `actual-signed-coface-build/compile.sh` (official Lean 4.35.0, own objects prepended). No edit of any frozen or
  canonical source.
- **Reuse, not reproof.** `CutTubeBoundary.ballTube_mem_sphere`, `ballTube_boundary_formula`, and the public
  `CutTubeSeamRead` quarter and end readings (`cutFamily_first_quarter`, `cutFamily_last_quarter`,
  `cutTube_end_read`, `cutTube_end_physical`, `sphereTube_end_chart`) are used as they are. Only the middle-quarter
  bookkeeping is exposed locally, because the `CutGeneratorFold` quarter lemmas are private.
- **Checkpoints.**
  - CP1: the explicit raw lower/collar cross point `outsideCrossPoint`, with the arithmetic `collarTime` from the
    radial inverse (not 1 inside the arc), and the local arc `localTubeCross = polarMap ∘ localCoordinates` (no extra
    `signedSwap`).
  - CP2: the four-quarter raw `tubeCross` and `ballTube_explicit`, whose definition does not mention
    `ballTube`/`cutTube`/`homeomorph`/`cutCrossHomeomorph`.
  - CP3: norm 1 on the whole closed disk; whole-endpoint agreement with step 1b `ballPoint`; the original folded
    phase `3/4 + t`.
- Kept literal: the sign, the phase, the original path speed and quarter times (outside physical times
  `1/2 − 2t`, `5/2 − 2t`), and the whole normal disk. The outside physical normal is
  `normalRadius • exp(normalAngle …)`, not `w`. No new `choose`.
- Parked, not started: a boundary-level CP2 criterion (FramedFaceStatement from a homeomorphism of the intrinsic
  boundary of the filled handle). It is offered later as part of the filled-boundary consumer signature, not done
  in parallel.
