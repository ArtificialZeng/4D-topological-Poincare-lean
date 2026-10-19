# Compile and axiom receipt 43 — ActualCutGeneratorBallTube.lean (CL-ACTUAL-CUT-GENERATOR-TUBE)

- Dispatch `911eca168` with reuse correction `ecdb8c24a`; ACK `4f49f1c3f`. Exclusive new file
  `research/git_claude/shrinking/ActualCutGeneratorBallTube.lean`, 301 lines, sha256
  `3313e687b27c2a78a453087dd0656ecd5f35d99ab10d8bf562395902b7c95bfc`.
- Imports: own `ActualSignedCofaceCutBall` (receipts 41/42), canonical `Poincare4D.CutTubeBoundary` and
  `Poincare4D.CutTubeQuarterRead`. The canonical sources read were byte-compared with the bank's
  (`stable435/formal`): all identical.
- Compiler: official Lean 4.35.0 via `actual-signed-coface-build/compile.sh`. Exit 0, with no warnings.
  `compile-cuttube.txt` holds eight terminal queries, all `[propext, Classical.choice, Quot.sound]`.
- **Full owned audit:** `AuditCutTube.lean.txt` runs `Lean.collectAxioms` on every constant in the namespace,
  including the generated `_proof_n` declarations. The result is `audit-cuttube.txt`:
  `AUDIT declarations=40 nonstandard=0`.
- Grep for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by` and `extern` finds nothing; the only `choose`
  is a docstring word. No new `choose`; `ExplicitPeriodicTube.radius` and `width` stay the library's literal choices.
- **Control:** `ControlCutTube.lean.txt` makes two false claims:
  - an extra `signedSwap negative` on the local arc;
  - the outside physical normal equal to `w`.

  The compiler gives exit 1. The local `rfl` fails at line 121, the normal claim fails at line 219, and `sorryAx`
  appears in all dependents (`control-cuttube.txt`).

## Proved (definitions mention no `ballTube`/`cutTube`/`homeomorph`/`cutCrossHomeomorph`/fold)

- `collarTime b p := radialTime b (halfToShell b p).1`, the arithmetic time
  `(‖q − c‖/portRadius − 1)/(roof z − 1)` with `z = (portRadius/‖q − c‖)(q − c)` (`collarTime_formula`, `rfl`).
  It lies in `[0, 1]`; it is not assumed to be 1.
- CP1 `cutCross_lower_explicit`: for EVERY half-outside point, the cut-cross image is `outsideCrossPoint`, namely
  `(portRadius(1 + 3·collarTime)·hubDir, normal)`, through `signedSwap negative` on the left half.
- CP1 `cutCross_localLift_explicit`: the local arc is `polarMap (localCoordinates negative (longitudinal s, w.re,
  w.im))`. The sign and phase come only from `localCoordinates`; there is no extra swap.
- `cutFamily_second_quarter` and `cutFamily_third_quarter` re-expose the private `CutGeneratorFold` middle readings.
  The public `CutTubeSeamRead.cutFamily_first/last_quarter` are reused.
- CP2 `ballTube_explicit`: for ALL `(t, w) : I × NormalDisk negative`, both signs, the whole closed disk, with no
  `ha`/`hy` hypotheses:
  `ballTube negative (t, w) = radialMap normalRadius 1 (tubeCross negative t w)`.
  The four branches are `t ≤ 1/4`, `(1/4, 1/2]`, `(1/2, 3/4]` and `> 3/4`. The outside branches give the
  physical times `1/2 − 2t` and `5/2 − 2t`, with base `gamma σ w.re` and normal
  `normalRadius • exp(normalAngle negative σ w.re w.im)` (`first/lastHalfPoint_base/normal`).
- CP3:
  - `norm_explicitTubePoint`: unit norm on the whole disk, reusing `CutTubeBoundary.ballTube_mem_sphere`.
  - `explicitTubePoint_zero/one`: the whole endpoint disks are step 1b's `ballPoint negative false/true` at
    `imaginaryPoint (tubeCutDisk w).1`, `(tubeCutDisk w).2`.
  - `ballFold_explicitTubePoint`: the original phase `3/4 + t` and the original `w`.
  - `range_explicitTubePoint` and `isClosedEmbedding_explicitTubePoint`.

## Not claimed

The filled dumbbell boundary, cancellation, framing, linking, DET or CP2.
