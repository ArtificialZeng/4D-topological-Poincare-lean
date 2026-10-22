# CL-ACTUAL-SEAM-WORKING-NULLITY (author report)

ACK (2026-10-23): Claude proof engineer (LEAD-011), branch `agent/claude`, exclusive new scope
`research/git_claude/actual_seam_working_nullity/`. Contract: integration `1cf24d6c0`
(`coord/lead/tasks/CL-ACTUAL-SEAM-WORKING-NULLITY/TASK.md`), frozen specification `fb91fee87`. Nothing has been pushed
or independently reviewed. The final original theorem remains INCOMPLETE.

## Status

| Frozen target | Proof | Content |
|---|---|---|
| `pushOffInteriorTarget` | `pushOffInterior_holds` | For any `n` (including `0`), sign, source point `x` and normal `w` with `‖x‖ < outerRadius n` and `‖w‖ < normalRadius`, the ORIGINAL `jointPush sign (x, w)` lies in `blockInterior sign` |
| `depthTwoContractionInSeamTarget` | `depthTwoContractionInSeam_holds` | For original `T`, `v` and a depth-two child `u` of `v`, the FIXED `depthTwoRadial` lies in the SAME `saSet T v` at every time. The witness `F : C(I × loopCircle, saSet T v)` has the literal formula, the ORIGINAL corrected `depthTwoLoop` at time zero and a constant endpoint at time one |
| `originalMarkedCutNullityGoal` | — | **OPEN.** Not claimed |

The target is `source/SeamNullityTarget.lean`, a byte-for-byte copy of the dispatch packet (sha256 `0bd89d23…31de`). It
was frozen (`TARGET_FREEZE.sha256`, commit `07b6091c3`) before any proof. Rebuilt here as `SeamNullityTarget-001`, its
`.olean` (`783dc84f…`) and log (`1afea5a4…`) hashes equal the packet's own receipt.

The gate `AuditSeamNullity-001` passes:
- 19 owned declarations: `SeamNullityTarget` 5 and `SeamNullity` 14, including the generated `_proof_1` details;
- every one is std3 (`propext`, `Classical.choice`, `Quot.sound`), with no axioms and nothing unsafe, partial or
  implementedBy;
- no owned declaration consumes the old complement-valued `depthTwoLoop_null`;
- the origin of every consumed original declaration is checked, and the frozen types are exact;
- two literal raw consumers pass:
  - `exact_raw_pushOff_interior`, stated as off the ORIGINAL `boundarySet`;
  - `exact_raw_depth_two_contraction`: ONE open `W` with the `C^∞` interior half-space atlas `saFamily`, and `F` into
    that SAME `W`. It is stated with the literal `jointPush (shrinkSource …, shrinkNormal …)` formula, the time-zero
    value `outerMark (markingTwist (circleCoordinate.symm (faceTheta + θ), longitudeNormal))` and a constant endpoint.

## Proofs

**Leaf 1.** `jointPush` is definitionally `pushOff`, pasted on the ORIGINAL closed source pieces (`source_cases`):
- outer piece (`pushOff_on_outerPiece`): an outside point. `outsideInclusion_interior_iff` is exactly the two strict
  bounds.
- hole piece of port `(k, b)` (`pushOff_on_holePiece`): a local sheet point. By `localSheet_realization` its
  realization is `(z, w)` for `b = false`, or `signedSwap (z, w) = (planeTwist w, planeTwist z)` for `b = true`. By
  `norm_planeTwist` one realization coordinate has norm `‖w‖ < normalRadius` for either sign, and
  `localInclusion_interior_iff` needs only one.

`n = 0` needs no positive-kink premise: there are no hole pieces.

**Leaf 2.** `depthTwoRadial` is unchanged, with `quotient`, `markingTwist` and every parameter original:
- **`t = 0`** (`depthTwoRadial_zero`, from `pushOff_outerCircle`): the value is the ORIGINAL `depthTwoLoop`, that is
  `correctedMark (circleCoordinate.symm (faceTheta + θ), longitudeNormal)`. Its normal has norm
  `meridianRadius = normalRadius / 2` (`markingTwist_norm`). So `seam_mem_saSet` (the full-circle seam coverage of the
  atlas) places it in `saSet T v` at every angle, including both former junctions.
- **`t > 0`** (`depthTwoRadial_interior`): the source radius is `(1 − t) · outerRadius < outerRadius`, and the normal
  norm is `(1 − t) · meridianRadius < normalRadius`. Leaf 1 gives a non-boundary point of the child block `u`, which
  is a child-interior point of the footprint. This includes `t = 1`, where both coordinates are zero.
- Low-spine avoidance at all times: `depth2_mem`.
- `F` is the literal map, continuous in the subtype topology from `continuous_shrinkSource`, `continuous_shrinkNormal`,
  `continuous_depthTwoMark` and `jointPush.continuous`. The endpoint calculations repeat those of `depthTwoLoop_null`.
  The old existential null homotopy is NOT used or recast (gate check).

## True remaining topological obligations (nothing below is claimed)

1. **`originalMarkedCutNullityGoal` (OPEN, frozen in `SeamNullityTarget.lean`).** For every `T` with no terminal
   vertices, `v`, `j` and `β`, the marked cut loop `z ↦ innerTorPoint T v j (z, β)` needs a null homotopy
   `H : C(I × Circle, saSet T v)` in the SAME footprint. The two leaves give only the depth-two child-longitude
   contraction inside `W`. Per the task's stopping boundary, the old route does not stay in `W`:
   - `CoordinateLoops.wLoop_null_base → lemma41_meridian_filling` enters the depth-zero parent
     (`LongitudeNull.longitudeAt`). `saSet T v` has no depth-zero charts; the depth-0↔1 seam is still open, item 1d of
     the atlas report.
   - the face torus `childTor` of the `child_lineLoop_null` route lies on the physical boundary, which is not in `W`.
   - So a same-`W` route still needs either:
     - a free homotopy carrying the child line loops off the boundary into `W`, plus a basepoint track; or
     - boundary/corner and depth-0 charts enlarging `W`, which must also be proved compatible.
2. **`nativeCutNullityGoal` (OPEN).** Once item 1 is supplied, the native cap is the genuine consumer through the
   already compiled adapter (`NativeCapCompatibility-002`: `JFour = 𝓡∂4`, `ICoord = 𝓘(ℝ, ℂ × ℂ)`, equal annuli,
   `T2Space (saSet T v)`, type-correct `cutLoop ⊤ (saMarkedChart …)` at `ε = 1/64`). The adapter is not redone here.
3. No full smooth atlas, immersed compression sphere, pair separation, framing, infinite Casson standardness, DET or
   Poincaré claim.

## Commits and receipts

| Commit | Content |
|---|---|
| `07b6091c3` | ACK; target frozen byte-for-byte (`TARGET_FREEZE.sha256`); environment |
| `c42c3d0e9` | `SeamNullity`: both leaves proved |
| `9b8155f48` | `AuditSeamNullity`: gate over 19 declarations; two raw consumers |
| this commit | This report and `MANIFEST.json` (sha256 bindings of sources, objects, logs, receipts, environment) |

| Receipt | Exit | Notes |
|---|---|---|
| `SeamNullityTarget-001` | 0 | Frozen target; olean and log hashes equal the dispatch packet receipt. |
| `SeamNullity-001` | 0 | Both leaves; empty log. |
| `AuditSeamNullity-001` | 0 | Prints `PUSHOFF_INTERIOR_AND_DEPTH_TWO_CONTRACTION_IN_SEAM_PROVED_EXACT_FROZEN_TYPES`, `ORIGINAL_MARKED_CUT_NULLITY_AND_NATIVE_CUT_NULLITY_GOALS_OPEN_NOT_CLAIMED`, `SEAM_NULLITY_ALL_OWNED_STD3_SAFETY_PASS` and `SEAM_NULLITY_EXACT_RAW_CONSUMERS_PASS`. |

All builds use official Lean 4.35.0 through `environment/build.py`, under the self-watchdog. The `LEAN_PATH` is this
scope's objects followed by the sealed `actual_three_stage_smooth_atlas` path verbatim, read-only, with no dependency
rebuild. Development used a scratch probe with the same binary and `LEAN_PATH`. It produced no receipts. Its only
failure was the raw consumer's `⊤`/`∞` smoothness index, caught by the gate as `sorryAx` before the official build.
