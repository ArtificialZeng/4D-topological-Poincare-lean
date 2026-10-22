# CL-ACTUAL-SINGLE-CROSSING-THICK-OVERLAP — report

- **Lane.** Claude proof engineer, contract `6e65f4bee` (`coord/lead/tasks/CL-ACTUAL-SINGLE-CROSSING-THICK-OVERLAP/TASK.md`, with `SOURCE_ANALYSIS.md`).
  Worktree `claude-q`, branch `agent/claude-q`; only the exclusive new scope `research/git_claude/actual_single_crossing_thick_overlap/` was written.
- **Status.** This is the first actual M3 thickness bridge. It is NOT M3, NOT the first-handle trace, NOT Whitney/DET and NOT cancellation.

## Existing APIs consumed (not reproved)

- `FramedSphereTransport.bandBeltTube` and `bandAttachingTube`, with their `_apply_val` and `_zero_section` laws (ALL102).
- `ActualTransverseSphereCornerChart.exists_actual_band_corner_chart`, `ActualCornerChart`, `pairedNormal` and `ambientNormal`.
- `ActualNormalTubeObstacleAvoidance.exists_uniform_normal_radius`, used once, on the PRODUCT normal variable over `S² × S²`.
- `ProperMorseHandleAttachment.handleAttaching`, `closedHandle`, `handleAttaching_value` and `CellAttachment.modelHandleMap`.
- `ActualMorseLevelSpheres.attachingTubeMap`, `attachingModelPoint` and `attachingNormalScale_sq`.
- From my `f8a6d8bd8` (common level): `zero_parallel_belt_eq`, `cornerRecenter`, `meetTransverseAt_congr_left` and, for the raw consumer, `cp2Target_holds`.

## Frozen target

`source/SingleCrossingThickTarget.lean`, frozen at `408671e41` (`TARGET_FREEZE.sha256` `fd67c995…`, Target001 exit 0). The binder is the original-band binder of `exists_actual_band_corner_chart`: SAME `D₂`, `D₃`, `h₂`, `h₃`, `B`, `t` and `ht`. The spheres are the existing whole `bandBeltSphere` (`β`) and `bandAttachingSphere` (`α`), and `T₂`, `T₃` are their full band tubes.

The definitions in the target are:
- `beltThick δ` and `attachingThick δ`: the CLOSED whole tubes `{(Tᵢ w).val | ‖w.1‖ ≤ δ}`, keeping all normal parameters and the rim.
- `narrowCell`: `(δ/r₃) • v` as a `ClosedCell 2` point.
- `thickNormal`: `δ • v` as a normal-ball point.
- `attach3δ uv = B.maps ⟨handleAttaching D₃ (u, (δ/r₃) • v), handleAttaching_value⟩`.

The ONLY extra raw inputs to CP2 are an actual meeting `h : β u = α v`, GLOBAL singleton incidence `range β ∩ range α = {β u}`, and actual `MeetTransverseAt β α u v h`. Global singleton incidence is a substantive FUTURE Whitney/DET input; it is not proved here. No desired overlap, radius, product, model or reparametrization certificate is an input.

## Proved (`source/SingleCrossingThick.lean`)

### CP1 — `narrowFaceTarget_holds`

For `0 < δ < r₃` and EVERY `uv : AttachingRegion 3 2`:
- **Face identity** (`narrow_face_eq`). `handleAttaching D₃ (u, (δ/r₃) • v) = (attachingTubeMap D₃ (δ • v, u)).val`. This identity of original formulas holds for all `v`, including the closed normal boundary `‖v‖ = 1`. Both sides are
  `χ (recombine (√(2h₃ + δ²‖v‖²) • u) (δ • v))`.
- **Lower level.** The face lies on the exact old lower level `c₃ − handleHeight D₃`.
- **Transport** (`attach3δ_eq_tube`). `attach3δ uv = (T₃ (δ • v, u)).val`, using the SAME `B`.
- **Exact image** (`range_attach3δ`). `range attach3δ = attachingThick δ`. Every rim point is hit, through the inverse `n ↦ (u, δ⁻¹ • n)`.

### CP2 — `thickOverlapTarget_holds` (with `[T2Space P]`)

The proof:
1. Builds the corner chart `C` internally: `exists_actual_band_corner_chart` at the zero belt slice, which is `β` by the supplier's zero-section law, re-centred at the actual meeting point.
2. Applies `exists_uniform_normal_radius` to `(n₂, n₃, u', v') ↦ (T₂(n₂, u'), T₃(n₃, v'))`, on `{y : E2×E2 // ‖y‖ < min r₂ r₃} × (S² × S²)`. The closed bad set is `diagonal ∩ fst⁻¹(C.source)ᶜ`. The zero section avoids it by GLOBAL singleton incidence: a coincidence `β u' = α v'` must be `β u`, which lies in `C.source`.
3. Chooses `ρ` with `ball 0 ρ ⊆ C.target`, and sets `δ = min (ε/2) (ρ/2)`.

It yields `0 < δ < min r₂ r₃` and:
- the WHOLE `beltThick δ ∩ range attach3δ ⊆ C.chart.source`;
- `closedBall 0 δ ×ˢ closedBall 0 δ ⊆ C.chart.target`;
- **`C.chart '' (beltThick δ ∩ range attach3δ) = closedBall 0 δ ×ˢ closedBall 0 δ`**. Both inclusions come from `C.coordinate_eq = pairedNormal`, which reads the literal normal parameters of `T₂` and `T₃` (`ambientNormal_tube`, `ambientNormal_of_mem`).

The output also includes CP1's face identities at this `δ`, and the chart's coordinate-plane laws for the actual `β` and `α`.

### CP3 — the first-handle trace gap (`source/SingleCrossingTrace.lean`, target frozen `c8b2af910`)

Both theorems are stated for EVERY original Morse chart, generic in `n` and `k`.

`beltGapTarget_holds` proves the precise gap:
- **Belt tube is outside the handle.** For a belt tube point `(n, v)` with `n ≠ 0`, `(beltTubeMap D (n, v)).val ∉ range (closedHandle D)`. Both model points lie in `χ.source`, so chart injectivity equates them, and positive parts then give `r‖y‖ = √(r² + ‖n‖²) > r`.
- **Upper level meets the handle only in the belt sphere.** `f (closedHandle D p) = c + r²/2 ↔ x = 0 ∧ ‖y‖ = 1`.
- **Consequence.** The full belt tube is NOT a face of the original closed handle, and `handleAdjunctionHomeomorph` cannot be applied to it.

`domeLeafTarget_holds` proves the first SAME-original-trace leaf. The domed first handle is `domeHandle D = χ ∘ domeModel D`, with `domeModel (x, y) = recombine (s • x) (√(r² + ‖s x‖²) • y)` and independent negative width `s = 2r`. Width `r` would not contain the old core, whose negative extent is `√3 r`. The proved facts:
- **Chart bounds.** `morseNorm ≤ 3r < min R smoothRadius`, so the dome lies in the chart source and in the smooth ball.
- **Embedding.** `IsClosedEmbedding` (for `T2Space`), with independently specified image `range domeHandle = χ '' domeSet`, `domeSet = {‖neg‖ ≤ s, ‖pos‖² ≤ r² + ‖neg‖²}`.
- **Containment.** `range (closedHandle D) ⊆ range (domeHandle D)`, so the whole old handle, including its core, is a marked subset.
- **Values.** The exact value formula holds. Every positive-face point (`‖y‖ = 1`) is at the belt level `c + r²/2`.
- **Belt face.** The positive face carries the literal full belt tube, in both directions: `domeHandle (n/s, v) = beltTubeMap D (n, v)`, and every `‖y‖ = 1, ‖x‖ < 1/2` point is a belt tube point.
- **Lower cap.** The old-lower set of the dome is EXACTLY the curved cap `-s²‖x‖² + (r² + s²‖x‖²)‖y‖² ≤ -2h`. It is NOT the standard face: points with `‖x‖ = ‖y‖ = 1` are not in it.

### Exact remaining leaf DAG toward the first-handle part of M3 (all OPEN unless marked)

1. **L1, PROVED here.** The domed first handle on the SAME chart (above).
2. **L2, OPEN, the hard leaf.** A SAME-W relative comparison of `oldLower ∪ range (closedHandle D)` with `oldLower ∪ range (domeHandle D)` plus its actual regular collar. It must preserve the old lower set and the vertical-side marks, and give forward/inverse seam equations.
   - **L2a.** The dome's old-lower set as a set is `domeHandle '' cap`. This follows from L1's iff and needs only packaging.
   - **L2b.** The actual collar between the upper boundary of the old handle union and the dome's positive face, inside the chart, as an interval product. The current `CommonCrossing` interface does not provide it. This is the true unprovided realization data.
   - **L2c.** The marked homeomorphism, relative to the old lower set, that takes the curved cap to the standard attaching face. No such map exists in the code yet.
3. **L3.** The transported outgoing full tube of the dome face is the SAME `B` band tube. The literal face identity is L1, and `bandBeltTube_apply_val` gives the transport; it still has to be packaged with L2.
4. **L4, OPEN.** Compatibility with the original `CommonCrossing.homeo` cell copies.
5. **L5, OPEN.** The meridian reparametrization. It uses CP2's single bidisk as the standard meridian region, toward the reference pair (`ReferencePairModel.cp3Target_holds`, `5d11ed861`).
6. **L6, INPUT.** Global singleton incidence (Whitney/DET).

## Receipts

| step | result |
|---|---|
| SingleCrossingThickTarget-001 | exit 0, frozen `408671e41` |
| SingleCrossingThick-001 | exit 0, clean log; std3 |
| GateSCT-001 | exit 1, kept: the audit passed; the raw consumer lacked the level charted-space instance for `C.chart` |
| GateSCT-002 | exit 0, kept: one `letI`→`let` linter suggestion |
| GateSCT-003 | exit 0: Thick 15 + ThickTarget 19 = COUNT 34, std3/safety; three expanded consumers, including the ORIGINAL-data consumer via `cp2Target_holds` |
| SingleCrossingTraceTarget-001 | exit 0, frozen `c8b2af910` |
| SingleCrossingTrace-001 | exit 0, clean log; std3 (scratch: one heartbeat-timeout run and elaboration fixes, outside the scope receipts) |
| GateSCT-004 | exit 0: Thick 15 + ThickTarget 19 + Trace 22 + TraceTarget 10 = COUNT 66, std3/safety; four expanded consumers, including CP3 on the actual index-2 chart of W |

## Honest scope

This produces the exact single meridian bidisk for one actual transverse crossing of the actual band spheres. It does not provide:
- **Global singleton incidence**, which is an input (Whitney/DET).
- **The first-handle trace.** CP3 PROVES that the full belt normal tube is not a face of the original `closedHandle D₂`, and gives the domed leaf L1. Leaves L2–L5 of the trace/M3 DAG above remain OPEN.
- **Remaining work.** Original-cell (`CommonCrossing.homeo`) compatibility, full M3, Whitney framing/DET, global normalization/product, and the original theorem are all separate.
