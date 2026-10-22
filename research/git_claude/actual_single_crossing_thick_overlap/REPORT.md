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

## Receipts

| step | result |
|---|---|
| SingleCrossingThickTarget-001 | exit 0, frozen `408671e41` |
| SingleCrossingThick-001 | exit 0, clean log; std3 |
| GateSCT-001 | exit 1, kept: the audit passed; the raw consumer lacked the level charted-space instance for `C.chart` |
| GateSCT-002 | exit 0, kept: one `letI`→`let` linter suggestion |
| GateSCT-003 | exit 0: Thick 15 + ThickTarget 19 = COUNT 34, std3/safety; three expanded consumers, including the ORIGINAL-data consumer via `cp2Target_holds` |

## Honest scope

This produces the exact single meridian bidisk for one actual transverse crossing of the actual band spheres. It does not provide:
- **Global singleton incidence**, which is an input (Whitney/DET).
- **The first-handle trace.** The full belt normal tube is NOT a face of the original `closedHandle D₂`, so its identification with the first-handle-plus-regular-collar free face is a separate marked trace construction; see CP3.
- **Remaining work.** Original-cell (`CommonCrossing.homeo`) compatibility, full M3, Whitney framing/DET, global normalization/product, and the original theorem are all separate.
