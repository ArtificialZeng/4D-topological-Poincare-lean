# CL-ACTUAL-RELATIVE-MARKED-TRACE — report

- **Lane.** Claude proof engineer, contract `99bf4bc3f` (`coord/lead/tasks/CL-ACTUAL-RELATIVE-MARKED-TRACE/TASK.md`; root source analysis `codex-desk/research/git_codex/native_handle_next_leaf/MARKED_TRACE.md`).
  Worktree `claude-q`, branch `agent/claude-q`; only the exclusive new scope `research/git_claude/actual_relative_marked_trace/` was written.
- **Status.** This is the relative collared trace comparison over the EXISTING whole crossing. It is not M3, not a cancellation, and not the original theorem.

## Existing producers consumed (not rebuilt)

- **The whole crossing.** `ControlledAllStrataAttachment.exists_actual_relative_all_cell_attachment` gives `E`, `e = P.trans e0` and `a = (A.cut.unionHomeomorph).trans e`, with their exported deep-cut, lower-copy, cell-copy and end laws.
- **The SAME `B`.** `FramedSphereTransport.exists_original_morse_framed_band_transport` produces it; it is used through its `B.dynamics` (`SmoothRegularFlow`: complete smooth flow, value law, additivity, end preservation) and `B.maps`/`apply_flow`.
- **The dome.** `SingleCrossingThickOverlap.domeLeafTarget_holds` (`89b3833f0`): the literal dome face `domeHandle D₂ (domeBeltSource D₂ w) = beltTubeMap D₂ w`.
- **Original data.** `ActualIsolatedCriticalValueGap.original_bottom/top_restriction_eq`, `beltTubeHomeomorph`, `isOpen_beltTubeSet`.

## Frozen target

`source/RelativeMarkedTraceTarget.lean`, frozen at `28d722b44` (`TARGET_FREEZE.sha256` `5c6dd569…`, Target001 exit 0). No desired homeomorphism, trace chart, marking or isotopy certificate is an input.

## Proved (`source/RelativeMarkedTrace.lean`)

### CP1 — `relativeCollarTarget_holds` (any SAME `B` with `lo < ℓ − ε < ℓ < s < hi`)

`ψ = collarHomeo B : {g ≤ ℓ} ≃ₜ {g ≤ s}`, where `s = c₂ + r²/2` is the dome-face level. It is built ONLY from `B.dynamics.flow` and the explicit mutually inverse piecewise-affine height maps `collarLift`/`collarDrop`:
- `ψ x = flow x (g x − Λ(g x))` and `ψ⁻¹ y = flow y (g y − Λ⁻¹(g y))`, with `g (ψ x) = Λ (g x)`;
- **identity on the deep part** `g ≤ ℓ − ε`, in both directions;
- **keeps every normal parameter** on the collar: `faceProjection B s (ψ x) = faceProjection B s x` (same flow line);
- **both physical ends** preserved, in both directions;
- **face laws**: `ψ (B.maps s ℓ (beltTubeMap D₂ w)) = beltTubeMap D₂ w` and `ψ⁻¹ (beltTubeMap D₂ w) = B.maps s ℓ (beltTubeMap D₂ w)`, for EVERY `w` (all normal parameters and rim directions).

`OpenFaceCollar` gives an actual OPEN collar of the dome face: `faceCollar : BeltTubeDomain D₂ × Ioo lo hi ≃ₜ collarSet`.
- **Forward map.** `(w, τ) ↦ flow (beltTubeMap D₂ w) (s − τ)`, with `g = τ`.
- **Inverse.** Read off by `beltTubeHomeomorph` of the level-`s` projection.
- **Openness.** `collarSet = g⁻¹(Ioo lo hi) ∩ faceProjection⁻¹(V)` is open in `W`.
- **Dome face.** At height `s` the collar is the literal dome face.

### CP2 — `relativeMarkedTraceTarget_holds` (from ORIGINAL data)

**Inputs.** `A₀ : OriginalMorseData`, the crossing data `F`, `RegularEndpoints` and `c ∈ allCriticalValues F`, the original index-2 chart `D₂` at the SAME `c`, the raw `AdjacentGap c c₃`, and `s < c₃`.

**The crossing.** The EXISTING crossing `a` is taken with `η = r²`, so `ℓ = c + b/4 < s`.

**The SAME `B`.** The band `[c + b/8, (s + c₃)/2]` is regular by the gap. From it, ONE `B` is produced, also carrying `HasBandBeltFramedTransport B D₂` at the band top.

**The trace `H = a.trans ψ : A.cut.adjunction ≃ₜ {g ≤ s}`**, with `ε = b/16`. It satisfies:
- `H z = ψ (a z)`;
- **deep fixing**: `H (lowerCopy x) = x` whenever `g x ≤ c − b`;
- **cell copies**: `H (cellCopy q) = ψ (e (allCellMap q))`;
- **outgoing face, both directions**:
  - `H (a⁻¹ (B.maps s ℓ (beltTubeMap D₂ w))) = beltTubeMap D₂ w`;
  - `H⁻¹ (beltTubeMap D₂ w) = a⁻¹ (B.maps s ℓ (beltTubeMap D₂ w))`;
- **literal dome face**: `domeHandle D₂ (domeBeltSource D₂ w) = beltTubeMap D₂ w`;
- **ends** agree with those of `a`;
- plus the crossing's own exported laws and the open face collar.

The whole old lower set and the whole old handle are NOT required to be fixed. Only the quantitative deep cut is.

## Receipts

| step | result |
|---|---|
| RelativeMarkedTraceTarget-001 | exit 0, frozen `28d722b44` |
| RelativeMarkedTrace-001 | exit 0, clean log; std3 |
| GateRMT-001 | exit 0: Trace 54 + TraceTarget 18 = COUNT 72, std3/safety; three expanded consumers, including the ORIGINAL-data consumer |

**Environment.** This scope's LEAN_PATH is the thick-overlap path with own objects prepended. It already contains the codex `controlled_all_strata_attachment` and `actual_joint_deep_transport` objects. Some shared modules (`CappedBoundary`, `ActualProperCobordism`, …) resolve to re-export shims in this path and to full builds in the crossing's own environment. I checked that the key constants (`CappedCylinder`, `bottom`/`top`, `cappedChartedSpace`, `isManifold_capped`, `nativeModel`, `JointFamily`, `CutFamily`, `JointRoundings`) have IDENTICAL type and value hashes under both paths. The joint import also elaborates without duplicate declarations.

## What is still open (exact)

The source-side outgoing marking of `H` is `a⁻¹ (B.maps s ℓ (beltTubeMap D₂ w))`. It is defined through the crossing's own inverse applied to the collar coordinates, which come from the dome face and the SAME `B` before `H` is built. It is NOT yet identified with the cut cells' OWN free-face coordinates, i.e. `cellCopy (.inl p) q` with `q` in the belt region of `StandardHandle 2 3`. That identification is the E/P-versus-B marking compatibility; see CP3 below.
