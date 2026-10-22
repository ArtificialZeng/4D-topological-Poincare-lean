# CL-ACTUAL-POINTWISE-MARKED-CROSSING — report

- **Lane.** Claude proof engineer, contract `4be76998a` (`coord/lead/tasks/CL-ACTUAL-POINTWISE-MARKED-CROSSING/TASK.md`). Worktree `claude-q`, branch `agent/claude-q`, exclusive scope `research/git_claude/actual_pointwise_marked_crossing/`. Every other scope was only imported.
- **Result.** Both frozen raw targets are **PROVED**, std3 only:
  - CP1 `pointwiseParameterTarget_holds`;
  - CP2 `pointwiseMarkedCrossingTarget_holds`.

  The targets were frozen at `ad9218a45` (`source/PointwiseCrossingTarget.lean`, sha256 `f9bcd779…`, re-checked after the proof). The proof commit is `a662acdb6`.

## Exact constants (read from the actual proof, not guessed)

| quantity | value | source |
|---|---|---|
| `ε = (A.qI p).ε` | `b/4` | `(A.ratiosI p).1` |
| `r² = (A.qI p).r²` | `b/4` | `(A.ratiosI p).2.1`, `r = √b/2` |
| `κ = √(2ε + r²)` | `√(3b/4)` | `κ² = 2ε + r²` |
| `2ε` | `b/2` | |
| source level of `homeo` | `c + ε = c + b/4` (= `CommonCrossing.upperCut`) | `normalizedFamily_one`, `endpoint_level` |
| target level of `H` | `s = c + r(D₂)²/2` | `collarLift_ell` |

The contract's guess `ε = b/8` is **not** the actual value. The positive radius² at the outgoing level is `κ²‖x‖² + b/2 = 3b/4 · ‖x‖² + b/2`.

## Checkpoints

### Index transports (`PointwiseCrossingTarget.lean`)

- `negTransport hk2 = T₂ : ℝᵏ ≃ₗᵢ ℝ²` and `posTransport hk2 = T₃ : ℝ⁵⁻ᵏ ≃ₗᵢ ℝ⁵⁻²` are Mathlib `piLpCongrLeft` along `finCongr`.
- Both are kept explicitly in every law.
- `recombine hk x y = recombine two_le_five (T₂ x) (T₃ y)` holds by `subst` (`recombine_transport`, `chart_transport`).

### CP1 — parameter homeomorphism and pointwise intertwining

- **`freeFaceParameter F c p hk2 hκ`.** A genuine `Homeomorph` from the FULL original `cutFreeFace F c p` (rim `‖y‖ = 1`, every disk parameter `‖x‖ ≤ 1`, including `x ≠ 0`) onto `closedBall (0 : ℝ²) κ × S²`.
  - Forward: `Θ(x, y) = (κ • T₂ x, T₃ y)`.
  - Inverse: `Θ⁻¹(n, y) = (κ⁻¹ • T₂⁻¹ n, T₃⁻¹ y)`.
  - Both equations hold by `rfl`.
- **`belt_intertwining`.** Through the SAME-chart radial law of the L4 band `B`, the radial free-face point of parameter `(x, y)` maps to `beltTubeMap D₂ (κ • T₂ x, T₃ y)`.
- **`pointwiseParameterTarget_holds`.** The UNCHANGED retained `ActualTubeStatement` (`c6fe32ba7`) holds with every old law: `S, E, e, a, B, ψ, H`, the collar laws, the closed embedding and the CP1 normal coordinates. Its conclusion is the unconditional correction plus `ParameterIntertwining`:
  - for every `q` and every belt-tube parameter `w` with the coordinates of `Θ q`, `H (cellCopy q) = beltTubeMap D₂ w`.

### CP2 — the SAME actual crossing as `CommonCrossing F c η`

`pointwiseMarkedCrossingTarget_holds`, for every `η > 0`:

- **Scale.** ONE radial suspension `S` (`radialSuspensionTarget_holds`) at scale `min η r(D₂)²`. No old handle is shrunk silently: the target outputs both `C.ρ ≤ η` and `C.ρ ≤ r(D₂)²`. The second is needed for `κ < r(D₂)`.
- **The crossing.** `C.homeo = a = e0 ∘ P ∘ cut` for THIS `S`, stated in the target: `(C.homeo z).val = S.endpointHomeomorph (P (cut z)).val`.
  - `deep` is `halowerfix`.
  - `ends` is re-derived for THIS `S`, from `S.endpointHomeomorph_ends`, `controlledAllStrataPastingHomeomorph_ends_iff` and `CutFamily.unionHomeomorph_trace`. This follows the pattern of `exists_actual_relative_all_cell_attachment`.
  - No arbitrary old `CommonCrossing` (for example from `exists_common_crossing`) is claimed to agree with it.
- **Before absorption.** For every `q` in the cut free face, `homeo (cellCopy q)` is at level `c + b/4` and equals
  - in the original chart: `(A.DI p).χ (recombine hk (√(3b/4) • x) (√(3b/4‖x‖² + b/2) • y))`;
  - in the index-two chart: `D₂.χ (recombine two_le_five (√(3b/4) • T₂ x) (√(3b/4‖x‖² + b/2) • T₃ y))`;
  - with the SAME chart, `(A.DI p).χ = D₂.χ`.
- **One band transport.**
  - `B` on `[c + b/8, (s + c₃)/2] ⊆ (c, c₃)`, with `HasBandBeltFramedTransport` and `OpenFaceCollar`.
  - `ψ` with `CollarLaws`, and `H = ψ ∘ homeo`.
  - `H` fixes the deep cut, and the ends of `H` match those of `homeo`.
- **After absorption.** `H (cellCopy q) = B.flow (homeo (cellCopy q)) (c + b/4 − s)`, at level `s`, and it equals `beltTubeMap D₂ (√(3b/4) • T₂ x, T₃ y)` for every matching `w`. Also `freeFaceLevelImage C.scales H p = domeSubtube D₂ κ`.
- **CP1 and the correction for the SAME data.** `ParameterIntertwining` for this `H`, and `UnconditionalCorrection` (with `J`) for `C.ρ, C.scales, B, D₂, b/16, H`.

## Gate and receipts (official Lean 4.35, `environment/build.py`)

| receipt | result |
|---|---|
| `PointwiseCrossingTarget-001` | exit 0, frozen target |
| `PointwiseCrossing-001` | exit 0, zero warnings |
| **`GatePC-001`** | **exit 0, ALL145**, std3, zero warnings |

GatePC-001 audits every declaration, including 59 private or generated ones, and throws on any axiom outside std3, owned axiom, or unsafe/partial/implementedBy. Per-module counts:

| module | declarations |
|---|---|
| PointwiseCrossingTarget | 14 |
| PointwiseCrossing | 27 |
| RadialBandTarget | 4 |
| RadialBand | 41 |
| RadialSuspensionTarget | 6 |
| RadialSuspension | 51 |
| FreeFaceLevelIsotopy | 2 |

The five predecessor modules are re-audited in this environment. GatePC also contains the expanded ORIGINAL-data consumer. From `A₀, F`, the endpoints, `c`, the gap, `p` with `k = 2` and any `η > 0`, it gives:
- ONE `CommonCrossing F c η` with `ρ ≤ η` and `ε = b/4`;
- the level `upperCut` for the free face, and the exact before-absorption point;
- `B`, `H` and `Θ` with, for EVERY `w ∈ closedBall 0 κ × S²`:
  - `H (cellCopy (Θ⁻¹ w)) = beltTubeMap D₂ w`;
  - `H (cellCopy (Θ⁻¹ w)) = B.flow (homeo (cellCopy (Θ⁻¹ w)))`.

**Failures.** No official build failed, so `build/` has no failure log. Scratch probes, with the same lean and LEAN_PATH and no receipt, hit two elaboration errors in the continuity proofs of `Θ`, both fixed before the first official build:
- a typeclass instance stuck on the `cellSpace` product;
- a `continuous_const.smul` shape mismatch.

**Environment and pins.**
- `environment.json` is the exact LEAN_PATH of `actual_free_face_level_isotopy` with this scope's objects prepended. It already contains every entry of Codex `actual_finite_common_critical_attachments`.
- Consistency check: 6679 of the 6700 modules in the `CommonCrossingProducer` closure resolve to byte-identical oleans. The other 21 resolve to re-export stubs whose 207 public constants have identical type and value hashes; only one private name is mangled differently.
- `SUPPLIER_PINS.json` pins the consumed objects, the read sources and the foreign worktree heads.

## Precise missing DAG toward two-critical M3 (NOT claimed)

Notation: `p₂` is this index-2 point at `c₂ = c`, and `p₃` is the index-3 point at `c₃` across the adjacent gap `G`. Write `s = c₂ + r(D₂)²/2 < c₃`.

**N1 — DONE (this contract).** `C₂ : CommonCrossing F c₂ η₂` has:
- the pointwise free-face law before and after ONE `B₂`;
- `H₂` with `freeFaceLevelImage = domeSubtube D₂ κ₂`;
- `Θ₂` and the correction `J₂`.

The belt sphere of `p₂` is `{n = 0} × S²` inside this dome tube.

**N2 — missing: the index-3 incoming law.** `C₃ : CommonCrossing F c₃ η₃` built from ONE suspension `S₃`, with a POINTWISE law for the attaching side of the index-3 cell:
- the image of `allCellMap` on `∂D³ × D²` (the lower face, at the lower cut `c₃ − b₃/4`) in the SAME chart `D₃ = indexThreeChart`, as an explicit radial point;
- this is the lower-side analogue of `radialSuspensionTarget` and `free_image_iff`, with the roles of the negative and positive coordinates swapped.

Not proved here.

**N3 — missing: two-critical CommonCrossing compatibility.**
1. Choose `η₃ ≤ c₃ − s`, so that `b₃ ≤ ρ₃ ≤ η₃`. The deep law of `C₃` (`g ≤ c₃ − b₃`) then fixes the whole level-`s` dome tube pointwise. This is an explicit `η` choice; Lean already has this property for `C₃` once N2 exists.
2. ONE regular band transport on `[c₂ + b₂/8, c₃ − b₃/2]` must carry `H₂`'s level `s` to the lower cut of `C₃`.
   - The band `B₂` of this contract only reaches `(s + c₃)/2`.
   - The two existential bands (`B₂` here, and whatever N2 uses) must NOT be asserted equal. Either build ONE band on the union with the same-chart radial law (`radialBandTarget_holds` is generic in `lo`/`hi`, so it can be re-run on the larger band), or prove the composition law for the two flows.
3. The composite homeomorphism `lower ∪ cell₂ ∪ cell₃ ≃ₜ {g ≤ c₃ + b₃/4}` must be stated and proved from `C₂`, the gap band and `C₃`, with both pointwise laws.

**N4 — missing: the meridian reparametrization.**
- Given ONE transverse incidence point `y₀ ∈ S²` of the descending 2-sphere of `p₃` (flowed down to level `s`) with the belt sphere `{0} × S²` of `p₂`, we need an isotopy of level `s`, fixed off a neighbourhood of `domeSubtube D₂ κ₂`.
- It must carry the descending sphere's intersection with the dome tube onto the meridian disk `{‖n‖ ≤ κ₂} × {y₀}`, in the coordinates `Θ₂` of this contract.
- That matches the reference pair model (`reference_23_pair_model`). `Θ₂` and the before/after laws are the coordinates N4 needs; the isotopy itself is not constructed.

**N5 — global INPUT, not proved: Whitney/DET singleton incidence.** It requires a geometric intersection number of exactly one between the belt sphere of `p₂` and the descending sphere of `p₃`. This is the Freedman/Casson-handle input. It is NOT assumed anywhere in this scope. In particular, no global singleton incidence enters any target.

**N6 — not claimed.** M3 cancellation of the `(p₂, p₃)` pair given N2–N5, and the original theorem.

## Discipline

- No push.
- No foreign file edited.
- No model or session started.
- Earlier frozen targets are unchanged: `cb76591b…`, `adf11d5f…` and `TubeCorrectionTarget` (re-checked).
- No crossing, homeomorphism, trace, marking, isotopy, correction, flow or radial law is an input of either target.
