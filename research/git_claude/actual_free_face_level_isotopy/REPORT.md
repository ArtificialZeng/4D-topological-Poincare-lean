# CL-ACTUAL-FREE-FACE-LEVEL-ISOTOPY — report

- **Lane.** Claude proof engineer, contract `7028a9838` (`coord/lead/tasks/CL-ACTUAL-FREE-FACE-LEVEL-ISOTOPY/TASK.md`), with the root route documents `GEOMETRIC-DIAGNOSIS.md`, `RADIAL-SUPPLIER.md`, `SUPPLIERS.md`, `RELATIVE-SPATIAL-SUPPLIER.md` and `AUTONOMOUS-COMPACT-SUPPLIER.md`. Worktree `claude-q`, branch `agent/claude-q`, exclusive scope `research/git_claude/actual_free_face_level_isotopy/`. Earlier scopes and all other authors' scopes were only imported.
- **Result.** The UNCHANGED original raw consumer `Poincare4D.ActualTubeCorrection.fullTubeCorrectionTarget` (frozen at `c6fe32ba7`, hash `17c301cb…` re-checked) is **PROVED**: `Poincare4D.ActualFreeFaceLevelIsotopy.fullTubeCorrectionTarget_holds`, std3 only.
- **What this closes.** L2c-ii, the deep-fixed free-face tube correction, for the ACTUAL index-two point (`k(p) = 2`, `D₂ = indexTwoChart F p hk2`), from ORIGINAL data, with no isotopy, matching, correction, flow or radial-law input. The target chooses `S` and `B` existentially; this proof CONSTRUCTS them with same-chart radial laws. For those choices, the actual free-face image is LITERALLY the closed dome sub-tube, so the level isotopy is the identity.

## Independent check of the diagnosis

- **Confirmed.** The free-face rim starts at `g = c − ε < c`, so the old above-critical `B` cannot project the whole `E_t` sweep.
- **Route followed.** The full-cutoff radial route of `RADIAL-SUPPLIER.md`. It needs neither `R₀² = 2b` nor the inner-ball containment: the corridor satisfies `‖m‖² ≤ 2b < R₁²`, and the full cutoff derivative gives `ρ ≥ w ≥ b/5`.

## Checkpoints (all in this scope)

| leaf | target freeze | proof commit | content |
|---|---|---|---|
| L4 | `9fe2c4756` (`RadialBandTarget`, `cb76591b…`) | `eb1c60ab2` | genuine band transport `B` of the SAME `g` with the literal same-chart radial flow law |
| L2/L3 | `ee878456a` (`RadialSuspensionTarget`, `adf11d5f…`) | `1f5fa0037` | the actual `A` and one genuine suspension `S`, deep-fixed, with `E(χ freeFaceModel) = χ(κx, √(κ²‖x‖² + 2ε) y)` |
| L5 | unchanged `fullTubeCorrectionTarget` (`c6fe32ba7`) | `58dbb63bf` | `fullTubeCorrectionTarget_holds` |

### L4 — `RadialBand.lean`

1. **The field.** The model field `(0, −v/‖v‖²)` is pushed through the ACTUAL `χ` (`chartRadialField`): a smooth tangent-bundle section with exact rate `dg = −1`.
2. **Patching and completion.**
   - A compact cutoff (Codex `exists_compact_cutoff`, reproduced with attribution) splices it into the ACTUAL slab field `exists_actual_native_regular_slab_field`.
   - The generic completion builds `B`: `exists_capped_complete_solution_family`, `exists_smooth_native_complete_family`, `transportFamilyOfFlow`.
3. **Flow law.** Mathlib interior-point uniqueness gives `B.flow(χ(n, √(‖n‖² + 2(h−c)) y)) τ = χ(n, √(‖n‖² + 2(h−τ−c)) y)`.

### L2/L3 — `RadialSuspension.lean`

1. **Closed-interval uniqueness** (`integralCurve_eq_flow_on_Icc`). The candidate is extended by the flow on both sides. This is needed because the suspension time speed is `1` only on `[0, 1]`.
2. **Model field.**
   - The normalized model field is `ν = −ρ⁻¹ (0, v)` with `ρ = d_y F_t (0, v)`, on the smooth joint full-cutoff family `F_t`.
   - Implicit differentiation of the root gives `φ'ρ = −2wτ'`.
3. **SAME chart.**
   - `chartFamilyField` is the smooth native section over `W × ℝ` on the open `familyDomain` (`ρ > 0`), with exact normalization.
   - `normalizedFamily_chart_formula` shows `normalizedFamily A = modelSublevelFamily` on the actual interior chart's formula ball, at all times. It uses `jointFunction_eventually_selected_on_oldMap` and DeepSeek `original_correction_on_core`.
4. **Codex L1** (consumed): the root `w(t, ‖u‖²)`, its IFT extensions, `ρ ≥ w ≥ b/5`, and `‖m‖² ≤ 2b < R₁²`.
5. **Codex `relativeSpatialFamilyTarget_holds`** (consumed) patches the chart field into the actual `SpatialFamilyField` on the WHOLE compact corridor.
6. **The suspension.** `exists_suspension_in_open_retaining` reproduces Codex's `exists_general_comparison_suspension_in_open`, with the extra output `S.normalized = V`. The cutoff lies in `{g > c − b}`.
7. **Trajectory.** On the corridor, `S.χ = 1`, the time speed is `1` and the spatial field is `τ'ν`. The explicit curve `(χ(u, √w(t) y), t)` is an integral curve. Uniqueness gives the endpoint law. The normalized `V` is kept distinct from the velocity `Y = τ'V`.

### L5 — `FreeFaceLevelIsotopy.lean`

1. **The crossing** `e = e0 ∘ P` and `a = e ∘ cut` is rebuilt from `S` exactly as in c249. This re-derives all old laws and L2c-i.
2. **The band.** `B` is L4 on `[c + b/8, (s + c₃)/2]`, with `h₀ = ℓ = c + b/4` and `κ = √(3b/4) < r(D₂)`. `ψ`, `H`, `CollarLaws`, `OpenFaceCollar` and `HasBandBeltFramedTransport` come from the generic lemmas.
3. **The image.** `H = B.flow(ℓ−s) ∘ E ∘ χ ∘ freeFaceModel`, which equals `beltTubeMap D₂ (κx, y)`. Then `free_image_iff` (index transport along `k = 2`) gives `freeFaceLevelImage A H p = domeSubtube D₂ κ`.
4. **The correction.** `K = id`, and `conditionalCorrection_holds` (W11 CP2) gives `J` and `FreeFaceTubeCorrection`.

## Receipts (official Lean 4.35)

| receipt | result |
|---|---|
| RadialBandTarget-001, RadialBand-001, GateRB-001 | exit 0; L4 ALL45 (first environment) |
| RadialSuspensionTarget-001, RadialSuspension-001, GateRS-001 | exit 0; L2/L3 ALL57 |
| `*-002` for all of the above | exit 0; rebuilt under the single final environment |
| FreeFaceLevelIsotopy-001 | exit 0, zero warnings |
| **GateFLI-001** | **exit 0: RadialBandTarget 4 + RadialBand 41 + RadialSuspensionTarget 6 + RadialSuspension 51 + FreeFaceLevelIsotopy 2 = COUNT 104**, std3/safety, zero warnings. It has two expanded consumers of the UNCHANGED `fullTubeCorrectionTarget`, including the ORIGINAL-data one (actual `H`, `LevelTubeIsotopy` onto `domeSubtube`, `FreeFaceTubeCorrection`). |

## Environment and suppliers

- **Environment.** `environment/environment.json` lists, in order:
  1. own objects;
  2. the claude-q predecessor scopes and Codex L1 objects;
  3. the exact LEAN_PATH of Codex `actual_relative_spatial_family_patch`, which supplies its library overlay resolution.

  All five owned modules were rebuilt under it (receipts `002` / final).
- **Pins.** `SUPPLIER_PINS.json` records the hashes of the consumed supplier objects and sources. The L1 target sources match the freezes Codex reported (`d40c6745…`, `7050310e…`). The relative patch was consumed source-bound while its author was sealing, as authorised.
- **Attribution.** Codex `exists_compact_cutoff` and `exists_general_comparison_suspension_in_open` are reproduced, with their statements and proofs, inside this scope. The second adds the retained-field output. No foreign file was edited.

## Not claimed (remaining DAG toward M3)

1. **L4 (DAG).** Two-critical `CommonCrossing` compatibility.
2. **L5 (DAG).** Meridian reparametrization to the reference pair.
3. **Input.** Global singleton incidence (Whitney/DET).
4. **Not claimed.** Two-critical M3, cancellation and the original theorem.
