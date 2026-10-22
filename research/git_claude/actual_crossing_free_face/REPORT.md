# CL-ACTUAL-CROSSING-FREE-FACE — report

- **Lane.** Claude proof engineer, contract `1286bddc9` (`coord/lead/tasks/CL-ACTUAL-CROSSING-FREE-FACE/TASK.md`). Worktree `claude-q`, branch `agent/claude-q`. Only the exclusive new scope `research/git_claude/actual_crossing_free_face/` was written; the previous scope `actual_relative_marked_trace` (`9e85e98b4`) is untouched.
- **Result.** L2c-i (`RelativeMarkedTrace.CrossingFreeFaceLevel`, frozen at `8db01e054`) is PROVED for the ACTUAL original-data crossing, at every interior critical point. The frozen `cutFreeFace` specification (belt region `‖q.2‖ = 1`, rim and corners included) is correct for the actual map; no counterexample arises.

## Frozen target

`source/CrossingFreeFaceTarget.lean`, frozen at `6a11f7c51` (`TARGET_FREEZE.sha256` `458891fb…`, Target001 exit 0).

**Inputs.** Original `A₀ : OriginalMorseData`, the crossing data `F`, `RegularEndpoints` and `c ∈ allCriticalValues F`. The SAME `η = r(D₂)²` choice as the preceding raw producer.

**Outputs.**
- `ρ ≤ r(D₂)²` and `A`.
- The retained suspension `S`, with `E = S.endpointHomeomorph`.
- `e` and `a`, with ALL the old producer laws: value law, deep fixing both ways, physical ends both ways, `E` deep-fixed, `a = e ∘ cut`, lower-copy, lower-deep and cell-copy laws.
- For every interior `p` and every `q ∈ cutFreeFace F c p`:
  - the actual P value lies on the rounded initial level, `normalizedFamily A (P (cellMap q), 0) = 0`;
  - `CrossingFreeFaceLevel F c ρ A e p` holds;
  - `g (a (cellCopy q)) = c + b/4`.

## The proof follows the actual composite (`source/CrossingFreeFace.lean`)

1. **Original cut cell.** At zero time, the cut-cell model point is `boxCapMap δ (R s) (e s/2) (x, 0)` (`original_parameters_boxCap`). Its positive part `(R s)·x.2` has norm `R s` on the free face.
2. **Cap stage** (`comparisonCell_free`). The actual `comparisonCell` is `capTransport` of the time-one positive-cone gauge map.
   - `capTransport_positive` and `forward_one_energy` give `energy = r²·gauge²`.
   - `gauge = max(‖pos‖/(R s), √(t/h)) = 1` on the free face.
   - `forward_boundary_iff` keeps time `0`.
   - So the image lies on the ellipsoid boundary `‖pos‖² = r²`, inside `halfEllipsoid`.
3. **Rounding stage** (`coneRound_free_level`). `max(r², a−2ε) = r²` because `a ≤ 2ε + r²` on the half ellipsoid.
   - `modelSharpUnionRound_posPart_norm_sq` gives `‖pos'‖² = smoothCap(a)` with `neg' = neg`.
   - `smoothCap ≤ max(r², a−2ε) = r²` and `RoundingData.big` place the point inside `R₀`.
   - So `endRounded_inner` and `modelAttachedFunction = c + ½(smoothCap − smoothCap)` give `endFamily … 0 = 0` EXACTLY.
4. **The actual cut comparison** (`actualCut_free_level`). This is `actualCutHomeomorph` → `boundedModelInitialHomeomorph` (`boundedModelInitial_apply`) → `coneRound ∘ boundedModelEndPairHomeomorph`, with `boundedModelEndPair_cell` turning the cell into `comparisonCell`.
5. **Native interior step** (`pasting_free_face_level`).
   - `controlledAllStrataPastingHomeomorph_on_region` reduces to the region pair, which is literally `controlledInteriorLiteralPairHomeomorph` (`rfl`).
   - `nativeInteriorSource_original_cell` and `controlledInteriorLiteralPair_apply` give the target point, `nativeInteriorTargetMap` of the face homeomorphism.
   - `nativeInterior_initial_value`, `endFamily_boundary` and `normalizedFamily_on_interiorRegion` then apply, with `q.ε = δ = b/4` (`interiorCut_epsilon`, `cut.δ_eq`, `cut_eq`).
   - Result: `normalizedFamily A (P x, 0) = 0`.
6. **Suspension level law** (`endpoint_level`).
   - A point with `H(x,0) = 0` has `χ = 1` (`χ_one`), so it lies in the active set.
   - Along the SAME `S.dynamics` flow, `level_rate_zero` makes the rate zero in the band.
   - `scalar_zero_of_band_derivative` keeps the value at `0` through time one, so `H(E x, 1) = 0`.
   - `normalizedFamily_one` turns this into `g(E x) = c + b/4`.
7. **Producer** (`crossingFreeFaceTarget_holds`). It reruns `exists_actual_joint_upper_transport_fixing_deep`, retaining `S`, and rebuilds `e = P.trans e0` and `a` EXACTLY as `exists_actual_relative_all_cell_attachment` does. The old laws are re-derived, and the free-face level is added.

No invariance of domain, desired face or trace equality, normal-correction certificate or marking certificate is used as an input. No source marking is defined through the output inverse.

## Receipts

| step | result |
|---|---|
| CrossingFreeFaceTarget-001 | exit 0, frozen `6a11f7c51` |
| CrossingFreeFace-001 | exit 0, clean log; std3 |
| GateCFF-001 | exit 0: Face 10 + FaceTarget 8 = COUNT 18, std3/safety; two expanded consumers, including the ORIGINAL-data discharge of `CrossingFreeFaceLevel` |

Scratch elaboration iterations (heartbeat bisection, transparency fixes) ran outside the scope; none of them is a scope receipt.

## Remaining (exact)

1. **L2c-ii `FreeFaceTubeCorrection`.** This is the next leaf, now unblocked because level confinement is proved. With level confinement in hand, the cut free face of the actual crossing lands in the outgoing level `g = c + b/4`, as does the SAME-B collared dome-face tube (`855cd1050`). Still to do: a relative correction, fixed on the deep part, carrying one exactly onto a closed sub-tube of the other, with a full forward/inverse open-collar formula rather than a set-only assertion.
2. **L4.** `CommonCrossing` two-critical compatibility.
3. **L5.** Meridian reparametrization to the reference pair.
4. **Input.** Global singleton incidence (Whitney/DET).

M3, cancellation, DET, a global product and the original theorem are NOT claimed.
