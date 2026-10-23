# CL-ACTUAL-ORIGINAL-TWO-HANDLE-LOWER — report

- **Lane.** Claude-Q author.
  - Contract: integration `3eb9b1dce712005a9413fc334d64a07852bf268d` (`coord/lead/tasks/CL-ACTUAL-ORIGINAL-TWO-HANDLE-LOWER/TASK.md`).
  - Spec and review: codex-desk `a35ea5e539194cbf2f03ca38b4a5cf8a7477d123` (handoff `73808f654`), `research/git_codex/actual_lower_adjunction_next/`, read only. That directory is clean.
  - Worktree `claude-q`, branch `agent/claude-q`, new exclusive scope `research/git_claude/actual_original_two_handle_lower/`.
  - Consumed, not redone:
    - the same lower adjunction `7b417b70d`/`c48c6048d` (assembly review PASS `a35ea5e53`);
    - the accepted `OriginalFiveDPullback` construction (`4fba70f19`), replayed ONCE;
    - the SAME `Eb` laws (`signedBeltDiskLaws`) and the SAME `Ec₂` laws (`wholeHandleCapLaws`), as exported by that construction;
    - the cut-cell library and the reference pair model.
  - No cone was rebuilt.
  - All 30 freeze files re-check OK.
- **Result: BOTH frozen targets are PROVED**, std3 only.
  - `Poincare4D.ActualLowerAdjunctionNext.sameOriginalTwoHandleLowerTarget`, by `Poincare4D.ActualTwoHandleLowerProof.sameOriginalTwoHandleLowerTarget_holds`.
  - `Poincare4D.ActualOriginalTwoHandleLowerNext.originalTwoHandleLowerTarget` (the FULL original-data telescope), by `Poincare4D.ActualOriginalTwoHandleLowerProof.originalTwoHandleLowerTarget_holds`.
  - The REAL producer is compiled against the FROZEN raw consumer (`@exactRaw originalTwoHandleLowerTarget_holds`, `retainsOriginalLowerAdjunction originalTwoHandleLowerTarget_holds`).
- **Commits and gate.**
  - Git ACK: `430914d5f`.
  - Freeze: `19ee53da6`.
  - Proof: `d461ec76ee18c23697f06ce2cd72b694bff1b3c0`.
  - **GateTwoHandleLower-001 passes: ALL71, std3, zero warnings.**

## Source / object / receipt binding

- **Frozen files.** Byte-identical to the integration task copies and to the review packet (review receipts `OriginalTwoHandleLowerTarget-001`, `OriginalTwoHandleLowerFullTarget-002`, `OriginalTwoHandleLowerRawConsumer-002`). All three objects equal the review objects.

  | frozen file | source sha256 | object |
  |---|---|---|
  | `OriginalTwoHandleLowerTarget.lean` | `9a08bb95…` | `3bef0534…` |
  | `OriginalTwoHandleLowerFullTarget.lean` | `9b014521…` | `c9f8c955…` |
  | `OriginalTwoHandleLowerRawConsumer.lean` | `94cd0427…` | `423773b7…` |

- **Proofs.**

  | module | source sha256 | object |
  |---|---|---|
  | `TwoHandleLower.lean` | `58ec0902…` | `9d43f96a…` |
  | `OriginalTwoHandleLower.lean` | `87329ff4…` | `1a1c4c56…` |
  | `GateTwoHandleLower.lean` | `ba217019…` | `9eb9a9c1…` |

- **Builder.** The review's bounded builder, byte-identical (`cc8227c4…`, 240 s / 5 GiB).
- **Environment.** Own objects, then the EXACT review `LEAN_PATH` minus the review objects directory (779 entries). No supplier was rebuilt.

| receipt | result | peak RSS |
|---|---|---|
| `OriginalTwoHandleLowerTarget-001` (freeze) | exit 0, zero warnings | 4.50 GB |
| `OriginalTwoHandleLowerFullTarget-001` (freeze) | exit 0, zero warnings | 4.43 GB |
| `OriginalTwoHandleLowerRawConsumer-001` (freeze) | exit 0, zero warnings | 4.60 GB |
| `TwoHandleLower-001` | exit 0, zero warnings | 4.43 GB |
| `OriginalTwoHandleLower-001` | exit 0, zero warnings | 4.87 GB |
| **`GateTwoHandleLower-001`** | **exit 0, ALL71** (35 private or generated), std3, zero warnings | 4.70 GB |

Gate counts: `OriginalTwoHandleLowerTarget` 30, `OriginalTwoHandleLowerFullTarget` 15, `OriginalTwoHandleLowerRawConsumer` 2, `TwoHandleLower` 19, `OriginalTwoHandleLower` 1, gate 4. `collectAxioms` is transitive.

## The helper (`TwoHandleLower.lean`)

The inputs are the frozen ones: the SAME `C₂`/`H₂`/`p₂`/`Θ₂`/`Kb`/`Eb`/`Ec₂`. The intermediate laws are:
- the Θ₂ coordinate law;
- three `Eb` laws: first coordinate, second norm, and the `Kb` boundary law;
- the `Ec₂` first-coordinate law.

The full theorem PRODUCES these; they are not original premises.

1. **`sourceEquiv` on the WHOLE cell.** Literally `cellSpace F c₂ (.inl p₂) = StandardHandle k (5-k)`, sent by `handleTransport` (the canonical isometric index transports on both factors), followed by the SAME `Eb`.
   - The first coordinate is unchanged because `Eb` keeps it.
   - `source_formula` holds with `q₀ = handleTransport q`, by `rfl`.
2. **Outgoing formula.** For `q ∈ cutFreeFace`:
   - The first coordinate: `κ₂⁻¹ • (Θ₂ q).1 = κ₂⁻¹ κ₂ negTransport q.1`.
   - The second: `handleTransport q = (_, cellBoundaryInclusion (Θ₂ q).2)` by the Θ₂ law, so the `Kb` law of `Eb` gives `cellBoundaryInclusion (Kb (Θ₂ q).2)`.
3. **The two face iffs.**
   - The literal `onFace` is `‖q.1‖ = 1`, which is `attachingRegion`.
   - `cutFreeFace` is `‖q.2‖ = 1`.
   - Both follow from the isometric transports, `Eb` keeping the first coordinate and preserving the second norm.
4. **The actual whole cell.** `q ↦ H₂ (cellCopy ⟨.inl p₂, q⟩)` is:
   - INJECTIVE, by `adjunctionCell_injective`, because the attaching map is injective (`allCellMap_injective`);
   - continuous (`continuous_adjunctionCell`).

   On the compact whole cell it is a closed embedding, so its range is homeomorphic to the cell, and then by `φ2 ∘ Ec₂ ∘ sourceEquiv` to `H2`. The value at EVERY original point is `φ2 (Ec₂ (sourceEquiv q))`. **No `Continuous g` is used** (the helper has none).
5. **The whole lower face.**
   - `φ2 p ∈ slab Base ↔ p ∈ attachingRegion`, from `φ2_attach` and the injectivity of `φ2`.
   - `Ec₂` keeps the first coordinate, which gives the iff.
   - The image of `{onFace}` is EXACTLY `H2 ∩ slab Base`: the converse direction is through `sourceEquiv⁻¹ ∘ Ec₂⁻¹`.
   - For EVERY original `q` with `onFace`, the actual coherence `adjunctionCell (i a) = adjunctionLower (φ a)` identifies `lowerCopy (attaching aq)` with `cellCopy ⟨.inl p₂, q⟩` under the SAME `H₂`. The model value is at height `0` (`H2 ⊆ {0 ≤ t}`, `slab ⊆ {t ≤ 0}`).

## The full original target (`OriginalTwoHandleLower.lean`)

- **ONE replay** of the accepted `OriginalFiveDPullback` construction (`4fba70f19`), generated by `gen_replay.py`. `build/REPLAY_DELTA.diff` is the complete diff.
  1. The forward Θ₂ coordinate field of the SAME `twoCriticalMarkedCompositionTarget_holds` call is RETAINED as `hΘ2f`. The old replay discarded it with a placeholder.
     - The producer is not called twice.
     - No exported Θ₂ is assumed to have the law.
     - The compiler checks that `hΘ2f` is exactly `ActualTwoFaceParameter … Θ₂`.
  2. At the terminal branch:
     - `obtain ⟨pb⟩` on the SAME `hpb`;
     - the SAME old lower footprint `sameLowerAdjunctionTarget_holds … pb`, with its `a₃ = inFace` law by `rfl`, since `a₃` is literally `inFace`;
     - the whole two-handle package `sameOriginalTwoHandleLowerTarget_holds … hΘ2f`, with the SAME `Eb` laws read from the SAME `hsb` and the SAME `Ec₂` law read from the SAME `hwh`.
  3. The final conjunct exports `⟨Nb, pb, S, hΘ2f, ⟨D⟩⟩`.
- Everything else is unchanged and retained:
  - the SAME `B₃` and `HandleSquare` assembly;
  - `Fh`/`hF2`, `Ehκ` at ORIGINAL `κ₃`, `Hc`;
  - `a₂`/`a₃`, `Q`, `Nb`, the whole attaching square and the final incidence.
- No original radius is shrunk and no source parametrization is replaced.

### The gate's raw consumers

- **The frozen raw consumer** is applied to the real producer: `@exactRaw originalTwoHandleLowerTarget_holds`, and `retainsOriginalLowerAdjunction originalTwoHandleLowerTarget_holds`.
- **`expandTwo`.** It turns ANY `OriginalTwoHandleLowerData` into literal content:
  - the SAME-`Eb` source equivalence;
  - the actual whole-cell homeomorphism onto `H2` with every original value;
  - the whole lower face image `H2 ∩ slab Base`;
  - the outgoing iff;
  - the lower/cell coherence at height `0`;
  - **derived**: at EVERY outgoing point `Θ₂⁻¹ (κ₂ N, Kb⁻¹ y)` the actual value is `φ2 (Ec₂ (N, y))`.
- **`twoHandle_consumer`.** The same content, for the helper's inputs.
- **`originalTwoHandleLower_consumer`.** It is spliced from the FROZEN full target; the only change is the expanded package.
  - It adds a DERIVED agreement: on the WHOLE original outgoing face `a₂`, the new whole-cell marking equals the SAME `Q` mark.
  - It holds at EVERY transverse meeting, under the explicit N5.

## Probe provenance

- Six development runs, all archived by the runner BEFORE running, in `build/probes/`. 1 failed and 5 exited 0. None was killed.
- `PROBE_PROVENANCE.md` gives each run's cause from its own log.
- No official `build.py` attempt failed.

## Boundaries kept explicit (NOT claimed)

- **N5.** The inherited global zero-section singleton stays an EXPLICIT premise. Geometric cancellation remains conditional on it.
- **What this is.** It closes the whole selected ORIGINAL index-two handle, its ENTIRE original lower attaching face and its original outgoing marking, carried to the reference handle `H2` by the SAME `Eb`/`Ec₂`/`φ2`.
- **What this is not.**
  - It does NOT assume that an arbitrary Θ₂ extends.
  - It does NOT give compatibility with `pb` on an OPEN overlap. That remains the next explicit geometric obligation.

| remaining leaf | status |
|---|---|
| whole original two-handle, whole lower face, outgoing marking (helper) | **PROVED here** |
| full original telescope exporting the retained Θ₂ law and that package | **PROVED here** |
| compatibility of the whole-cell package with `pb` on an open overlap | OPEN |
| lower/vertical relative extension to the SAME reference handle pair; corner/support squares | OPEN |
| remote-cell protection | OPEN |
| transfer of `cp3Target_holds`; same-`W` product | OPEN |
| N5 Whitney/DET singleton producer | OPEN (owned elsewhere) |
| global relative extension, actual cancellation, original 4D theorem | OPEN |

## Discipline

- No push.
- No foreign file edited; the frozen files and builder are copied, not modified.
- No model, agent or session started.
- No account, payment, quota or security change.
- Earlier frozen bytes are unchanged.
- Every commit was made after an empty-index check. Ignored scope files were force-added only within this scope.
