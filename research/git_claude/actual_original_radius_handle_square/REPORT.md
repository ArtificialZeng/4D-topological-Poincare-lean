# CL-ACTUAL-ORIGINAL-RADIUS-HANDLE-SQUARE — report

- **Lane.** Claude-Q author.
  - Contract: integration `76ffdb2e72858ec502e60f6ced85dec7492a66ed` (`coord/lead/tasks/CL-ACTUAL-ORIGINAL-RADIUS-HANDLE-SQUARE/TASK.md`).
  - Frozen spec and review: codex-desk `6044b9b7fb7e4f7be135586b822ba4c6a331da35`, handoff `30bf3ac0f655aeb7225de1d41dd69d40e50a3848` (`research/git_codex/actual_open_collared_footprint_review`), read only. Its working tree is clean.
  - Worktree `claude-q`, branch `agent/claude-q`, new exclusive scope `research/git_claude/actual_original_radius_handle_square/`.
  - The accepted footprint scope (`3e4606bdd`, handoff `8fff3b6ab`, review PASS) is imported, not edited, rebuilt or re-audited. All 26 freeze files re-check OK.
- **Result: the frozen target is PROVED**, std3 only. `Poincare4D.ActualReferenceRelativeAdjunction.originalCollaredHandleSquareTarget`, by `Poincare4D.ActualOriginalRadiusHandleSquare.originalCollaredHandleSquareTarget_holds`.
- **Commits and gate.**
  - Git ACK: `a4fde0b2cf89c4ca911d03a17b69f41e366328c4`.
  - Freeze: `3ccd3eb52f5d961c7ba9203f425f5cbde7f5492b`.
  - Proof: `4afc1d6c1d1f99a0c2d7c9c9e58eff5dd6c15d16`.
  - **GateHandleSquare-001 passes: ALL17, std3, zero warnings.**

## Source / object / receipt binding

- **Target.** `OriginalCollaredHandleSquareTarget.lean` `d65803f3…`, byte-identical to the spec and to its `TARGET_FREEZE.json`. Its object `581ecdb3…` equals the spec object.
- **Proof.** `HandleSquare.lean` `1e9f0192…`, object `36bfe732…`.
- **Gate.** `GateHandleSquare.lean` `2dadf497…`, object `c40da1e5…`.
- **Builder.** The spec's bounded builder, byte-identical (240 s / 5 GiB).
- **Environment.** Own objects, then the EXACT spec `LEAN_PATH` minus the spec objects directory (774 entries). It resolves the accepted footprint objects; no supplier was rebuilt.

| receipt | result | peak RSS |
|---|---|---|
| `OriginalCollaredHandleSquareTarget-001` (freeze) | exit 0, zero warnings | 4.42 GB |
| `HandleSquare-001` | exit 0, zero warnings | 4.80 GB |
| **`GateHandleSquare-001`** | **exit 0, ALL17** (0 private, 14 generated), std3, zero warnings | 4.63 GB |

The gate audits the three owned modules: `OriginalCollaredHandleSquareTarget` 15, `HandleSquare` 1, `GateHandleSquare` 1.
- Per the contract, the accepted banks are not re-audited module by module.
- `collectAxioms` is transitive, so every supplier declaration that the producer or consumer uses is covered by the std3 check.

## The construction (`HandleSquare.lean`)

1. **ONE replay of the accepted footprint producer.** Its proof body, from `intro` to the open-footprint step, is copied unchanged: 246 lines, equal sha256 recorded in `SUPPLIER_PINS.json`. It contains:
   - the SAME telescope `C₂/C₃/H₂/L/Θ₂/Θ₃/Os/Ts` and `B₃` collar;
   - at each meeting, under the explicit N5, the SAME `kappa_package`, hence the SAME `Fh` with `hF2 : ∀ q, (Fh q).2 = q.2`;
   - the SAME `Hc`, faces `a₂`/`a₃`, closed union `Q` and open footprint `Nb`.

   No independent old-`κ` or new-`κ'` existence theorem is called, and no witnesses are identified.
2. **The whole handle at the ORIGINAL radius.** `exists_cone_extension Fh hF2 κ₃`, with `κ₃ = handleRadius (F.interior.D p₃) · s`, gives `Ehκ`.
   - It preserves the second coordinate.
   - On the WHOLE attaching region, normal rim included, `Ehκ (m, w) = ((Fh (m, κ₃ w)).1, w)`. This is the supplier's own boundary computation, done at `κ₃`.
   - The `κ₃'` handle extension produced inside the package is NOT used. Its boundary carries `Fh (m, κ₃' w)`, so it is a different map on the attaching region.
3. **The original attaching square at EVERY `(m, w)`.** The witness is `mE = (Fh (m, κ₃ w)).1`, the boundary point of `Ehκ`, not a fresh parametrization. With the original `Θ₃` point and its lower-set membership (`inFace_lower`), `a₃ (m, w) = Hc 1 (H₂ (L⁻¹ ⟨cell (Θ₃⁻¹ (mE, κ₃ w)), _⟩))`.
   - There is no restriction to the intersection with `Θ₂`.
4. **Unchanged.** `Q`, `Nb`, the `a₂`/`a₃` formulas, the signed model and the final cross-incidence are exactly as in the accepted footprint proof.

### The gate's expanded raw consumer (`originalCollaredHandleSquare_consumer`)

It USES the proved target on the whole original telescope. At EVERY transverse meeting, under the explicit N5, it gives everything in the target and feeds the SAME `Hc 1` to the immediate quotient consumer `sameActualBaseAdjunction`:
- the actual base transport `B`, with `H₂ ∘ B = Hc 1 ∘ H₂` and the inverse law;
- the adjunction `Φ` along the LITERAL attaching map `B ∘ L⁻¹ ∘ C₃.attaching`, with its cell law;
- at EVERY original `(m, w)`:
  - the boundary point `mE` of `Ehκ` and the inverse law `Ehκ⁻¹ (mE, w) = (m, w)`;
  - the face square read through that `B`: `a₃ (m, w) = H₂ (B (L⁻¹ (cell (Θ₃⁻¹ (mE, κ₃ w)))))`.

## Probe provenance

- Three development runs, all archived by the runner BEFORE running, in `build/probes/` with sources and original logs. None failed and none was killed.
- `PROBE_PROVENANCE.md` records how `HS1.lean` was generated mechanically from the accepted producer.
- No official `build.py` attempt failed.

## Boundaries kept explicit (NOT claimed)

- **N5.** The global zero-section singleton stays the explicit upstream premise; it is not produced.
- **The other original geometric inputs** of the telescope stay as they are: the transverse meeting, the regular band, the strict tube margins.
- **What `Ehκ` is.** `Ehκ` is a topological source-handle homeomorphism, smooth nowhere claimed. It is neither an ambient map of `W` nor a relative adjunction.
- **Still open.**
  - The five-dimensional local thickening of `Nb` through actual/model collars.
  - The lower and vertical/support squares.
  - Remote-cell protection.
  - Actual cancellation (M3/N6), the same-`W` product, and the full theorem.

| remaining leaf | status |
|---|---|
| same-`Fh` whole-handle extension at ORIGINAL `κ₃` with the whole original attaching-face square, `Q`/`Nb` kept | **PROVED here** |
| five-dimensional relative collar/adjunction through `Nb`; lower and vertical/support squares | OPEN |
| remote-cell protection | OPEN |
| N5 Whitney/DET singleton producer | OPEN (owned elsewhere) |
| actual cancellation, same-`W` product, original 4D theorem | OPEN |

## Discipline

- No push.
- No foreign file edited; the spec packet is read only, and its target and builder are copied, not modified.
- No model, agent or session started.
- No account, payment or security change.
- Earlier frozen bytes are unchanged.
- Every commit was made after an empty-index check.
