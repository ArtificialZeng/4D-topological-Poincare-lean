# CL-ACTUAL-MARKED-ATTACHING-HANDLE-REPARAM — report

- **Lane.** Claude W11 proof engineer, contract `0631fe53a` (`coord/lead/tasks/CL-ACTUAL-MARKED-ATTACHING-HANDLE-REPARAM/TASK.md`), sealed spec codex-desk `56d9b343b` (`research/git_codex/actual_annular_pair_next_spec`, read only). Worktree `claude-q`, branch `agent/claude-q`, new exclusive scope `research/git_claude/actual_marked_attaching_handle_reparam/`.
  - Every earlier scope was only imported.
  - All 12 earlier freeze files (N1 through the annular comparison) re-check OK.
- **Result: all three frozen targets PROVED**, std3 only:
  - `Poincare4D.ActualAttachingHandleReparam.attachingHandleReparamTarget`, by `attachingHandleReparamTarget_holds` (sealed spec leaf);
  - `Poincare4D.ActualAttachingHandleReparam.actualCorrectionHandleReparamTarget`, by `actualCorrectionHandleReparamTarget_holds` (sealed spec mandatory adapter);
  - `Poincare4D.ActualMarkedAttachingHandleReparam.handleReparamRawTarget`, by `handleReparamRawTarget_holds` (own SAME-witness original consumer).
- **Commits and gate.**
  - `7e45450c3`: freeze.
  - `031965174`: proof.
  - **GateHandleReparam-001 passes: ALL251, std3, zero warnings.**

## Source / object / receipt binding

- **The spec target is copied byte for byte.** `source/AttachingHandleReparamTarget.lean` has sha256 `bfe93821…`. This equals the spec file and the spec's `FREEZE.json`, and `SUPPLIER_PINS.json` checks all three.
- **The own consumer target** is `source/HandleReparamRawTarget.lean` (sha256 `ed051683…`). It is the frozen annular raw text (`1708a7bb1`) word for word, with exactly two additions.
  - The RETAINED N3 `Θ₃` inverse coordinates: the `IncomingParameter` equations `Θ₃⁻¹(m, n) = (T₃⁻¹ m, κ₃⁻¹ • T₂⁻¹ n)`.
  - Inside the SAME collar scope (same `A`, same `Hc`), the consumer conjunct.

  The diff against the frozen text is exactly that.
- **Environment.** Own objects, then the EXACT annular `LEAN_PATH` (767 entries), equal to the spec environment minus the spec's own objects.
  - The sealed spec's bounded builder (240 s / 5 GiB watchdog, refusing to re-run an unchanged killed build) is used byte-identically.
  - The two target copies were first built (`-001`) with the earlier 240-second-only builder recorded in the freeze commit. They were then rebuilt under the bounded builder as `-002`. The objects are byte-identical.
  - No new supplier object, no bank rebuild.
  - The two directly used DG objects (`CompactLocalIsotopy`, `Handle.Defs`) resolve to exactly the objects pinned in the spec's `PROVENANCE.json`, and their sources match.

| receipt | result | peak RSS |
|---|---|---|
| `AttachingHandleReparamTarget-001` / `-002` | exit 0, zero warnings | -001 not monitored / 4.01 GB |
| `HandleReparamRawTarget-001` / `-002` | exit 0, zero warnings | -001 not monitored / 4.20 GB |
| `HandleReparam-001` | exit 0, zero warnings | 5.08 GB (< 5 GiB) |
| **`GateHandleReparam-001`** | **exit 0, ALL251** (118 private or generated), std3, zero warnings | 4.63 GB |

GateHandleReparam-001 audit counts:

| module | declarations |
|---|---|
| AttachingHandleReparamTarget | 4 |
| HandleReparamRawTarget | 12 |
| HandleReparam | 30 |
| AnnularTarget | 14 |
| Annular | 2 |
| RadiusTarget | 16 |
| Radius | 43 |
| CollarTarget | 17 |
| Collar | 38 |
| CorrectionTarget | 16 |
| Correction | 12 |
| GermTarget | 22 |
| Germ | 25 |

`#print axioms` reports `[propext, Classical.choice, Quot.sound]` for:
- the three theorems;
- the gluing lemma and the cone extension;
- `reparamFlow`;
- DG `exists_contDiff_compact_isotopy_eqOn_fibers_preserving_linear_map`.

## The construction (`HandleReparam.lean`)

1. **The local flow** (`reparamFlow`). `φ(t, N, z) = (t, (H⁻¹(N, t • z)).1, z)` with literal inverse `φ⁻¹(t, n, z) = (t, (H(n, t • z)).1, z)`. It is a genuine `PartialDiffeomorph` of `ℝ × (E2 × E2)`:
   - source: the open η-box in `(N, t • z)`; target: the corresponding open `H`-preimage;
   - both inverse laws;
   - C∞ in both directions;
   - no division by time.

   `φ(0, ·) = id` on the box is the zero-fibre identity `H⁻¹(N, 0) = (N, 0)`.
2. **The compact Euclidean isotopy.** The ALREADY COMPILED DG `exists_contDiff_compact_isotopy_eqOn_fibers_preserving_linear_map` is applied with:
   - `L = snd` and the fixed set `A = univ ×ˢ {0}`;
   - `K = B̄(e₂) × B̄(e₃)` and time `[0, 1]`;
   - `O = R.target ×ˢ univ`.

   The WHOLE compact track is supplied, not just the endpoint: `‖t z‖ ≤ ‖z‖ ≤ e₃ < η`, `‖N‖ ≤ e₂ < η`, and the hypothesis on `R.target`. The resulting `Φ` preserves `z`, fixes `z = 0`, has compact support `S ⊆ R.target × E2`, and satisfies `Φ 1 (N, z) = ((H⁻¹(N, z)).1, z)` on `K`.
3. **`F`.** Conjugate `Φ 1` by the positive normal scaling `z ↦ (e₃/κ₃) z`. Then glue through the actual chart `(m, z) ↦ (R m, z)` of `S² × E2` (the open inclusion of `D`, then `R`) with a general topological gluing lemma (`exists_homeomorph_glue`).
   - `F` preserves `z` (as does `F⁻¹`), and fixes the zero-normal sphere.
   - Its compact support `ι(σ⁻¹ S)` lies in `D × E2`.
   - It satisfies the literal OLD-radius law `F(m((e₂/κ₂) N), z) = (m((H⁻¹((e₂/κ₂) N, (e₃/κ₃) z)).1), z)` for every `‖N‖ ≤ κ₂`, `‖z‖ ≤ κ₃`.
4. **`E`, the cone** (`coneMap`, `exists_cone_extension`). Over `ClosedCell 3`, jointly in `w : ClosedCell 2`:
   - the centre goes to the centre, and `x ≠ 0` goes to `‖x‖ • (F(x/‖x‖, κ₃ w)).1`;
   - the inverse is the cone of `F⁻¹`;
   - continuity at the centre follows from `‖cone(x, w)‖ = ‖x‖`; it is a TOP homeomorphism, not smooth at the centre;
   - it preserves `w`, fixes the whole core and the whole cocore pointwise, and equals `F` on the ENTIRE attaching region, normal rim included.
5. **The adapter.** From the SAME `germLaws`/`correctionLaws`:
   - the η-box lies in `H.target`;
   - `(H p).2 = p.2`;
   - `(H⁻¹ w).1 ∈ R.target`;
   - the zero-fibre identity, from the genuine core law `Γ(n, 0) = (n, 0)` at `‖n‖ ≤ ρ < a₁` with `(Γ(H⁻¹ w)).1 = w.1` and `(H⁻¹ w).2 = w.2`. It is derived, not assumed.
6. **The SAME-witness original consumer.** The annular raw proof is replayed ONCE: the SAME N3/N4a witnesses, the SAME N4d.1/N4d.3/annular package, the SAME collar `Hc`. The N3 `Θ₃` inverse law is named and retained. The adapter is applied to THIS package's own `R, H, e₂, e₃`; nothing is rechosen. Then:
   - **The product incidence.** By `F`'s injectivity and its old-radius law, `A 1 (Ts(z, (F(m, z)).1)) = T₂(N, y) ⟺ y = ξ⁻¹(B₀((e₃/κ₃) z)) ∧ m = m((e₂/κ₂) N)`, for every old closed `z, N` and every `m, y`.
   - **The WHOLE original index-three handle.** At EVERY standard attaching point `(m, w)` (`w` in the closed unit disk, nonzero normal included), the reparametrized ORIGINAL cell point `Θ₃⁻¹((F(m, κ₃ w)).1, κ₃ w)` has EXACTLY the `E`-moved standard handle coordinates. This uses `(negTransport3)⁻¹` of `E`'s sphere coordinate and `(posTransport3)⁻¹` of `w`, through the ORIGINAL `IncomingParameter` equations and `E`'s attaching-region law. Its literal `W` incidence with EVERY closed ORIGINAL `Θ₂` cell point is the product law, through the SAME `Hc`.

The gate's expanded original-data consumer, with the whole level as the room and N5 written as a premise, gives `F`, `E` with the sealed laws, and `Hc` from the identity preserving `g` and fixing both ends. It also gives the whole-handle coordinate and incidence equations above.

## Deviation from the suggested route (honest)

Step 3 of the contract suggested transferring the Euclidean isotopy with the smooth `PartialDiffeomorph.exists_isotopy_extension_of_isCompact`. The sealed `handleReparamLaws` require `F` only as a HOMEOMORPHISM. The transfer is therefore done by the proved topological gluing lemma `exists_homeomorph_glue`, applied to `Φ 1` alone, which avoids the product-model bookkeeping on `S² × E2`. `F` is NOT claimed smooth, and no `S² × E2` isotopy family is exported. The Euclidean part (the flow, `Φ`) is the genuine smooth DG supplier, as specified.

## Probe provenance

All six failed runs are preserved as ORIGINAL executions in `build/probes/`; none was reconstructed or lost.

| probe | errors | cause |
|---|---|---|
| `001` | 4 | two `▸` cast directions in the gluing lemma; a `ContinuousAt.comp` unification; a `▸` cast in the cone continuity. Plus deprecation warnings (`if_pos`/`dif_pos`, `Set.restrict`) |
| `002` | 1 | `ContinuousAt.comp` chose `f := ⇑h`; fixed by naming the composite |
| `003` | 4 | deterministic heartbeat timeout: the monolithic `reparamFlow` structure exhausted ONE declaration's budget. Plus a tuple type-ascription parse error and two cascades. Fixed by splitting the flow into small declarations; the whole file then compiles in 12 s |
| `004` | 4 | one extra projection (`hq.1.1`); three `rfl`s for `E`'s second coordinate (needs `hE2`). Plus a `haveI` linter warning |
| `005` | 2 | missing namespace `open`s in the raw section (`flowCollar`) |
| `006` | 3 | reversed goal order after `refine (fun h => ⟨h, ?_⟩) ?_` |

## Boundaries kept explicit (NOT claimed)

- **N5.** The global singleton intersection of the two zero spheres is still a PREMISE of the upstream annular branch. It is not produced here.
- **Sign.** The belt-side map stays `z ↦ ξ⁻¹(B₀((e₃/κ₃) z))`, with the actual invertible `B₀ = normalBlock Γ 0` of EITHER determinant sign. This task preserves `z`; it does not normalize `B₀` or assert its sign.
- **What `E` is.** `E` is a SOURCE reparametrization of the one original 3-handle. It is not a new ambient isotopy of `W`, and not the marked reference-pair equivalence. `A`/`Hc` and the original marks remain the ambient suppliers.
- **Remote support.** The annular support still contains BOTH tube radial regions. Remote cells are fixed only when their relevant images are proved disjoint from it; no such avoidance is added.
- **Not claimed:** M3/N6, cancellation, DET, the full theorem.

| remaining leaf | status |
|---|---|
| signed belt-side disk normalization (`B₀` of either sign, the embedded normal disk of the belt side) | OPEN |
| literal relative adjunction / reference-pair transfer (lower boundary, vertical side, other-cell data, both original `Θ` marks) | OPEN |
| remote-cell avoidance of the annular support, or explicit relative handling | OPEN |
| N5 Whitney/DET singleton producer | OPEN (owned elsewhere) |
| M3/N6 marked 2/3 cancellation, proper product, original theorem | OPEN |

## Discipline

- No push.
- No foreign file edited; the spec packet is read only, and its target and builder are copied, not modified.
- No model or session started.
- Earlier frozen bytes are unchanged.
- The commits were made after an empty-index check.
