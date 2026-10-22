# CL-ACTUAL-SIGNED-BELT-DISK-NORMALIZATION — report

- **Lane.** Claude-Q author, contract `681635215800d4221a7c8b77e60534fcee137a41` (`coord/lead/tasks/CL-ACTUAL-SIGNED-BELT-DISK-NORMALIZATION/TASK.md`), frozen spec codex-desk `9c915541ae70eab2ba505bcbdf62e310068ae564` (`research/git_codex/actual_signed_belt_disk_next_spec`, read only). Worktree `claude-q`, branch `agent/claude-q`, new exclusive scope `research/git_claude/actual_signed_belt_disk_normalization/`.
  - Every earlier scope was only imported.
  - All 13 earlier freeze files (N1 through the handle reparametrization) re-check OK.
- **Result: all three frozen targets PROVED**, std3 only:
  - `Poincare4D.ActualSignedBeltDisk.signedBeltDiskTarget`, by `Poincare4D.ActualSignedBeltDiskProof.signedBeltDiskTarget_holds`;
  - `Poincare4D.ActualSignedBeltDisk.actualSignedBeltDiskTarget`, by `…actualSignedBeltDiskTarget_holds`;
  - `Poincare4D.ActualSignedBeltDiskRaw.signedBeltRawTarget`, by `…signedBeltRawTarget_holds`.
- **Commits and gate.**
  - Freeze: `4339ac13981040c75315bc71da5cf5dd308978ad`.
  - Proof: `fc76dc6b77025e40012c8302d6dc23bf7aaec407`.
  - **GateSignedBelt-001 passes: ALL253, std3, zero warnings.**

## Source / object / receipt binding

- **Both spec targets are copied byte for byte**: `SignedBeltDiskTarget.lean` `e50d6a8f…` and `SignedBeltRawTarget.lean` `93de1184…`. These equal the spec files and the spec's `FREEZE.json`.
  - Their compiled objects (`c3cb90d1…`, `031be94e…`) equal the spec's own objects.
  - The spec's bounded builder (240 s / 5 GiB watchdog) is used byte-identically.
- **Environment.** Own objects, then the EXACT handle-reparam `LEAN_PATH` (768 entries), equal to the spec environment minus the spec's own objects.
  - No new supplier object, no bank rebuild.
  - The one directly used DG object, `CompactLocalIsotopy`, resolves to the already pinned object.

| receipt | result | peak RSS |
|---|---|---|
| `SignedBeltDiskTarget-001` | exit 0, zero warnings | 4.09 GB |
| `SignedBeltRawTarget-001` | exit 0, zero warnings | 4.28 GB |
| `SignedBelt-001` | exit 0, zero warnings | 4.75 GB |
| **`GateSignedBelt-001`** | **exit 0, ALL253** (122 private or generated), std3, zero warnings | 4.64 GB |

GateSignedBelt-001 audit counts:

| module | declarations |
|---|---|
| SignedBeltDiskTarget | 7 |
| SignedBeltRawTarget | 12 |
| SignedBelt | 97 |
| AttachingHandleReparamTarget | 4 |
| HandleReparamRawTarget | 12 |
| HandleReparam | 30 |
| AnnularTarget | 14 |
| Annular | 2 |
| CorrectionTarget | 16 |
| Correction | 12 |
| GermTarget | 22 |
| Germ | 25 |

## The construction (`SignedBelt.lean`)

1. **The sign is MEASURED, never chosen.** `negative := decide (det B < 0)`. `S = signedParameter negative` is the literal identity or coordinate-zero reflection, as a continuous linear map with `det S = ±1`. Then `A = e⁻¹ S B⁻¹` has `det A > 0` (`B⁻¹` via `LinearMap.equivOfDetNeZero`).
2. **An explicit smooth GL⁺ path.** Write `A = [[p, q], [r, t]]` with `pt − qr > 0`. Let `a = ((p+t) + i(r−q))/2 = ‖a‖e^{iθ}` (conformal part) and `b = ((p−t) + i(r+q))/2` (anti-conformal part). Then
   `Q(s) = (1 − s + s‖a‖) R_{sθ} + s·[[Re b, Im b], [Im b, −Re b]]`.
   - `Q(0) = I` and `Q(1) = A`;
   - `det Q(s) = (1 − s + s‖a‖)² − s²‖b‖² = (1−s)² + 2s(1−s)‖a‖ + s² det A > 0` on `[0, 1]`;
   - all entries are C∞.

   This is NOT the straight segment between matrices, which may be singular.
3. **Radial precontraction, then the path at a small scale.** `P(t) = c(t) Q(σ(2t − 1))`, `c(t) = 1 − (1 − ℓ) σ(2t)`.
   - For `t ≤ 1/2`, `P(t) = c(t) id` with `c ∈ [ℓ, 1]`. This contracts the ORIGINAL ellipsoid `B(B̄e)` inside itself (it is star-shaped), so it stays in `ξ.target` by the input hypothesis, not by any convexity of `ξ.target`.
   - For `t ≥ 1/2`, `P(t) = ℓ Q(·)` stays in a ball `B(r) ⊆ ξ.target`. Here `ℓ` is chosen only AFTER a compactness bound `M` for `Q` on `[0, 1] × B(B̄e)`, with `ℓ M < r` and `ℓ < r`.
   - `P` and its explicit adjugate inverse are jointly C∞ for ALL real `t`, so `φ(t, v) = (t, P(t) v)` is a global time-preserving `PartialDiffeomorph`.
   - `P(0) = id` and `P(1) = ℓ A`.
4. **The compact isotopy on the WHOLE original disk.** DG `exists_contDiff_compact_isotopy_eqOn_fibers_of_fixed` is applied with fixed set `{0}`, `K = B(B̄e)` (the input disk is not shrunk), time `[0, 1]` and `O = ξ.target`. The WHOLE track `P([0,1]) K ⊆ ξ.target` is supplied. Then `Φ 1 = ℓ A` on the whole original ellipsoid, it fixes `0`, and it has compact support in `ξ.target`.
5. **`Kb`.** `exists_homeomorph_glue` (reused from `HandleReparam`) through the SAME `ξ` gives:
   - compact support `ξ⁻¹(S) ⊆ ξ.source`;
   - `Kb(ξ⁻¹ 0) = ξ⁻¹ 0`;
   - for EVERY `‖w‖ ≤ 1`: `Kb(ξ⁻¹(B(e w))) = ξ⁻¹(ℓ S w)` and `Kb⁻¹(ξ⁻¹(ℓ S w)) = ξ⁻¹(B(e w))`;
   - `B̄(ℓ) ⊆ ξ.target`.
6. **`Eb`.** `exists_cone_extension` (reused) on `(y, z) ↦ (Kb y, z)`, then swapping the product factors, gives `Eb` on the WHOLE original `StandardHandle 2 3`. It:
   - preserves the first coordinate (both directions), the core, and the radial norm;
   - equals `Kb` on the boundary sphere, both directions;
   - preserves the WHOLE attaching region as a SET. It is NOT claimed to fix it pointwise.
7. **The adapter.**
   - `det B₀ ≠ 0` comes directly from `correctionLaws`.
   - `B₀(B̄ e₃) ⊆ ξ.target` comes from `overlapLaws` at `N = 0`.
   - There is no new success assumption.
8. **Raw.** ONE replay of `handleReparamRawTarget_holds` with its SAME witnesses. The adapter is applied inside the existing N5 branch to the SAME `ξ, Γ, e₃`. The new conjunct follows from the accepted whole-handle incidence, at `y := Kb⁻¹ y`, using `(e₃/κ₃)(κ₃ w) = e₃ w` (`κ₃ > 0`), `Kb`'s disk law and `Kb`'s bijectivity. The original `Θ₃`/`Eh` equations are retained verbatim; N5 stays an explicit upstream premise.

The gate's expanded original-data consumer, with the whole level as the room and N5 stated as a premise, gives:
- the measured sign;
- `Kb` and `Eb` with every frozen law;
- `Hc` from the identity, preserving `g` and fixing both ends;
- at EVERY standard attaching point of the ORIGINAL index-three handle, the SIGNED ROUND product law `y = ξ⁻¹(ℓ S w) ∧ m = m((e₂/κ₂) N)` against EVERY closed ORIGINAL `Θ₂` point read at `Kb⁻¹ y`.

## Probe provenance

All runs below are ORIGINAL executions preserved in `build/probes/`; none was reconstructed.

| probe | result | cause |
|---|---|---|
| `001` | 1 error | API layer: a redundant final tactic (`simp` already closed the goal) |
| `002` | 3 errors | a non-existent lemma name; the `ctr` endpoint value under `simp` normalization. Plus linter warnings in `signedCLM` |
| `003` | exit 0, 2 linter warnings | `<;> ring` reached only one goal |
| `004` | 5 errors | `ext` on `E2` maps descended to coordinates (`LinearMap.ext` needed); PD-coercion forms in `rw` (fixed by `trans` with `congrArg`); a convoluted ball inclusion; cascades. Plus deprecations |
| `005` | 2 errors | missing local `bandLevelChartedSpace` instance in the raw projection |
| `006` | exit 0, 1 warning | unused binder `H` in the gate's consumer statement |

## Boundaries kept explicit (NOT claimed)

- **N5.** The global zero-section singleton stays the explicit upstream premise; it is not produced.
- **Sign.** `B₀` keeps EITHER determinant sign. The negative sign is retained by the literal coordinate-zero reflection. No positivity is assumed or produced.
- **What `Kb`/`Eb` are.** They are SOURCE homeomorphisms: not a second ambient `W` isotopy, not smooth at the cone centre, and `Eb` does not fix the attaching region pointwise.
- **Radii.** The INPUT whole original `e₃`-disk is used in full. Only the OUTPUT round radius `ℓ` is chosen small.
- **Not claimed:** remote-cell avoidance, the reference-pair transfer, M3/N6 cancellation, DET, the full theorem.

| remaining leaf | status |
|---|---|
| original `ξ`/`R` caps → the FIXED reference caps (`ReferencePair.φ2_apply`/`φ3_apply`: cylinder boundary `(0, w)` and cone boundary `(N, 1−‖N‖)`), with full pointwise parameters | OPEN |
| literal marked relative adjunction (lower-boundary / vertical-side compatibility, other-cell data, both original `Θ` marks) | OPEN |
| remote-cell protection of the annular support | OPEN |
| N5 Whitney/DET singleton producer | OPEN (owned elsewhere) |
| M3/N6 cancellation, same-`W` proper product, original 4D theorem | OPEN |

## Discipline

- No push.
- No foreign file edited; the spec packet is read only, and its targets and builder are copied, not modified.
- No model or session started.
- No account, payment or permission change.
- Earlier frozen bytes are unchanged.
- The commits were made after an empty-index check.
