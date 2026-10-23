# CL-ACTUAL-SAME-LOWER-ADJUNCTION-FOOTPRINT — report

- **Lane.** Claude-Q author.
  - Contract: integration `5fde5f214c6f07b2ad58c493ca0c3af0a0231537` (`coord/lead/tasks/CL-ACTUAL-SAME-LOWER-ADJUNCTION-FOOTPRINT/TASK.md`).
  - Spec and review: codex-desk `b22746c6b0ab836515fd44012c8132cd7db0583d`, `research/git_codex/actual_same_flow_fived_pullback_review/`, read only. That directory is clean.
  - Worktree `claude-q`, branch `agent/claude-q`, new exclusive scope `research/git_claude/actual_same_lower_adjunction_footprint/`.
  - Consumed, not redone:
    - the same-flow pullback `4fba70f19`/`1cfdaee25` (assembly review PASS `b22746c6b`);
    - `sameActualBaseAdjunction`;
    - `inFace` and its lemmas.
  - All 29 freeze files re-check OK.
- **Result: BOTH frozen targets are PROVED**, std3 only.
  - `Poincare4D.ActualSameFlowLowerAdjunctionSpec.sameLowerAdjunctionTarget`, by `Poincare4D.ActualSameLowerAdjunctionProof.sameLowerAdjunctionTarget_holds`.
  - `Poincare4D.ActualOriginalLowerAdjunction.originalLowerAdjunctionTarget` (the FULL original-data telescope), by `Poincare4D.ActualOriginalLowerAdjunctionProof.originalLowerAdjunctionTarget_holds`.
- **Commits and gate.**
  - Git ACK: `e44ec27fd`.
  - Freeze: `7828413d0`.
  - Proof: `7b417b70d2cefd8a1622747597de01c6d660a424`.
  - **GateSameLowerAdjunction-001 passes: ALL79, std3, zero warnings.**

## Source / object / receipt binding

- **Targets.** Byte-identical to the integration task copies and to the review packet (review receipts `SameLowerAdjunctionTarget-002`, `OriginalLowerAdjunctionTarget-001`). Both objects equal the review objects.

  | target | source sha256 | object |
  |---|---|---|
  | `SameLowerAdjunctionTarget.lean` | `e109e579…` | `e5650c58…` |
  | `OriginalLowerAdjunctionTarget.lean` | `c710552a…` | `bc65c94e…` |

- **Proofs.**

  | module | source sha256 | object |
  |---|---|---|
  | `SameLowerAdjunction.lean` | `56d97c20…` | `53be0d9f…` |
  | `OriginalLowerAdjunction.lean` | `1690587b…` | `13dc252b…` |
  | `GateSameLowerAdjunction.lean` | `df43f4b1…` | `8924aec7…` |

- **Builder.** The review's bounded builder, byte-identical (`cc8227c4…`, 240 s / 5 GiB).
- **Environment.** Own objects, then the EXACT review `LEAN_PATH` minus the review objects directory (778 → 778 entries). No supplier was rebuilt.

| receipt | result | peak RSS |
|---|---|---|
| `SameLowerAdjunctionTarget-001` (freeze) | exit 0, zero warnings | 4.54 GB |
| `OriginalLowerAdjunctionTarget-001` (freeze) | exit 0, zero warnings | 4.42 GB |
| `SameLowerAdjunction-001` | exit 0, zero warnings | 4.42 GB |
| `OriginalLowerAdjunction-001` | exit 0, zero warnings | 4.54 GB |
| **`GateSameLowerAdjunction-001`** | **exit 0, ALL79** (42 private or generated), std3, zero warnings | 4.78 GB |

Gate counts: `SameLowerAdjunctionTarget` 32, `OriginalLowerAdjunctionTarget` 15, `SameLowerAdjunction` 27, `OriginalLowerAdjunction` 1, gate 4. `collectAxioms` is transitive.

## The helper (`SameLowerAdjunction.lean`)

The inputs are the frozen ones: the SAME `C₂`/`C₃`/`H₂`/`L`/`p₃`/`Θ₃`/`Fh`/`Hc`/`Ec₃`/sign, and the SAME `pb` over the SAME `Nb`. There are four hypotheses:
- `g ∘ Hc = g`;
- `(Fh x).2 = x.2`;
- `a₃ = inFace … Hc`;
- the `Q` law on the incoming face.

These are existing original-producer outputs, NOT premises of the final theorem.

1. **Base and realization (step A).**
   - `sameActualBaseAdjunction C₂ C₃ H₂ L Hc` is called ONCE.
   - Its ONE `B` gives `base_formula`, `base_inverse_formula` and `base_fixed`.
   - Its ONE `Φ` realizes the SAME full `C₃.scales.cut.inclusion` with the attaching map `B ∘ L⁻¹ ∘ C₃.attaching`, as the actual upper sublevel `{g ≤ C₃.upperCut}`.
   - It comes with `every_original_cell` and `every_original_lower`.
   - This realization handles every actual cell, including unrelated ones. It is NOT a claim that those cells are fixed by a cancellation.
2. **Lower footprint (step B).** `lowerRestrict` is a generic homeomorphism.
   - It sends `{z // H₂ z ∈ pb.actualOpen}` to `{y : pb.modelOpen // y ∈ modelLowerRegion}` by `z ↦ pb.equiv ⟨H₂ z, _⟩`.
   - It lands in the model lower region by `pb.lower_iff`, because `H₂` lands in `{g ≤ s}`.
   - Its inverse is `H₂⁻¹ ∘ pb.equiv⁻¹`.
   - `lower_formula` holds by `rfl`.
3. **Face coordinates (step C).** `fibreScale` is an explicit homeomorphism.
   - It sends `(m, z) ↦ ((Fh⁻¹ (m, z)).1, κ₃⁻¹ z)`, with inverse `(m, w) ↦ ((Fh (m, κ₃ w)).1, κ₃ w)`.
   - Both inverse laws use that `Fh⁻¹` also preserves the second coordinate.
   - `κ₃ > 0` is the original `kappa₃_pos`.
   - `faceCoordinates = Θ₃ ≫ fibreScale` covers the WHOLE incoming face. The two exact equations `(Θ₃ q).2 = κ₃ • (fc q).2` and `(Θ₃ q).1 = (Fh ((fc q).1, κ₃ • (fc q).2)).1` are proved pointwise, not as a range assertion.
4. **Whole attaching square (step D).** Take ANY original `q`, with the literal original cut face `⟨⟨.inl p₃, q⟩, _⟩`.
   - `faceCoordinates⁻¹ (fc q) = q` turns the supplied `a₃ (fc q) = inFace … (fc q)` into `Hc (H₂ (L⁻¹ (C₃.attaching aq)))`.
   - Since `attaching aq` is literally `⟨allCellMap ⟨.inl p₃, q⟩, _⟩`, this holds by `rfl` up to proof irrelevance.
   - The SAME `B` formula gives `H₂ z = a₃ (fc q)` for `z = B (L⁻¹ (C₃.attaching aq))`.
   - `pb.whole_original_marks` gives footprint membership, and the `Q` law gives the value `φ3 (Ec₃ (m, ±w))`.
   - No truncated radius and no fresh parametrization are used.

## The full original target (`OriginalLowerAdjunction.lean`)

- **No replay** (step E). The proved `originalFiveDPullbackTarget_holds` (`4fba70f19`) is used once.
  - Kept from its telescope: the SAME `C₂`/`C₃`/`H₂`/`lo₃`/`hi₃`/`R₃`/`B₃`/`L`/`Θ₂`/`Θ₃`/`Os`/`Ts`.
  - Kept at each meeting, under the explicit N5:
    - the SAME `ξ`/`Γ`/`R`/`Fh`/`Ehκ`/sign/`Kb`/`Eb`/`Hc`/caps;
    - the SAME `a₂`/`a₃`, the whole `Ehκ` attaching square and `Q`;
    - the SAME `Nb`/`pb` and the final incidence.
- **The helper's hypotheses come from that SAME branch.**
  - `g ∘ Hc 1 = g`, from the isotopy conjunct.
  - `hF2`.
  - The `Q` law `hQ₃`.
  - `a₃ = inFace … (Hc 1)`, read off the literal original formula `a₃ (m, w) = Hc 1 (H₂ (L⁻¹ ⟨_, h⟩))`. The two differ only in proof-irrelevant membership witnesses.
- The helper is then applied to that SAME `pb`. No new N5, footprint, adjunction or success premise is introduced.

### The gate's raw consumers

- **`expand`.** It turns ANY `SameLowerAdjunctionFootprint` (with the face `Q` law) into literal content:
  - ONE `B`/`Φ`/`fc`, with the base formula, the fixed points, every cell and every lower point;
  - the lower footprint is EXACTLY the model lower region of `pb.modelOpen`, hit by `pb.equiv ∘ H₂` (both directions);
  - both `Θ₃` equations;
  - for EVERY original `q`:
    - the realized gluing `Φ (cell q) = Φ (lower z)` at the literal `z = B (L⁻¹ (C₃.attaching q))`, by `adjunction_coherence`;
    - `H₂ z = a₃ (fc q)` with the SAME `a₃`, DERIVED from the package by injectivity of `pb.equiv`;
    - the `φ3` value.
- **`sameLower_consumer`.** The same content, for the helper's inputs.
- **`originalLowerAdjunction_consumer`.** It is spliced from the FROZEN original target; the only change is that the bare `Nonempty (SameLowerAdjunctionFootprint …)` becomes the expanded content at `Hc 1`. It holds on the whole original telescope, at EVERY transverse meeting, under the explicit N5.
- **`toOriginalFiveDPullback`.** It projects the new original target back to the old `originalFiveDPullbackTarget`, and is applied to the proof.

## Probe provenance

- Ten development runs, all archived by the runner BEFORE running, in `build/probes/`. 4 failed and 6 exited 0. None was killed.
- `PROBE_PROVENANCE.md` gives each run's cause from its own log.
- No official `build.py` attempt failed.

## Boundaries kept explicit (NOT claimed)

- **N5.** The inherited global zero-section singleton stays an EXPLICIT premise. Geometric cancellation remains conditional on it.
- **What this is.** It closes the first actual original lower-base and full attaching-square consumer: the SAME base transport, the SAME full `C₃` adjunction realization, and the SAME `pb` footprint values on every original attaching point.
- **What this is not.**
  - It does NOT identify the arbitrary entire original lower sublevel with a Euclidean model slab; only the footprint inside `pb.actualOpen` is compared.
  - `Hc` preserving bottom and top does NOT give the missing Morse lower-face square.

| remaining leaf | status |
|---|---|
| same lower adjunction and whole original attaching square on the SAME `pb` (helper) | **PROVED here** |
| full original telescope exporting that package | **PROVED here** |
| extension compatible with the ORIGINAL `C₂` lower Morse inclusion and BOTH whole source handles | OPEN |
| whole vertical side/collar and corner squares in the same parameterization | OPEN |
| actual support control away from other cells/regions | OPEN |
| transfer of `ReferencePair.cp3Target_holds` to the original pair; same-`W` product | OPEN |
| N5 Whitney/DET singleton producer | OPEN (owned elsewhere) |
| global relative extension, actual cancellation, original 4D theorem | OPEN |

## Discipline

- No push.
- No foreign file edited; the targets and builder are copied, not modified.
- No model, agent or session started.
- No account, payment or security change.
- Earlier frozen bytes are unchanged.
- Every commit was made after an empty-index check.
- The freeze commit was amended once, locally, before any later commit, to add three ignored freeze files (`TARGET_FREEZE.sha256` and the two target logs) with `git add -f`.
