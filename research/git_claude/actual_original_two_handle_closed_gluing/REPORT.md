# CL-ACTUAL-ORIGINAL-TWO-HANDLE-CLOSED-GLUING — report

- **Lane.** Claude-Q author.
  - Contract: integration `8176e4fd8` (`coord/lead/tasks/CL-ACTUAL-ORIGINAL-TWO-HANDLE-CLOSED-GLUING/TASK.md`).
  - Spec and scoped review: codex-desk `06fc2753c966d89deb9f71699214fa7443f57bcd`, `research/git_codex/actual_two_handle_closed_gluing_next/`, read only. That directory is clean.
  - Worktree `claude-q`, branch `agent/claude-q`, new exclusive scope `research/git_claude/actual_original_two_handle_closed_gluing/`.
  - Consumed, not redone:
    - the whole-cell incidence `5ae5ce1db`/`415f7e977` (scoped PASS `06fc2753c`);
    - the existing closed-quotient gluing `ActualReferenceFaceUnionProof.exists_union_homeomorph`.
  - The incidence is NOT reproved.
  - All 32 freeze files re-check OK.
- **Result: the leaf and the FULL target are PROVED**, std3 only.
  - `Poincare4D.ActualTwoHandleClosedGluingNext.compactClosedGluingLeafTarget`, by `Poincare4D.ActualTwoHandleClosedGluingProof.compactClosedGluingLeaf_holds`.
  - `Poincare4D.ActualTwoHandleClosedGluingNext.originalTwoHandleClosedGluingTarget` (FULL original telescope), by `Poincare4D.ActualOriginalTwoHandleClosedGluingProof.originalTwoHandleClosedGluingTarget_holds`.
  - The REAL producer is compiled against the FROZEN raw consumer (`@exactOriginalTwoHandleClosedGluingRaw originalTwoHandleClosedGluingTarget_holds`).
- **Commits and gate.**
  - Git ACK: `c25c259af`.
  - Freeze: `beb49e7ff`.
  - Proof: `ff4e0a9bcb228a1df5a2639b3e88b6cc7557bb2c`.
  - **GateTwoHandleClosedGluing-001 passes: ALL27, std3, zero warnings.**

## Source / object / receipt binding

- **Frozen files.** Byte-identical to the integration task copies and to the review packet (review receipts `-001`). Both objects equal the review objects.

  | file | source sha256 | object |
  |---|---|---|
  | `OriginalTwoHandleClosedGluingTarget.lean` | `0e8370cb…` | `feb94e4b…` |
  | `OriginalTwoHandleClosedGluingRaw.lean` | `77a12d9c…` | `48f396c0…` |
  | `ClosedGluing.lean` (proof) | `84bb3bcd…` | `67717525…` |
  | `OriginalTwoHandleClosedGluing.lean` (proof) | `cbb0a5ac…` | `736134e9…` |
  | `GateTwoHandleClosedGluing.lean` | `824458b5…` | `62ead10d…` |

- **Builder.** The review's bounded builder, byte-identical (`cc8227c4…`, 240 s / 5 GiB).
- **Environment.** Own objects, then the EXACT review `LEAN_PATH` minus the review objects directory (781 entries). No supplier was rebuilt.

| receipt | result | peak RSS |
|---|---|---|
| `OriginalTwoHandleClosedGluingTarget-001`, `OriginalTwoHandleClosedGluingRaw-001` (freeze) | exit 0, zero warnings | 4.44 / 4.46 GB |
| `ClosedGluing-001` | exit 0, zero warnings | 4.42 GB |
| `OriginalTwoHandleClosedGluing-001` | exit 0, zero warnings | 4.56 GB |
| **`GateTwoHandleClosedGluing-001`** | **exit 0, ALL27** (18 private or generated), std3, zero warnings | 4.80 GB |

Gate counts: `OriginalTwoHandleClosedGluingTarget` 21, `OriginalTwoHandleClosedGluingRaw` 1, `ClosedGluing` 2, `OriginalTwoHandleClosedGluing` 1, gate 2. `collectAxioms` is transitive.

## The leaf (`ClosedGluing.lean`)

`compactClosedGluingLeaf_holds` uses ONLY the existing `exists_union_homeomorph`. No new general topology is added.

- **Sources.** `L = range actualCell` (compact: the continuous image of the compact `K`) and `R = range a₂ ∪ range a₃` (compact: continuous images of the compact standard faces).
- **Seam.** `A = {p : L × R | p.1 = p.2}`, with the two projections.
- **Maps.** The actual maps are the subtype inclusions. The model maps are `x ↦ D x` and `y ↦ Q y`, the SAME `D` and `Q`.
- **Fibres.** Both quotient fibre relations are the seam relation: for the actual maps by definition; for the model maps by the supplied closed equality iff.
- **Unions.**
  - Source: `range actualCell ∪ (range a₂ ∪ range a₃) = range actualCell ∪ range a₃`, by `range a₂ ⊆ range actualCell`.
  - Target: `range D ∪ range Q = H2 ∪ referenceMarkedFaces`, by surjectivity.
  - Both are transported by `Homeomorph.setCongr`.
- **Pointwise laws.** `G (cell q) = D (cell q)`, `G (a₃ w) = Q (a₃ w)`, and `G x = Q x` for EVERY marked `x`. They come from the defining law `G0 (toUnion s) = toUnion s`.

`closedWholeCellFace_of_incidence` DERIVES both leaf hypotheses from the existing original outputs, adding no premise.
- **On `a₃`.** The proved incidence `hInc`, `Dtwo.every_original_cell_point` and `hQ₃` give `cell q = a₃ (m, w) ↔ D-value = Q-value`.
- **On `a₂`.**
  - The original formula `a₂ (N, y) = H₂ (cellCopy (Θ₂⁻¹ (κ₂ N, Kb⁻¹ y)))`, `Dtwo.outgoing_formula` (so `sourceEquiv = (N, y)`) and `hQ₂` give `D (a₂ (N, y)) = Q (a₂ (N, y))`.
  - The injectivity of `D` then gives the iff.
  - The same formula gives `range a₂ ⊆ range actualCell`.
- **Continuity.** The actual cell map `q ↦ H₂ (cellCopy ⟨.inl p₂, q⟩)` is continuous by `continuous_adjunctionCell`.

## The full original target (`OriginalTwoHandleClosedGluing.lean`)

- **ONE call** of the proved `originalTwoHandleOverlapTarget_holds` (`5ae5ce1db`). There is no replay, no N3 re-run and no new parametrization.
  - Its SAME telescope and EVERY witness are kept.
  - At each meeting, under the explicit N5, `closedWholeCellFace_of_incidence Dtwo a₂ a₃ Q law2 hQ2 hQ3 hInc` is appended inside the SAME `Dtwo` existential.

### The gate's raw consumers

- **The frozen raw consumer.** `@exactOriginalTwoHandleClosedGluingRaw originalTwoHandleClosedGluingTarget_holds`.
- **`retains_original_two_handle_overlap`.** The new target projects back to `originalTwoHandleOverlapTarget`.
- **`originalTwoHandleClosedGluing_consumer`.** It is spliced from the FROZEN full target: `closedWholeCellFaceConclusion …` is unfolded to its LITERAL content. It adds two DERIVED conjuncts:
  - the glued chart sends the WHOLE original cell ONTO the WHOLE fixed `H2`;
  - every original incoming point goes to its fixed `φ3 (Ec₃ (m, ±w))` mark.

## Probe provenance

- Six development runs, all archived by the runner BEFORE running, in `build/probes/`. 2 failed and 4 exited 0. None was killed.
- `PROBE_PROVENANCE.md` gives each run's cause from its own log.
- No official `build.py` attempt failed.

## Boundaries kept explicit (NOT claimed)

- **N5.** The inherited global zero-section singleton stays an EXPLICIT premise; root owns the Whitney branch. Geometric cancellation remains conditional on it.
- **What this is.** It gives only the compact CLOSED chart of the whole two-handle plus the incoming three-face. It is not an open-overlap statement: no equality of two maps on any open overlap is assumed or claimed.

| remaining leaf | status |
|---|---|
| compact closed gluing of the SAME whole two-cell and SAME `Q` (leaf and full original) | **PROVED here** |
| whole three-handle / global lower comparison with `ReferencePair.cp3Target` | OPEN |
| relative collar/pair correction on an OPEN overlap; vertical/corner compatibility | OPEN |
| support extension; remote protection; same-`W` product | OPEN |
| N5 Whitney/DET singleton producer | OPEN (root) |
| actual cancellation, original 4D theorem | OPEN |

## Discipline

- No push.
- No foreign file edited; the frozen files and builder are copied, not modified.
- No model, agent or session started.
- No account, payment, quota or security change.
- Earlier frozen bytes are unchanged.
- Every commit was made after an empty-index check. Ignored scope files were force-added only within this scope.
