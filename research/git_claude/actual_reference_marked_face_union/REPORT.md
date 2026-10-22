# CL-ACTUAL-REFERENCE-MARKED-FACE-UNION — report

- **Lane.** Claude-Q author.
  - Contract: integration `1061c8a05` (`coord/lead/tasks/CL-ACTUAL-REFERENCE-MARKED-FACE-UNION/TASK.md`).
  - Frozen spec and proved base-square supplier: codex-desk `06602a056a22050ed3d33465b19f4e28ea42b834` (`research/git_codex/actual_reference_relative_adjunction_next_spec`), read only. Its working tree is identical to that commit.
  - Worktree `claude-q`, branch `agent/claude-q`, new exclusive scope `research/git_claude/actual_reference_marked_face_union/`.
  - Every earlier scope was only imported. All 24 freeze files re-check OK.
- **Result: the frozen target is PROVED**, std3 only. `Poincare4D.ActualReferenceRelativeAdjunction.originalReferenceFaceUnionTarget`, by `Poincare4D.ActualReferenceFaceUnionProof.originalReferenceFaceUnionTarget_holds`.
- **Commits and gate.**
  - Git ACK: `76f121f4e1b096d2603c64f5ea8386edd9929205`.
  - Freeze: `eb8ae1479bd34c26c34a033056aa34d498c21cc8`.
  - Proof: `3728f4860b140a0d0bba51c1e795014cbcbbb7e2`.
  - **GateFaceUnion-001 passes: ALL456, std3, zero warnings.**

## Source / object / receipt binding

- **Copied byte for byte:**
  - the target `OriginalReferenceAdjunctionTarget.lean` `af857951…`, equal to the spec's `TARGET_FREEZE.json`;
  - its imported, already-proved helper `ActualReferenceBaseAdjunction.lean` `b39575fa…`.
  - Both compiled objects equal the spec's own objects.
  - The proved `originalBaseAdjunctionTarget_holds` (`OriginalReferenceBaseProducer`) is neither copied nor duplicated.
- **Builder.** The spec's bounded builder (240 s / 5 GiB), byte-identical.
- **Environment.** Own objects, then the EXACT spec `LEAN_PATH` minus the spec objects directory (772 entries).
  - No supplier was rebuilt.
  - The reference-cap supplier resolves to my `ReferenceCaps` object, equal to its `ReferenceCaps-001` receipt.
  - The one new direct import, DG `Attachment.AdjunctionHomeomorph`, resolves to the already-present DG overlay object (entry 12). That entry also supplies the `Attachment.Union` the cut library imports.

| receipt | result | peak RSS |
|---|---|---|
| `ActualReferenceBaseAdjunction-001` | exit 0, zero warnings | 4.10 GB |
| `OriginalReferenceAdjunctionTarget-001` | exit 0, zero warnings | 4.14 GB |
| `FaceUnion-001` | exit 0, zero warnings | 4.62 GB |
| **`GateFaceUnion-001`** | **exit 0, ALL456** (205 private or generated), std3, zero warnings | 4.59 GB |

GateFaceUnion-001 audit counts:

| module | declarations |
|---|---|
| OriginalReferenceAdjunctionTarget | 19 |
| ActualReferenceBaseAdjunction | 11 |
| FaceUnion | 39 |
| GateFaceUnion | 1 |
| ReferenceCaps | 101 |
| OriginalReferenceCapsTarget | 11 |
| OriginalReferenceRawTarget | 12 |
| ReferenceWholeFace | 5 |
| ReferenceCapConsumer | 4 |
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

The audit runs at the END of the gate, so it covers the gate's own consumer theorem.

## The construction (`FaceUnion.lean`)

1. **ONE replay** of the reference-cap raw producer `signedReferencePairRawTarget_holds` (`96d2cc560`), with its SAME:
   - `C₂/C₃/H₂/L/Θ₂/Θ₃`;
   - measured sign, `ell`, `Kb/Eb`;
   - `Fh`, `Hc`;
   - caps `Kc₂/Kc₃` and source maps `Ec₂/Ec₃`.

   The richer supplier law `handleReparamLaws` is read from the same branch; only `(Fh q).2 = q.2` is used. There is no new normalization. N5 is used only as the original explicit implication.
2. **The two actual whole faces in the original `W`**:
   - `a₂ (N, y) = H₂(cellCopy(Θ₂⁻¹(κ₂ N, Kb⁻¹ y)))` on the WHOLE outgoing face `ClosedCell 2 × S²`;
   - `a₃ (m, w) = Hc 1 (H₂(L⁻¹(allCellMap(Θ₃⁻¹((Fh(m, κ₃ w)).1, κ₃ w)))))` on the WHOLE incoming face `S² × ClosedCell 2`.

   The lower-set membership is DERIVED from `cellMap_lower_iff` on the incoming face; it is not chosen. The closed rims are kept.
   - **Continuity**: composition, using `continuous_adjunctionCell`, `continuous_allCellMap`, the homeomorphisms and `Hc 1`.
   - **Same-side injectivity**, from the actual source constructions and NOT from the cross incidence:
     - `cellCopy` is injective because its union realization `unionHomeomorph_cell` IS the injective `allCellMap`;
     - `allCellMap_injective`;
     - the `Θ`s, `H₂`, `L`, `Hc 1`, `Kb` and `Fh` are homeomorphisms;
     - `κ₂, κ₃ > 0`;
     - `Fh` preserves the normal coordinate.
3. **The fixed reference faces.** `b₂ (N, y) = φ2 (Ec₂ (N, y))` and `b₃ (m, w) = φ3 (Ec₃ (m, signedClosedParameter negative w))`.
   - They are continuous and injective.
   - Their union EQUALS the independently fixed `referenceMarkedFaces` (`referenceMarkedFaces_eq`), by the boundary laws `Ec₂ (N, y) = (N, Kc₂ y)`, `Ec₃ (m, w) = (Kc₃ m, w)` and the measured reflection being an involution. The codomain is never redefined as an image.
4. **Cross fibres on the seam** `(N, w) : ClosedCell 2 × ClosedCell 2`, with `l (N, w) = (N, ξ⁻¹(ell • ±w))` and `r (N, w) = (R⁻¹(e₂ N), w)`:
   - actual side: the ORIGINAL raw incidence (at `(κ₂ N, Kb⁻¹ y)`, with `(e₂/κ₂)(κ₂ N) = e₂ N`);
   - reference side: the spec's proved `signed_whole_reference_incidence`.
5. **Gluing** (`exists_union_homeomorph`).
   - Each sum `L ⊕ R` of compact faces maps continuously onto its literal union in a Hausdorff space. That map is closed, hence a quotient map.
   - DG `adjunctionHomeomorphOfFibers` is applied to the actual faces and to the reference faces, and the two are composed.
   - It is followed by `Homeomorph.setCongr` onto `referenceMarkedFaces`.
   - Both pointwise laws hold on the ENTIRE faces.

### The gate's expanded original-data consumer (`originalFaceUnion_consumer`)

It USES the proved target. At EVERY transverse meeting, under the explicit N5 premise, it gives the literal face formulas and the pointwise `Q` laws, plus:
- **compactness** of the actual union in `W`;
- **inverse marks on the LITERAL fixed faces**: `Q⁻¹(φ2 (N, y)) = a₂ (N, Kc₂⁻¹ y)` and `Q⁻¹(φ3 (m, w)) = a₃ (Kc₃⁻¹ m, ±w)`;
- **the seam law in ORIGINAL coordinates**: `a₂ (N, y) = a₃ (m, w) ↔ y = ξ⁻¹(ell • ±w) ∧ m = R⁻¹(e₂ N)`.

## Probe provenance

- Every development run was archived automatically, BEFORE editing, by the new runner: 11 runs, sources and original logs, in `build/probes/`.
  - **5 failed.** Four exited with errors. Run 003 was killed by my own 240 s watchdog at 4.43 GB; root did not intervene.
  - **6 passed.**
- `PROBE_PROVENANCE.md` lists each run's cause from its own log. It also records one non-Lean generator assertion stop. Nothing is reconstructed.
- No official `build.py` attempt failed.

## Boundaries kept explicit (NOT claimed)

- **N5.** The global zero-section singleton stays the explicit upstream premise.
- **What `Q` is.** `Q` is a homeomorphism of the CLOSED MARKED FACE UNION only. It is not:
  - a neighbourhood or the whole 5D handle union;
  - a relative adjunction;
  - an ambient extension;
  - a product.
- **Source maps.** `Ec₂`/`Ec₃` remain source maps; none is promoted to an ambient map.
- **Remaining relative squares:**
  - the lower face;
  - the vertical collar and side, with corners;
  - the complete base footprint. For the second stage this must use the real `B ∘ L⁻¹ ∘ C₃.attaching`, including the attaching points outside the outgoing `Θ₂` face.

  Remote-cell protection and N5 production are also separate.

| remaining leaf | status |
|---|---|
| actual closed marked face union ≅ fixed reference union, both pointwise marks | **PROVED here** |
| lower-face, vertical-side/collar and complete base-footprint relative squares (the actual relative 5D adjunction footprint) | OPEN |
| remote-cell protection | OPEN |
| N5 Whitney/DET singleton producer | OPEN (owned elsewhere) |
| product transfer via `ReferencePair.cp3Target_holds`, M3/N6 cancellation, same-`W` product, original 4D theorem | OPEN |

## Discipline

- No push.
- No foreign file edited; the spec packet is read only, and its two files and builder are copied, not modified.
- No model, agent or session started.
- No account, payment or security change.
- Earlier frozen bytes are unchanged.
- Every commit was made after an empty-index check.
