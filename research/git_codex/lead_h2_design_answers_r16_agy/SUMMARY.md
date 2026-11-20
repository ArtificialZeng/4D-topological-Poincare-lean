# LEAD-R16-AGY-H2Q — Summary of Recommendations

Ordered by how much later work (H2 leaves, H3 `JointExportR4`/`INIT`, H456, H6 `Itinerary`) depends on each choice:

1. **Q1 (Initial piece & parity):** Retain `w.select 0 = 0`, add `∀ i, w.select i % 2 = i % 2`, keep `Odd (w.finish i - w.middle i)`, and pin `w.finish i = w.first (i + 1)` (unblocks H3 `INIT`/`FLOW`/`SUPPORT`, H456 `removed 0 = ∅`, H6 `cover`, and Q6 `S³_{i+1}`).
2. **Q2 (Carvings & opens):** Replace literal `A2Target` shell unions by collar push-off images and replace literal `B1Target`/`SlabInclusions` inclusions by push-off + corner-retraction maps (fixes a **provable falsity** in `B1Target`/`FrameData` from `faces_disjoint` and protects `slabFacesTargetR21`).
3. **Q6 (Diagram 10.6):** Confirm closed-difference `closure ((L.B (i+1)).lower \ (L.Z i).upper)` for `S³_{i+1}`, strengthen `E2Incidence` to `∀ i ≥ 1` nonemptiness + A2e face incidence, and defer exact vertex labels / `[0,1]..[0,2]` heights until printed p. 444 Diagram 10.6 is checked.
4. **Q3 (B3 joins):** Normalize `NativeCut.before` to the `-S.V` product-collar extension up to `above` (fixes a **provable falsity** in `B3aTarget`+`B3bTarget` at `Z.side`) and require level-preserving `opening.push` in `B3bTarget` so `S.f (final x) = regular.height x` matches `ChunkMorse` and `FlowExportR3`.
5. **Q7 (C3 & H3):** Target enlarged-pair `classToTailTargetR21` for C3 (`C3Literal` fails on carved away-slabs), keep `INIT`/`MIDDLE`/`JointExportR4` outside `H2TargetR21` and `H2FStatements.lean`, and add characteristic-cell normalization to `COMPARE` in the H2→H3 scope (ruling out zero maps).
6. **Q5 (D1 reorder):** Keep individual-cell isotopies (fixing `X.lower ∪ X.upper` simultaneously is false), add support in `Z.carrier \ Z.side` and `B ∩ X ⊆ (B.upper ∩ X.lower) ∪ (B.side ∩ X.side)` for H3 flow gluing and H6 `side_eq`, and leave dual trivial disks inside D2.
7. **Q4 (C2 slides):** `NO CHANGE` to `C2Target`; keep oriented band-sums internal to C2 (internally expanding `ColOp.slide` to `|c|` unit `±1` slides, matching H3's presentation-level `HandlePassCertificate`).

## Two recommendations we are least sure of
- **Q6 (Diagram 10.6):** Diagram 10.6 (`F:3605`) is blank and `F:3737–3739` is truncated in local OCR, leaving `S⁵_i/S⁶_{i+1}` vs frozen `H3TargetR2.SlabLevelsR2.M2_in` (which reuses one index `slab 4` at `i` and `i+1`) and `LegacySlabs.source_in`/`target_in` boundary scope uncheckable without the printed figure.
- **Q3 (B3b level-preserving `opening.push`):** While `B3aTarget`+`B3bTarget`'s refutation is certain, requiring `S.f (final x) = regular.height x` assumes `A3`'s `RoundedInput` already carries the smooth horizontal faces (horizontal-only/stationary `push`); if `A3`/`A4` needs a vertical chamfer strictly inside `Z.lower`/`Z.upper`, `B3bTarget` must instead require smooth `push (1, ·)` and let `FlowExportR3` rescale.
