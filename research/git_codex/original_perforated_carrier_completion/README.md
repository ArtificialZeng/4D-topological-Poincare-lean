# Original perforated carrier: completion of DS057

The terminal is
`DS057OriginalPerforatedCarrier.original_perforated_carrier` in
`OriginalPerforatedCarrierCompletion.lean`.

This implements the original seven-conclusion contract from
`integration/coord/dispatch/deepseek-original-perforated-carrier/TypeSmoke.lean`,
using `TopFaces` and the three compiled terminals imported from DeepSeek's
`OriginalPerforatedCarrier`. There is no replacement definition of the original
faces, order, manifold carrier, holes, chart, radii or old set D.

## Proven original conclusions

With the exact original hypotheses, selected top faces, original low cut m,
and actual chart χ, c[s] and radius ρ[s], write
`A j = manifoldCarrier R S L order χ D j`,
`hole s = χ '' (c s '' ball 0 (ρ s))`,
`closedHole s = χ '' (c s '' closedBall 0 (ρ s))`, and
`shell s = (χ '' cell R s.val) \ hole s`. Then:

1. A m meets each whole top cell exactly in its original lower trace.
2. A m is disjoint from the union of original closed holes.
3. A m together with all shells is exactly A n minus all open holes.
4. D is disjoint from all original closed holes.
5. Removing those open holes leaves D unchanged.
6. Each shell is exactly the χ/c image of the closed unit ball minus its original
   radius-ρ open ball, retaining the inner and outer boundaries.
7. Every original C inside the selected cell union, after deleting all closed
   holes, is covered by A m and the shells.

The original 0 < ρ[s] < 1/2 assumptions are retained; no radius or chart is
rechosen. The original finite-R/T2 assumptions remain in the terminal even
though several constituent set-theoretic lemmas need fewer hypotheses.

## Provenance and scope of the takeover

DeepSeek proof `916a50f1` / follow-up `8cdc30b3` already proves conclusions 1,
4 and 5. These are imported, not copied or recompiled here. Its `755f9bd8`
partial handoff explicitly records the other work as unfinished. That commit's
`DRAFT-part2.lean.txt` supplied substantial proof text for `shell_eq`,
`carrier_disjoint_closedHole`, `top_cells_disjoint`, `faces_decomp`, and `coverage`.
Those helpers retain DeepSeek attribution; Codex completed their compilation.

Two draft errors were corrected precisely:

* the low-carrier witness needs `Set.mem_iUnion₂.mpr` before the nested union data;
* `hnotlow` must compare the **index** `(order.symm a).val` to m. The draft instead
  compared `(order (order.symm a)).val`, a Finset, to the natural number m.
  This was not a missing argument of `previousFaces`.

Codex supplied `carrier_eq_low_union_top`, `perforated_carrier_eq`, and the final
seven-conclusion assembly. In particular the prefix/closed-hole proof consumes
DeepSeek's established trace equality directly; it does not redo the subface
argument. Equal-cardinality top-cell disjointness separates other holes in the
final equality. No DeepSeek worktree, source, task or definition was modified.

## Validation and consumer

Official Lean 4.35.0 darwin_aarch64; successful source hash and exact command in
`build/OriginalPerforatedCarrierCompletion-003.json`. Exit 0, zero warnings.
Eight newly exposed public declarations have only `propext`, `Classical.choice`,
`Quot.sound`, including the final terminal's entire transitive dependencies.
The successful log prints the final complete type. This is author kernel/axiom
verification, not an independent semantic review of the assembled theorem.

```sh
python3 research/git_codex/original_perforated_carrier_completion/compile.py \
  OriginalPerforatedCarrierCompletion
```

The saved environment reuses the prior DS057 and other producer objects; no
upstream producer was rebuilt. The end-to-end consumer is
`actual_perforated_compact_extension/ActualPerforatedCompactExtension.lean`,
which uses these exact original carriers and keeps its already selected charts.
This set-theoretic package does not by itself prove a global immersion,
smoothing, Casson standardness, DET, or Freedman's theorem.
