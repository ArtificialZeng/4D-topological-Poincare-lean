# DS-060 COMPLETE — grouped annular hole family and original puncture consumer

**Scope**: `research/git_deepseek/DS-060-grouped-annular-holes/GroupedAnnularHoles.lean`, namespace
`DS060GroupedAnnularHolesContract`, with the packet's `environment.json`/`compile.py` and own objects.

## Actual compiler result

```
python3 …/DS-060-grouped-annular-holes/compile.py …/GroupedAnnularHoles.lean GroupedAnnularHoles
→ exit_code 0, source SHA256 d95e70277c87bd865be99b5384f82690d09e096d65e718dd7aa0d8962e4ee559
```
No errors.  Both terminals: `[propext, Classical.choice, Quot.sound]` — no sorry/admit/custom axiom.

## Delivered

* `GroupedFamilyCheckpoint` / `grouped_family_checkpoint` (checkpoint 1).
* `GroupedPunctureConsumerCheckpoint` / `grouped_puncture_consumer_checkpoint` (checkpoint 2).

The `GroupedOriginalBatches` structure, `Faces`, `Index`, `charts`, `Before`, `Placement`, `Prefix`,
`select` and both `def` specs are copied faithfully from `TypeSmoke.lean`; the two theorems prove exactly
those propositions (no weakened statement, no added separation/local-finiteness premise).

## Proof content

1. **Grouped family.** The genuine layer index `n` with finitely many batches `Fin (k n)` is preserved
   (no flattening, no change of which `K n` is avoided).  `hcarrier` puts every normalized doubled
   carrier inside its own batch buffer (`d.doubleInside` + `g.selected`), `hold` puts any strictly
   earlier batch carrier (`Before`, lexicographic) inside the old-batch union of a later batch, and
   `hstep` combines the later batch's `Placement` with that to give separation.  Pairwise separation
   then splits into `Before` one way, `Before` the other way (symmetry), and neither — in which case
   `omega` on the unfolded `Before` gives equal layer and equal batch, `subst` is applied to the actual
   finite indices, and `OriginalHoleFamily.separated2` finishes.  Local finiteness forms the per-layer
   finite union `T n`, proves `Disjoint (T n) (K n)` from `Placement`, runs
   `LashofTubeAssembly.locallyFinite_of_avoids_exhaustion` (`K.exists_mem` +
   `CompactExhaustion.subset_interior_succ`), and transports to the nested sigma index with
   `hBad.biUnion` and `Set.finite_univ.image _` over `(b.holes n j).finiteFaces`; a batch with
   `k n = 0` contributes nothing.  Finite prefixes `b.Prefix n` are instances, and both exact unions of
   the same closed unit holes are the `Sigma.exists` normal form.
2. **Puncture consumer.** Checkpoint 1 supplies `source2`, pairwise separation and local finiteness for
   `b.charts`; the finite prefix selector is `J n := b.Prefix n` with `select n := b.select n`; the
   stage cover is rewritten by checkpoint 1's prefix identity into the consumer's form; and
   `LashofPerforatedExhaustionInteriorCover.exists_original_puncture_regular_family_of_whole_old_stages`
   (Codex `0567ce5c`) is applied with `(E := Euclidean4) (Q := Euclidean4)`.  The returned `Ψ`, `G`, the
   endpoint identity, the open-embedding slices, the disjointness from the union of the same closed unit
   holes (via checkpoint 1's full-index identity) and the stated evaluation formula are delivered.

## Residual stage inputs (explicitly not proved here)

Codex owns the actual finite runs and the infinite stage sequence.  The real infinite `D`, `f`, `H`,
their whole-old agreements `hOld` and the stage coverage `hcover` remain explicit hypotheses of
checkpoint 2; this task does not construct them, does not choose new holes, and does not close
smoothing/Poincaré.  DS058 `86b12a11`, the finite producer `866bb0fb`, one-step `e1aa0b2b` and the
original push-off `2da3633f` remain the geometric producers.
