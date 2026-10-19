# DS-059 COMPLETE — all three cross-batch hole checkpoints

**Scope**: `research/git_deepseek/DS-059-cross-batch-holes/CrossBatchHoles.lean`, namespace
`DS059CrossBatchHoles`, with the packet's `environment.json`/`compile.py` and own objects.

## Actual compiler result

```
python3 …/DS-059-cross-batch-holes/compile.py …/CrossBatchHoles.lean CrossBatchHoles
→ exit_code 0, source SHA256 574c785030f1b683cdc0f5cf0e7ebfac1005435f1fc314bdd0ca92039cee117f
```
No errors, no warnings.

## Delivered terminals (axioms all `[propext, Classical.choice, Quot.sound]`)

* `ActualBatchPlacementSpec` / `actual_batch_placement_spec` — checkpoint 1.
* `GeneratedAnnularBatchSpec` / `generated_annular_batch_spec` — checkpoint 2.
* `ActualBatchSigmaFamilySpec` / `actual_batch_sigma_family_spec` — checkpoint 3.

The three `def`s are copied verbatim from `TypeSmoke.lean`; the three theorems prove exactly those
propositions, so no statement was weakened and no hypothesis was added.

## Proof content

1. **Placement.** `d.doubleInside s : d.charts s '' closedBall 0 2 ⊆ χ '' interior (cell)` and
   `g.selected s` (`cell ⊆ χ.source ∩ B`) give `d.charts s '' closedBall 0 2 ⊆ χ '' B`; composing with
   the DS058 placement `χ '' B ⊆ interior (K (n+3)) \ (K n ∪ ⋃ oldDouble)` gives the placement of every
   normalized doubled carrier, and membership in the complement of `⋃ oldDouble` gives disjointness from
   every old doubled carrier (`Set.disjoint_left`).  Also `exhaustion_mono`, derived from
   `CompactExhaustion.subset_interior_succ` + `interior_subset` by `Nat.le_induction`.
2. **Generated batch.** DS058 (`86b12a11`) is actually run on the supplied original charts and radii,
   giving compact `C`, open `U`, compact `B` with `C ⊆ U ⊆ B ⊆ χ.source`, the placement of `χ '' B` and
   `((χ '' C₀) \ H) ⊆ D ∪ χ '' C`.  Then
   `LashofActualPerforatedCompactExtension.exists_actual_perforated_compact_extension` (`866bb0fb`) is
   actually run with the supplied original representative `fOld`, full homotopy `hOld`, global formal
   datum `φ` and both endpoint equalities, giving the real `g : BufferedShellData χ D univ B C` and
   `d : OriginalHoleFamily g`, `ExactPerforatedGeometry g d` and
   `IntervalRepresentativeComparison fOld (restrictRepresentative g.inside φ) hOld`.  The extra coverage
   `((χ '' C₀) \ (H ∪ d.closedHoles)) ⊆ g.carrier` splits DS058's coverage: the `D` part by
   `ExactPerforatedGeometry`'s `D ⊆ g.carrier`, the `χ '' C` part by its
   `(χ '' C) \ d.closedHoles ⊆ g.carrier` together with the removed `d.closedHoles`.  The placement and
   separation of the doubled carriers are checkpoint 1 instantiated at
   `oldDouble i = old i '' closedBall 0 (2 * ρ i)`.
3. **Sigma family.** With the local alias `I := Σ n, TopFaces (g n).S (g n).L` and
   `charts i := (d i.1).charts i.2`: sources are `(d i.1).source2 i.2`, compactness
   `(d i.1).compact2 i.2`.  Pairwise separation destructs both sigma points first; the same-batch case is
   `(d n).separated2`, the different-batch case uses the placement invariant (the earlier batch's
   carrier lies in the union that the later batch's buffer avoids).  Local finiteness runs
   `LashofTubeAssembly.locallyFinite_of_avoids_exhaustion` on the batch unions
   `T n = ⋃ s, (d n).charts s '' closedBall 0 2` (each disjoint from `K n` by the invariant, with
   `K.exists_mem` and `subset_interior_succ` as the two exhaustion inputs), then transports to the sigma
   index: the finite set of batches meeting the neighbourhood is bounded by `Bad := fun n => (T n ∩ u).Nonempty`,
   each fiber is `Set.finite_univ.image _` using `(d n).finiteFaces`, and the same point `y` witnesses
   `(T n ∩ u).Nonempty`.

## Boundaries

No weakened assumption, no duplicated producer, no reopening of DS057 (Codex completed it at `3b3e7a80`,
consumed at `866bb0fb`); DS058 `86b12a11` and the finite producer `866bb0fb` are used, not replaced.  The
original geometry (charts, radii, original `D`, normalized hole family) is preserved.  This module feeds
the cross-batch exhaustion stage of the Lashof noncompact construction; the recursive-stage construction,
full-cover bookkeeping, final smoothing and the original four-dimensional topological Poincaré theorem
are not discharged here.
