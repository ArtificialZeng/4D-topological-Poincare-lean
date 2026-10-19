# DS-050 COMPLETE — original three-equator second-coordinate closed cover

**Scope**: `research/git_deepseek/DS-050-three-equator-cover/ThreeEquatorCover.lean`, namespace
`DS050ThreeEquatorCover`, with the packet's `environment.json`/`compile.py` and own objects/evidence.
Imports `ThreeEquatorTargets` (Codex, definition commit `b3f85bfa`) and `HigherHalfCover` (DS-049,
`51a613e7`); the original sets and ambient topology are used unchanged, and DS-049's
`isClosed_threeEquator`/`isCompact_threeEquator` are reused — nothing is redeclared or re-proved.

## Actual compiler result

```
python3 …/DS-050-three-equator-cover/compile.py …/ThreeEquatorCover.lean ThreeEquatorCover
→ exit_code 0, source SHA256 09eb0eb999f8b8ac6c573037d775e9d5f9334ccf49502304b660149d0cca900f
```

## The twelve terminals (exactly the contracted propositions)

```lean
theorem isClosed_threeSecondNegative : IsClosed threeSecondNegative
theorem isClosed_threeSecondPositive : IsClosed threeSecondPositive
theorem isClosed_threeSubEquator : IsClosed threeSubEquator
theorem isCompact_threeSecondNegative : IsCompact threeSecondNegative
theorem isCompact_threeSecondPositive : IsCompact threeSecondPositive
theorem isCompact_threeSubEquator : IsCompact threeSubEquator
theorem threeSecondNegative_union : threeSecondNegative ∪ threeSecondPositive = threeEquator
theorem threeSecondNegative_inter : threeSecondNegative ∩ threeSecondPositive = threeSubEquator
theorem threeSubEquator_subset_negative : threeSubEquator ⊆ threeSecondNegative
theorem threeSubEquator_subset_positive : threeSubEquator ⊆ threeSecondPositive
theorem threeSecondNegative_subset_equator : threeSecondNegative ⊆ threeEquator
theorem threeSecondPositive_subset_equator : threeSecondPositive ⊆ threeEquator
```

## Axiom audit (`#print axioms`, same run)

All twelve: `[propext, Classical.choice, Quot.sound]` — no sorry/admit/sorryAx, no custom axioms, no
assumed compactness or identities.

## Proof method

* Closedness: `threeEquator` is closed (DS-049) and each second-coordinate condition
  (`x.1 1 ≤ 0`, `0 ≤ x.1 1`, `x.1 1 = 0`) is closed via
  `(PiLp.continuous_apply 2 _ (1 : Fin 3)).comp continuous_fst` combined with `isClosed_le`/
  `isClosed_eq`; each set is literally the corresponding intersection by definition.
* Compactness: `IsCompact.of_isClosed_subset` applied to DS-049's `isCompact_threeEquator` with the
  obvious containment.
* Union/intersection: pointwise, splitting on `le_total (x.1 1) 0` for the union and using
  `le_antisymm` for the intersection.
* Subset relations: by the definitions of the three sets.

## Consumer and boundaries

Feeds Codex's `boundary_consumer_packet` three-equator differential comparison assembly.  No
gluing/category/chart/differential comparison, restriction fibration, homotopy equivalence or
pullback-descent theorem was implemented; Codex's `original_higher_equator_comparison` was not edited
and DS-049 was not redone.  This proves a concrete geometry input only — not S2, smoothing, DET or the
original four-dimensional topological Poincaré theorem.

## Attribution

Original sets `threeSecondNegative`/`threeSecondPositive`/`threeSubEquator` and
`ThreeEquatorTargets`: Codex.  `threeEquator` closedness/compactness: DS-049 (DeepSeek `51a613e7`).
This task is the twelve-statement wiring.
