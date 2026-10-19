# DS-049 — literal higher-handle closed-cover interface

**Scope**: `research/git_deepseek/DS-049-higher-half-cover/HigherHalfCover.lean`, namespace
`DS049HigherHalfCover`, with the packet's `environment.json`/`compile.py` and own receipts.  Imports
the frozen `Targets` (Codex `higher_handle_descent`) and `DifferentialClosedGluing`; the six original
subsets and all original geometry/differential modules are used unchanged.

## Actual compiler result

```
python3 …/DS-049-higher-half-cover/compile.py …/HigherHalfCover.lean HigherHalfCover
→ exit_code 0, source SHA256 5160f582dbc93305bca1b7c9caf46eb1c09d2cfa6c53015caf650fb2eac0939c
```

## Delivered (24 terminals, all real proofs)

1. **Closedness and compactness of the six original subsets**:
```lean
theorem isClosed_twoNegative / isClosed_twoPositive / isClosed_twoEquator
theorem isClosed_threeNegative / isClosed_threePositive / isClosed_threeEquator
theorem isCompact_twoNegative … isCompact_threeEquator   -- via compact attaching + closed subset
```
(Closedness is `attaching` closed intersected with the closed coordinate sets `x.1 0 ≤ 0`, `0 ≤ x.1 0`,
`x.1 0 = 0`, using `PiLp.continuous_apply … (0 : Fin 2/3)` composed with `continuous_fst`.)

2. **Original attaching/equator identities and subsets**:
```lean
theorem twoNegative_union   : twoNegative ∪ twoPositive = LashofTwoHandleGeometry.attaching
theorem twoNegative_inter   : twoNegative ∩ twoPositive = twoEquator
theorem threeNegative_union : threeNegative ∪ threePositive = LashofThreeHandleGeometry.attaching
theorem threeNegative_inter : threeNegative ∩ threePositive = threeEquator
theorem twoEquator_subset_negative / twoEquator_subset_positive
theorem twoNegative_subset_attaching / twoPositive_subset_attaching
theorem threeEquator_subset_negative / threeEquator_subset_positive
theorem threeNegative_subset_attaching / threePositive_subset_attaching
```

3. **The concrete regular and formal pullback squares**, by direct instantiation:
```lean
theorem two_regular_restriction_isPullback / two_formal_restriction_isPullback
theorem three_regular_restriction_isPullback / three_formal_restriction_isPullback
```
with `M = Q = Space` (regular) and `E = M = Q = Space` (formal), `X`/`Y` the original halves.

4. **Differential compatibility** of the concrete square, reusing the existing naturality only:
```lean
theorem two_differential_negative / two_differential_equator_negative
theorem three_differential_negative / three_differential_equator_negative
```
each the exact `LashofFormalGermSSet.differential_restriction` square for one of the original
restriction maps (regular restriction ≫ differential = differential ≫ formal restriction).

## Axiom audit (`#print axioms`, same run)

All 24 terminals: `[propext, Classical.choice, Quot.sound]` — no sorry/admit/sorryAx, no custom
axioms, no assumed compactness/embedding/pullback.

## Precise residual (not silently dropped)

The pullback statements are instantiated at the halves, so the square's corner objects are
`regular (twoNegative ∪ twoPositive)` and `regular (twoNegative ∩ twoPositive)`.  The proved identities
`twoNegative_union` and `twoNegative_inter` show these are **equal to** the original entire `attaching`
and the original `twoEquator`, but the literal corner-object substitution is **not** performed:
rewriting the set inside `restriction`'s subset-proof argument fails with Lean's motive error

```
Tactic `rewrite` failed: motive is not type correct
  … subset_union_left has type twoNegative ⊆ twoNegative ∪ twoPositive but is expected …
```

because the proof term depends on the set being rewritten.  Closing it needs a corner-iso transport
lemma for `IsPullback` (replace the upper-left object by the `eqToIso` of the set equality, with the
two upper morphisms transported — the transport equations themselves collapse by `subst` on the set
equality).  That lemma is category-theoretic bookkeeping and was not added here because the packet
forbids new general gluing/fibration machinery; the delivered square is the literal original one up
to the two proved set identifications.

## Boundaries

No new general gluing theorem, fibration, homotopy equivalence, hemisphere chart or pullback-descent
proof; nothing touched in `original_higher_equator_comparison/` or
`higher_half_restriction_fibration/`; no producer rebuild; original objects and dimensions unchanged.

## Attribution

Frozen `Targets` subsets and the closed-overlap `restriction_isPullback` theorems: Codex.  Original
geometry (`LashofTwoHandleGeometry`, `LashofThreeHandleGeometry`), the regular/formal restriction and
differential naturality: the pinned project modules, imported unchanged.  This task is the wiring.
