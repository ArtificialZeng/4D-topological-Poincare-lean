# DS-001 self-review (round 94)

Purpose: pre-empt reviewer questions on the handed-off module before independent review.

## What the 547 declarations are

`TubeAssembly.lean` (source SHA256 `bf4c210c641af74ada42eeba7476e88f22234558c39387d37083e159f0614a4f`)
contains a small hand-written core plus the generated declarations Lean emits for the structures it
declares (`ChartFamilyData`, `FlatChartFamily`, and their projections/`eq_`/`casesOn`/`noConfusion`
family).  The regression receipt `DS-001-REG89/20261018T175237Z` audits all 547 owned names, and
every one carries only `propext, Classical.choice, Quot.sound` (no `sorryAx`, no `ofReduceBool`).

## The two substantive theorems (exact statements)

```
theorem exists_isOpen_meets_at_most_one
    {ι : Type*} {T : ι → Set M}
    (hclosed : ∀ i, IsClosed (T i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hlf : LocallyFinite T) (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ i j, (U ∩ T i).Nonempty → (U ∩ T j).Nonempty → i = j
```

(printed p. 308's local-disjointness step: local finiteness + pairwise disjoint closed tubes give at
every point a neighbourhood meeting at most one tube; the proof discards the at-most-one tube
containing `x`, takes the interior of the finiteness neighbourhood minus the closed union of the
discarded tubes.)

```
theorem exists_simultaneous_isotopy
    ...
```

(the p. 309 assembly: from a supplied locally finite pairwise disjoint family of closed tubes with
per-tube push isotopies, one global isotopy through open embeddings whose time-one image misses all
prescribed discs.)

## Consistency checks done

* `REPORT.md`/`TARGET.md`'s claims about the two theorems match the declaration names and statements
  above; the page references are the printed Lashof/Aarhus1970 pp. 307–309.
* No statement in the module assumes the desired geometry (no supplied tube family, no chart family,
  no `H ≠ id` certificate); the structures are *data* the consumer supplies, and the hypotheses are
  the published ones.
* The calibration `.Concrete`/`.Dtwo` declarations provide nonempty Euclidean data (the same task
  record's `Concrete.lean`/`9e60041b` and the disc-nonemptiness lemmas).

## Honest limits

* author-side only (`AUTHOR_KERNEL_PASS_PENDING_PEER`); no peer review, no integration;
* the general whole-range tube producer is **not** in this module (it is the registry's open item);
* the original Freedman/Poincaré theorem remains unproved.
