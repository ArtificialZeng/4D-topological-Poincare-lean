# DS-059 checkpoints 1 and 2 complete; checkpoint 3 drafted, not compiling

## Committed and compiling

`CrossBatchHoles.lean` (this commit) proves, with `compile.py` exit 0:

* `ActualBatchPlacementSpec` (checkpoint 1) — `actual_batch_placement_spec`: the real
  `g.selected`/`d.doubleInside` give `d.charts s '' closedBall 0 2 ⊆ χ '' B`, so the normalized doubled
  carriers inherit the DS058 placement inside `interior (K (n+3)) \ (K n ∪ ⋃ oldDouble)` and are
  disjoint from every old doubled carrier; plus `exhaustion_mono` derived from
  `CompactExhaustion.subset_interior_succ`.
* `GeneratedAnnularBatchSpec` (checkpoint 2) — `generated_annular_batch_spec`: actually runs DS058
  (`86b12a11`) and `LashofActualPerforatedCompactExtension.exists_actual_perforated_compact_extension`
  (`866bb0fb`) with the supplied original representative, full homotopy and global formal datum, and
  delivers the actual `g`/`d`, `ExactPerforatedGeometry`, `IntervalRepresentativeComparison`, the
  coverage `((χ '' C₀) \ (H ∪ d.closedHoles)) ⊆ g.carrier`, and the placement/separation of the doubled
  carriers via checkpoint 1.

Axioms for both terminals: `[propext, Classical.choice, Quot.sound]`.  No sorry/admit/custom axiom; the
producer is called, not replaced.

## Checkpoint 3 — drafted in `DRAFT-checkpoint3.lean.txt`, NOT compiling

`ActualBatchSigmaFamilySpec` is copied faithfully and the proof is written: source and compactness are
`(d i.1).source2`/`compact2`; pairwise separation splits into same-batch (`separated2`) and
different-batch (the placement invariant excludes the earlier carriers); local finiteness is
`LashofTubeAssembly.locallyFinite_of_avoids_exhaustion` on the batch unions
`T n = ⋃ s, (d n).charts s '' closedBall 0 2` (disjoint from `K n` by the invariant) plus the finite
sigma transport over `(d n).finiteFaces`.

Exact remaining compiler errors (verbatim):

```
error: unexpected token '}'; expected '|'
  -- in the set-builder {i : (Σ n : ℕ, TopFaces (g n).S (g n).L) | …}: the sigma binder needs
  -- explicit parentheses around the whole sigma type, e.g.
  -- {i : (Σ n : ℕ, TopFaces (g n).S (g n).L) | …} → (fun i : (Σ n, TopFaces (g n).S (g n).L) => …)
error: Tactic `subst` failed: invalid equality proof, it is not of the form (x = t) or (t = x)
  i.fst = j.fst
  -- replace `subst hn` by `cases i with | mk ni si => cases j with | mk nj sj => …` or
  -- `rcases i with ⟨ni, si⟩; rcases j with ⟨nj, sj⟩` before splitting on `ni = nj`
error: Function expected at (n : ℕ) × ↑(TopFaces (g n).S (g n).L) … not a function
  -- follow-on from the sigma type parse in the local-finiteness subset statement
```

The committed module was restored to the compiling checkpoint-1+2 state (verified exit 0) before this
commit, so the repository module is never broken.

## Residual

Checkpoint 3's three plumbing errors above, then the same commit/handoff procedure. Nothing is claimed
about it here; no weakened statement or extra premise was introduced.
