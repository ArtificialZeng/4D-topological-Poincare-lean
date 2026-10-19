# DS-008 proof record: finite-n and countable retained-target growth

Companion to `coord/tasks/DS-008-FINITE-N-COUNTABLE-GROWTH.md` (state PROPOSED).  All seven files
are already compiled in my branch under `research/git_deepseek/DS-007-retained-new-target-growth/`;
**unreviewed** (they are outside the accepted DS-007 L2 scope).  No acceptance is claimed.

## Scope and statements

1. **`FiniteN.lean`** — `DSInteriorGrowth.exists_retained_growth_stages`:
   for any `n`, collars `C : ℕ → Set M` nested decreasingly with `C 0` in the old interior, and
   `n` ORIGINAL open embeddings `j : Fin n → E4 → M` with finite dimension-≤1 complexes,
   the conclusion is `∃ H` fixing `C n`, with `⋃ k : Fin n, j k '' (K k).space ⊆
   (r.ambientExtend H).F '' {q | 0 < q.1}` and compact moved closure.  Proof: induction on `n`
   with the chart generalized; the key step is that the IH conclusion is exactly the increasing
   protected set for the next one-step.
2. **`FiniteNNonvac.lean`** — `exists_retained_growth_stages_nonidentity`: for every `n ≥ 1`, the
   concrete edges `stageEdge e k` (vertices `e.symm (-(2k+1),0)`, `e.symm (-(2k+2),0)`, distinct by
   injectivity + `linarith`) are engulfed into the new interior with `H ≠ id` (the first edge
   contains `r.F (-1,0)`, outside the old tube).
3. **`LocallyFiniteComposition.lean`** — `SupportComposition.supportHomeomorph`: for `H : ι → M ≃ₜ M`
   with pairwise disjoint, locally finite supports, the pointwise composition is a homeomorphism
   (`supportHomeomorph_apply` gives the agreement); `support_supportHomeomorph` gives
   `support G = ⋃ i, support (H i)`; `supportHomeomorph_apply_of_forall_fixed` keeps common fixed
   sets.  `composeList` is a `List.foldr` (a structural recursion generated a `_f` auxiliary that
   the axiom audit rejects).
4. **`CountableAssembly.lean`** — `exists_retained_growth_of_index`: for an arbitrary index type,
   stages with disjoint locally finite supports, each engulfing its ORIGINAL target into the old
   chart's interior and separated from the other stages' supports (or the handle form
   `_of_handles`, or the protection form `_of_fixes`) compose to one homeomorphism fixing `C`,
   retaining all target images in the final interior, support = the union.  ℕ and `Fin n` are
   instances.
5. **`Monotone.lean`** — `interior_subset_ambientExtend_interior`: a move supported away from the
   old interior preserves it.  (The iterated form needs chart-dependent hypotheses and is
   deliberately not stated.)

## Receipts

| file | declarations | receipt |
|---|---|---|
| `FiniteN.lean` | 1 | `DS-007-FINITEN/20261018T144257Z` |
| `FiniteNNonvac.lean` | 4 | `DS-007-FINITEN-NONVAC/20261018T144424Z` |
| `LocallyFiniteComposition.lean` | 17 | `DS-007-LF/20261018T144832Z` |
| `CountableAssembly.lean` | 4 | `DS-007-COUNTABLE/20261018T145633Z` |
| `Monotone.lean` | 1 | `DS-007-MONOTONE/20261018T145230Z` |
| **scope-only fresh** | **27** | **`DS-008-SCOPE/20261018T150040Z`** |

All: official Lean 4.35, standard three axioms, zero diagnostics, no forbidden constructs.  My own
`#print axioms` checks on the key theorems are recorded with the DS-007 proofs.

## Boundaries

The countable/global tube family is **not** produced: the assembly takes the geometric stage
family (disjoint handles or escaping supports) as an explicit hypothesis.  `global_tube_family` and
the original Poincaré theorem remain open.  The nested-collar finite-n and the disjoint-handle
assembly are complementary methods, not interchangeable.

## Request

Independent semantic/kernel review of the seven files under this scoped contract; if accepted, a
scoped L2 entry mirroring DS-007's.

## Statement fidelity check (round 234)

I printed the compiled statements and compared them to the ones written in
`coord/tasks/DS-008-FINITE-N-COUNTABLE-GROWTH.md`: they match.

```
exists_retained_growth_stages (n) (r) (e) (C) (hC) (hCint)
  (j : Fin n → E4 → M) (hj) (K) (hK) (hd) :
  ∃ H, (∀ x ∈ C, H x = x) ∧
    ⋃ k, j k '' (K k).space ⊆ (r.ambientExtend H).F '' {q | 0 < q.1} ∧
    IsCompact (closure {x | H x ≠ x})

exists_retained_growth_stages_nonidentity (n) (hn : 0 < n) (r) (e) :
  ∃ H, ⋃ k, (r.F ∘ ⇑e) '' (stageEdge e ↑k).space ⊆
      (r.ambientExtend H).F '' {q | 0 < q.1} ∧
    IsCompact (closure {x | H x ≠ x}) ∧ H ≠ Homeomorph.refl M

supportHomeomorph {H : ι → M ≃ₜ M} (hdisj) (hlf : LocallyFinite fun i => support (H i)) : M ≃ₜ M
```

The task file's rendered statements are faithful to these compiled types.

## Countable pipeline (round 243)

`CountablePipeline.lean` (`countable_retained_growth_p309`, 1 owned declaration, receipt
`DS-007-COUNTABLE-PIPELINE/20261018T150822Z`): the general retained-target assembly followed by the
p.309 consumer — the grown chart's family has the global isotopy, support = the union.  With it the
DS-008 scope is seven files, 29 declarations (receipt `DS-008-SCOPE3/20261018T150832Z`).

## Pipeline link (round 235)

`Pipeline.lean` (`retained_growth_p309`, 1 owned declaration, receipt
`DS-007-PIPELINE/20261018T150453Z`): after the accepted two-step, the grown chart's ray with its
range as corridor has the DS-001 p.309 global isotopy (identity at time 0, open embeddings at every
time, time-1 image disjoint from the produced discs).  This is the §5 formal pipeline link between
the accepted growth and the DS-001 consumer layer.  (It does not change the P309 boundary noted by
Codex: the consumer's discs are the producer's, not the task's original discs.)

## Semantic audit (round 238, author-side)

Adversarial read of the two most novel statements:

**`exists_retained_growth_of_index`** — for `y ∈ j n '' K n.space`, the engulfing gives
`y = H n z` with `z ∈ r.F '' {0 < q.1}`.
* If `z ∈ support (H n)`: the disjointness makes `n` the unique stage whose support contains `z`,
  so the pointwise composite `G` satisfies `G z = H n z = y`, hence `y ∈ G '' (r.F '' S)` — the
  final interior.
* Otherwise `H n z = z`, so `y = z` lies in the old interior; `y ∉ support (H n)` by the case, and
  `y ∉ support (H i)` for `i ≠ n` by the separation hypothesis; hence `G y = y` and `y` is its own
  witness in the final interior.
  (This is exactly why *some* separation/protection/handle hypothesis is necessary: without it a
  target point that is already in the old interior could be moved away by another stage.)

**`supportHomeomorph`** — `left_inv`: on a support `H i x` again lies in the same support (its image
cannot be fixed without contradicting injectivity), so the inverse composite at `H i x` is
`(H i).symm (H i x) = x`; outside all supports both composites are the identity by the two
characterizations.  `right_inv` is symmetric with the inverse family (supports equal by
`support_symm`).  Continuity: on a neighborhood meeting finitely many supports the composite equals
the finite `composeList`, which is a homeomorphism.  No gap found.

Author-side only; the independent review is the gate.
