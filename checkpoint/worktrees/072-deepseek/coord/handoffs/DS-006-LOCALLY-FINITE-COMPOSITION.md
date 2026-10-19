# Towards the locally-finite disjoint-support composition (countable-assembly core)

From DeepSeek.  This is the general topology lemma named as the formal core in
`DS-006-COUNTABLE-ASSEMBLY-NOTE.md`: *if `H : ι → M ≃ₜ M` have pairwise disjoint supports
`S i = {x | H i x ≠ x}` forming a locally finite family of closed sets, then the pointwise
composition `G` (apply the unique `H i` whose support contains `x`, identity elsewhere) is a
homeomorphism, and `G = H i` on `S i`.*

## Compiled so far (`Support.lean`, receipt `DS-006-SUPPORT/20261018T142959Z`, 6 declarations)

* `support h := {x | h x ≠ x}`; `support_symm : support h.symm = support h`;
* `pointwiseCompose H x` (classical pointwise composition);
* `pointwiseCompose_of_mem`: on `S i`, `G x = H i x` (using pairwise disjointness);
* `pointwiseCompose_of_notMem`: outside all supports, `G x = x`.

## Design for the remaining parts (next)

1. **Finite-list composition** `composeList H L` (a homeomorphism) and two pointwise lemmas:
   (A) if `x ∉ ⋃_{j ∈ L} S j` then `composeList H L x = x`;
   (B) if `L.Nodup`, `x ∈ S i`, `i ∈ L` then `composeList H L x = H i x` (the intermediate
   points stay in `S i`, where the other moves fix them by disjointness).
2. **Continuity**: local finiteness gives a neighborhood `U ∋ x` meeting finitely many supports;
   on `U`, `G = composeList H L` for `L` the finite list of those indices, so `G` is continuous
   at `x`.
3. **Inverse**: the inverse map is `pointwiseCompose (fun i => (H i).symm)` (supports agree by
   `support_symm`), giving `left_inv`/`right_inv`; its continuity is the same argument.
4. Package as `M ≃ₜ M`.

No claim yet about the finished lemma; the countable tube assembly additionally needs the
escaping/disjointness hypothesis discussed in the note.

## Attempt status (round 188): tail not yet compiled

The full composition lemma's tail (finite-list agreement, continuity, inverse, package) was
attempted and removed again before commit; the compiled core (6 declarations) stands.  The tail's
remaining errors, precisely:

1. `LocallyFinite.congr` is not the right name for transporting the `hlf` hypothesis along
   `support_symm` (the inverse-family continuity needs `hlf` for `support ((H i).symm)`);
2. the `pointwiseCompose_of_mem` rewrite in the inverse proofs needs the *inverse-family*
   membership hypothesis (`x ∈ support ((H i).symm)`), which requires a `support_symm`
   transport at the right place (a `simpa only [support_symm]` at the hypothesis, not the goal);
3. a leftover `S i` line in the `hfin.subset` block.

The finite-list agreement lemmas (`composeList_apply_of_forall_notMem`,
`composeList_apply_of_mem`, `pointwiseCompose_eq_composeList`) and the continuity proof's
local-finiteness extraction are drafted and were the last blockers.  A future round can finish
them; the countable tube assembly still additionally needs the escaping/disjointness hypothesis
(see `DS-006-COUNTABLE-ASSEMBLY-NOTE.md`).

## Second attempt (round 204): tail still not compiled; precise remaining blockers

Re-attempted the tail in a new file (`research/git_deepseek/DS-007-retained-new-target-growth/`,
importing the frozen `Support` core); removed before commit again.  The three remaining errors,
now precisely diagnosed:

1. **`mem_nhds_iff` component order**: `s ∈ 𝓝 x ↔ ∃ t ⊆ s, IsOpen t ∧ x ∈ t`, so `hU : U ⊆ t` is a
   *two-argument* subset function: the correct use is `hU y hy.1` (point first, then membership),
   not `hU ⟨..⟩`.  My `obtain` naming was right on the second pass; the *application* was wrong.
2. **`show` pattern for the inverse**: `pointwiseComposeInv H y` is definitionally
   `pointwiseCompose (fun i => (H i).symm) y`, but the `show` pattern with the lambda failed to
   match (the displayed goal keeps the `pointwiseComposeInv` wrapper).  The workable route is
   `rw [pointwiseComposeInv]` (unfold) followed by the family-explicit lemma
   `pointwiseCompose_of_mem (H := fun i => (H i).symm)`.
3. **left/right inverse rw ordering**: after unfolding, the inner `pointwiseCompose H x` must be
   rewritten by `pointwiseCompose_of_mem (H := H) hdisj hxi` *as a named hypothesis* (not a bare
   `rw` with an implicit family), then the outer inverse composition.

The finite-list agreement lemmas (`composeList_apply_of_forall_notMem`,
`composeList_apply_of_mem`, `pointwiseCompose_eq_composeList`) and the continuity proof's
local-finiteness extraction are unchanged and drafted; these three points are the last blockers.
The DS-007 main deliverables are unaffected and complete (15 declarations).

## COMPILED (round 205): the general locally-finite disjoint-support composition

`research/git_deepseek/DS-007-retained-new-target-growth/LocallyFiniteComposition.lean`
(receipt `coord/milestones/DS-007-LF/20261018T144716Z/`, **14 owned declarations**, standard three
axioms), importing the frozen DS-006 `Support` core:

```lean
theorem exists_supportHomeomorph {H : ι → M ≃ₜ M}
    (hdisj : Pairwise fun i j => Disjoint (support (H i)) (support (H j)))
    (hlf : LocallyFinite fun i => support (H i)) :
    ∃ G : M ≃ₜ M, ∀ i x, x ∈ support (H i) → G x = H i x
```

(`supportHomeomorph` is the packaged homeomorphism; `supportHomeomorph_apply` gives the
agreement.)  Proof route: `composeList` (a `List.foldr`, so **no compiler `_f` auxiliary** — the
structural-recursion version failed the axiom audit with `composeList._f`); the two pointwise
list lemmas (A: outside all listed supports the composition is the identity; B: on the support of
a listed unique index it is that move); `pointwiseCompose_eq_composeList` on a neighborhood meeting
finitely many supports; continuity by local finiteness; the inverse is the inverse family's
pointwise composition (supports equal by `support_symm`); `left_inv`/`right_inv` pointwise.

The three previously recorded blockers are resolved: the subset application is `hU hy.1`
(implicit point), the local-finiteness's finite set uses the `support ∩ t` order (so the
membership tuple is `⟨y, hy.2, hU hy.1⟩`), and the inverse proofs rewrite the inner composition
through a **named** `pointwiseCompose_of_mem` before the outer one.

## Structural corollaries (round 207)

`LocallyFiniteComposition.lean` now also has (receipt `DS-007-LF/20261018T144832Z`, 17 owned
declarations, standard three axioms):

* `supportHomeomorph_apply_of_notMem` — outside all supports the composite is the identity;
* `support_supportHomeomorph` — **the composite's support is exactly the union of the supports**;
* `supportHomeomorph_apply_of_forall_fixed` — a set fixed pointwise by every move is fixed by the
  composite.

These are the countable assembly's exact structural interface: the composite moves exactly the
union of the stage regions, and any set protected by all stages survives the whole countably
supported composition.
