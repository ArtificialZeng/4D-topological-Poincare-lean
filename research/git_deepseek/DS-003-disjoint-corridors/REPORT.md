# DS-003 report: disjoint locally finite corridors

Status: **proved, compiled, and kernel/axiom-audited** from this worktree.
Check receipt: `AUTHOR_KERNEL_PASS_PENDING_PEER`, peer review still pending.

## Exact declarations

Both are in `DisjointCorridors.lean`, namespace `DisjointCorridors`.

1. `exists_locallyFinite_disjoint_open_thickenings`
   (the exact DS-003 target, all indices retained):

```lean
theorem exists_locallyFinite_disjoint_open_thickenings
    {M ι : Type*} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
    (S W : ι → Set M)
    (hS : ∀ i, IsClosed (S i)) (hLF : LocallyFinite S)
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hW : ∀ i, IsOpen (W i)) (hSW : ∀ i, S i ⊆ W i) :
    ∃ U : ι → Set M,
      (∀ i, IsOpen (U i)) ∧ (∀ i, S i ⊆ U i) ∧
      (∀ i, closure (U i) ⊆ W i) ∧
      (∀ i j, i ≠ j → Disjoint (closure (U i)) (closure (U j))) ∧
      LocallyFinite U
```

2. `exists_disjoint_corridors_of_isClosedEmbedding`
   (direct consumer for an arbitrary locally finite family of pairwise disjoint
   closed embedding images `f i : N i → M`, with prescribed open
   neighbourhoods `W i`; the conclusion is the same locally finite open `U`
   with `range (f i) ⊆ U i`, `closure (U i) ⊆ W i`, and pairwise disjoint
   closures). This is the form used for closed proper-ray images; it does not
   assert that a ray is embedded, flat, or has a product tube chart.

## Proof actually used

No partition of unity, no summation, no cardinality restriction, no smooth
structure, and no desired-neighbourhood premise is used.

1. One application of `precise_refinement` (paracompactness) to the point-indexed
   cover built from `LocallyFinite.iInter_compl_mem_nhds` and the `W i` yields a
   locally finite open family `Y`. Setting
   `G i = ⋃ z : {z // z ∈ S i}, Y z` gives `S i ⊆ G i`,
   `LocallyFinite G`, and `closure (G i) ⊆ W i` (using
   `LocallyFinite.comp_injective`, `.closure_iUnion`, and
   `closure_mono`).
2. For each `i`, `R i = ⋃ j : {j // j ≠ i}, S j` is closed by
   `LocallyFinite.isClosed_iUnion` after `comp_injective`. Since
   `S i ⊆ G i ∩ W i ∩ (R i)ᶜ` and the right side is open, normality
   (`normal_exists_closure_subset`) gives open `A i` with
   `S i ⊆ A i` and
   `closure (A i) ⊆ G i ∩ W i ∩ (R i)ᶜ`. Then `A` is locally finite by
   containment in `G`, and `fun i => closure (A i)` is locally finite by
   `LocallyFinite.closure`.
3. `B i = A i \ ⋃ j : {j // j ≠ i}, closure (A j)` is open because the other
   closures form a closed union (restricted local finiteness +
   `isClosed_iUnion`). `S i ⊆ B i` since `closure (A j) ⊆ (R j)ᶜ` and
   `S i ⊆ R j` for `i ≠ j`. Moreover `B i` and `B j` are disjoint, because
   `B i` avoids `closure (A j)` while `B j ⊆ A j ⊆ closure (A j)`.
4. A final `normal_exists_closure_subset` gives open `U i` with
   `S i ⊆ U i` and `closure (U i) ⊆ B i`. Hence `closure (U i) ⊆ W i`,
   pairwise disjoint closures, and `LocallyFinite U` by containment in `A`.

## Provenance and reuse audit

- The named predecessor `exists_locallyFinite_open_superset` was searched for in
  Mathlib and across all `.lean` files under `/Users/zeng/Lean4D-worktrees` and
  was **not present** in the accessible read-only material. Nothing was copied
  from it; the locally finite open expansion above was derived directly from
  `precise_refinement`.
- `DisjointCorridors_prev.lean` is the preserved earlier WIP from the terminal
  prior attempt. It is not imported, compiled, or claimed as part of this
  result. It used partitions of unity and did not compile in this worktree.
- No other worktree, cache, shared document, or DS-001 consumer was modified.

## Verification receipt

- Source: `research/git_deepseek/DS-003-disjoint-corridors/DisjointCorridors.lean`
- Source SHA-256: `2ae3af06aaee1cd1a03894a290d511e018292db6223f1fde785b93d5dca0aeda`
- Official command:
  `python3 tools/lean_check.py --task DS-003-DISJOINT-CORRIDORS research/git_deepseek/DS-003-disjoint-corridors/DisjointCorridors.lean`
- Evidence directory:
  `coord/milestones/DS-003-DISJOINT-CORRIDORS/20261018T120146Z/`
- Compile: exit 0, Lean `4.35.0` (arm64-apple-darwin, commit
  `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Mathlib
  `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- Owned declarations audited: 2 main theorems plus 2 compiler-generated
  `_simp` auxiliaries. No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`,
  implemented-by, or custom axioms. All transitive axioms are exactly
  `propext`, `Classical.choice`, `Quot.sound`.
- Source commit at start and end of the audit: `e5e94f8654738709ec6ca8b1ef800a700be16537`.
- No Git index/history mutation was performed.

## Boundary

This supplies disjoint locally finite open corridors around already disjoint
closed ray images, subordinate to prescribed open neighbourhoods. It does **not**
make rays embedded or locally flat and does not construct global product tube
charts. The global rays/tubes and the Freedman 4D topological Poincare theorem
remain **OPEN**.
