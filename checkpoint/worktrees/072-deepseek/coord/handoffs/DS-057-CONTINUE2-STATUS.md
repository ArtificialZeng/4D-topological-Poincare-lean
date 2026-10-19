# DS-057 continuation 2 — conclusions 6, 2, 7 drafted; committed module still has 3 proved

## Committed and compiling (unchanged, `916a50f1` + `8cdc30b3`)

`carrier_inter_top_cell`, `original_disjoint_closedHole`, `original_sdiff_holes` —
`compile.py` exit 0, all three on `[propext, Classical.choice, Quot.sound]`.

## Drafted this round (in `DRAFT-part2.lean.txt`, not yet compiling)

Added, fully written:
* `shell_eq` (conclusion 6) — two image-difference steps with `c s` injective (source `univ`)
  and `χ` injective on `χ.source`; needs the per-face `ρ s < 1/2` premise to put `ball 0 (ρ s)`
  inside `closedBall 0 1`.
* `carrier_disjoint_closedHole` (conclusion 2) — the short route root specified: a closed-hole point in
  `A m` and in `χ '' cell R s.val` lies in `χ '' lowerTrace R s.val` by `carrier_inter_top_cell`, hence on
  `χ '' (c s '' sphere 0 1)`; `χ` and `c s` injectivity give `‖z‖ = 1`, contradicting `‖z‖ ≤ ρ s < 1/2`.
* `top_cells_disjoint` (distinct equal-cardinality top cells have disjoint `χ`-images, via
  `disjoint_derivedNeighborhoodCell_space` and `χ.injOn`).
* `faces_decomp` (`S.faces = previousFaces S L order m ∪ TopFaces S L`, from `hcut` and `hcard`).
* `coverage` (conclusion 7) — case split on `previousFaces` with the same `hcut`/`hcard` argument.

## Exact remaining errors in the draft (two, both plumbing)

```
DRAFT part2: error at the `coverage` low-prefix branch
  Application type mismatch: the argument htprev has type t ∈ previousFaces S L order m
  but is expected to have type ↑t ∈ range fun t => ⋃ (_ : t ∈ previousFaces S L order m), cell R t
  -- i.e. the union in `manifoldCarrier` is `⋃ t, ⋃ (_ : t ∈ previousFaces …), cell R t`,
  -- so `Set.mem_iUnion₂.mpr ⟨t, htprev, hxt⟩` and `⟨t, htprev, hxt⟩` both mis-fit;
  -- use `Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨htprev, hxt⟩⟩` with the *outer* index
  -- being the finset and the inner the membership proof, or `simp only [Set.mem_iUnion]` first.
DRAFT part2: error in `faces_decomp`/`coverage`
  Type mismatch: m has type ℕ but is expected to have type Finset Euclidean4
  -- a `previousFaces S L order m` occurrence is being elaborated with the wrong implicit
  -- arguments; pass `(S := S) (L := L) (order := order) (m := m)` explicitly.
```

`OriginalPerforatedCarrier.lean` was restored to the compiling three-terminal state (verified exit 0,
zero errors) before this commit, so the committed module is never broken.

## Still to write after those two fixes

* conclusion 3 (`A m ∪ ⋃ shell = A n \ ⋃ hole`) using `manifoldCarrier_last`, `faces_decomp`,
  `top_cells_disjoint`, `carrier_disjoint_closedHole`, `original_sdiff_holes`;
* the bundled `original_perforated_carrier` with the exact seven-conjunct `TypeSmoke.lean` statement.
