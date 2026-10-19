# DS057 — exact carrier left by the original top-cell holes

Owner: the existing DeepSeek task on `agent/deepseek`. Continue immediately from DS056; do not create a duplicate worker. This is an independent geometric consumer of the actual finite selection. Codex retains all regular/formal representative adjoining and infinite globalization work.

Exclusive new source scope:
`/Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-057-original-perforated-carrier/`

Module: `OriginalPerforatedCarrier.lean`.
Namespace: `DS057OriginalPerforatedCarrier`.
Primary theorem: **`original_perforated_carrier`**, with the exact quantified statement and seven conjuncts in `TypeSmoke.lean` (`PerforatedCarrierGoal`). Copy the ordinary input/let/conclusion signature into your namespace; the smoke file is a specification, not a proved theorem and not a dependency to assume.

## Actual sets and required output

Use the SAME `R,S,L,order,m,χ,D,c,ρ` as supplied by the current finite stage. Define

```text
T = {s | s ∈ S.faces ∧ s ∉ L.faces ∧ s.card = 5}
A j = LashofOrderedManifoldCells.manifoldCarrier R S L order χ D j
hole s       = χ '' (c s '' ball 0 (ρ s))
closedHole s = χ '' (c s '' closedBall 0 (ρ s))
shell s      = (χ '' cell R s.val) \ hole s
```

Prove:

1. `A m ∩ (χ '' cell R s.val) = χ '' lowerTrace R s.val` for every original top face.
2. `Disjoint (A m) (⋃ s, closedHole s)`.
3. **`A m ∪ ⋃ s, shell s = A n \ (⋃ s, hole s)`**.
4. `Disjoint D (⋃ s, closedHole s)`.
5. `D \ (⋃ s, hole s) = D`.
6. `shell s = χ '' (c s '' (closedBall 0 1 \ ball 0 (ρ s)))`.
7. For every original `C ⊆ ⋃ t ∈ S.faces, cell R t`,
   `(χ '' C) \ (⋃ s, closedHole s) ⊆ A m ∪ ⋃ s, shell s`.

Open versus closed holes are deliberate: the shell retains the radius-ρ sphere, whereas the already-proved push-off avoids the entire **closed** radius-ρ hole. Do not change radii, centers, charts, topology, or the original deleted sets. `A 0` is not silently identified with `D`; it includes the fixed L-cells. The fixed L may itself contain top-dimensional faces, which are not in T and must not acquire new holes.

Inputs are actual geometric data: subcomplex inclusions, cardinality-sorted order, every relative face has card ≤5, the DS054 cut (`i<m ↔ card≤4`), selected whole cells in `χ.source`, each new cell image disjoint D, and the original top charts with source `univ`, unit closed-ball image equal to the whole cell and unit sphere image equal to `lowerTrace`. Radii satisfy the already-authorized original `0<ρ<1/2`. **Do not add low-prefix/hole disjointness, the desired cover equality, or shell overlap as assumptions.** Those are the work.

## Existing producers and exact source paths

* DS056 proof `28c35827bafda2793b1ea4ad7f6fe1890f5694d9`:
  `/Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-056-original-topcell-hole-family/OriginalTopcellHoleFamily.lean`.
  Namespace `DS056OriginalTopcellHoleFamily`; theorem `exists_original_topcell_hole_family` keeps the original closed holes exactly and supplies separated doubled carriers. Reuse it or the reference whole-cell disjointness lemma; do not reprove its normalization or local-finiteness package.
* DS054 proof `20742720dd436afca6cb61fe9aadf3001ada7c8f`:
  `/Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-054-low-index-cut/LowIndexCut.lean`.
  `DS054LowIndexCut.previousFaces_eq_of_iff`, `exists_original_low_index_cut` supply the actual cut decomposition.
* DS053 proof `95a01ee58f29403bb6bd75c21ed3d450dd661617`:
  `/Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-053-ordered-cell-trace/OrderedCellTrace.lean`.
  `DS053OrderedCellTrace.cell_inter_protectedCarrier_eq_lowerTrace` is the actual ordered trace equality, not an assumed geometric input.
* Manifold carriers and their existing transport:
  `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/ordered_manifold_cell_geometry/OrderedManifoldCells.lean`;
  adjacent `OrderedManifoldCellOverlap.lean` contains the original chart/trace transport: `LashofOrderedManifoldCells.manifoldCarrier_inter_cell` and `image_lowerTrace_subset_manifoldCarrier` for the actual stage `i.val`. Its existing object is in the prepared bank; import `OrderedManifoldCellOverlap` to reuse it. The new work is the low-prefix cut `m`, not redoing that general `i.val` transport. Existing `manifoldCarrier_last`, `manifoldCarrier_mono`, `previous_cells_subset_source`, `final_manifoldCarrier_covers` should be reused.
* DS055 `2133b71a`:
  `/Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-055-buffered-manifold-selection/BufferedManifoldSelection.lean`.
  Supplies whole selected cells inside the actual chart, card bounds, disjointness from D, and coverage of the prescribed C. No extra manifold/PL hypothesis is being invented here.
* Original top-chart sphere contract:
  `/Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-025-top-cell-shell/TopCellShell.lean:73` (`exists_top_cell_chart`), and
  `/Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-026-top-cell-isotopy/TopCellIsotopy.lean`.
  They return exactly `c.source=univ`, the whole unit-ball image, and `c '' sphere 0 1 = lowerTrace`. Do not reimplement those producers or revisit the already-resolved DS027 identity audit.

The reference `disjoint_derivedNeighborhoodCell_space` concerns **whole cells** of incomparable faces. Distinct top faces of equal card are incomparable. Old-prefix overlap must be identified with the proper-face trace and then excluded from the strict inner radius using actual chart injectivity; it is not an assumption.

## Bounded implementation route

Use DS054 to partition the final original face carrier into the prefix and remaining card-five cells. For a top face use DS053 (with the appropriate original order index) and original proper-face membership to obtain its trace on the low prefix. Transfer through χ only on its proved source. Unit sphere versus inner closed ball, together with `c.injOn` and source=`univ`, gives the original closed-hole exclusion. Distinct top faces use existing whole-cell disjointness. Finish the displayed set identities and coverage directly. Factor a small chart image/difference lemma only if genuinely needed; do not start a generic topology library.

No regular-family gluing, categories, formal-source transport, representative comparison, closed-shell compactness, or all-stage local-finiteness work is assigned. Those are already proved or owned by another agent.

## Build and completion

Prepared environment: this directory's `environment.json`, inherited DS056 object banks read-only, with only DS057 objects writable. Imports are `OrderedManifoldCells`, `OrderedCellTrace`, `LowIndexCut`, `OriginalTopcellHoleFamily`; the exact names and specification have been type-checked using official Lean 4.35.0. See `type-smoke.json` and `type-smoke.log` (type check only, not a proof claim).

```sh
python3 /Users/zeng/Lean4D-worktrees/integration/coord/dispatch/deepseek-original-perforated-carrier/compile.py \
  /Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-057-original-perforated-carrier/OriginalPerforatedCarrier.lean \
  OriginalPerforatedCarrier
```

Commit actual proofs, author compile receipt and terminal axiom queries (`propext`, `Classical.choice`, `Quot.sound` only), then a handoff naming the proof SHA, exact module import and object path. No routine independent-review waiting gate. If the seven-conjunct theorem is split into usable individual theorems, also deliver the named bundled terminal preserving exactly these inputs and conclusions. No `sorry`, `admit`, new axioms, or weakened conclusions.

Mathematical source: Lashof, Aarhus 1970, printed pp.304–309, finite ordered handle extension with deleted top-cell holes; the project source is `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/parallel_codex/open_smoothing_source/sources/lashof_aarhus1970_pp282_355.txt`. This task is the exact set-level coverage bridge for the currently constructed original finite stage, not S2 itself.

Deduplication: bounded reads of the existing ordered-cell/protected-carrier APIs, DS053–056, DS025 chart contract, and current finite ordered comparison found no existing exact perforated-carrier identity. Existing shell compression, sphere chart, whole-cell disjointness, finite cut and hole-family normalization are dependencies, not new work.
