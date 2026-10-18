# Independent review: actual finite-level branching plumbing tower

**PASS. No mathematical defect or required source correction found.**

Reviewer `supported_avoidance` independently read both entire frozen proof
sources and the actual finite-family attachment interfaces they use. The
reviewer did not author or edit the two sources. Canonical308, frozen proofs,
and the already delivered ZIP were not modified.

## Frozen sources and fresh validation

| Source | SHA256 | Public/type/field queries |
|---|---|---:|
| `BranchingData.lean` | `21b9065e824115fbe3cc2db22ffa8026708a81368eb5c9c8cbb580b9d4583a02` | 27 |
| `BranchingTower.lean` | `b10d703ed927c610ecb54bc8354188df4ed2fc94ab763f19df32a534bbf3c4c8` | 20 |

Official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
Both complete sources were independently recompiled into this review's
`objects/`, each with exit 0, empty diagnostics and zero warnings. All **47**
queries passed, including `LevelTree`, its constructor and every field, and
both named stage instances. Only `propext`, `Classical.choice`, `Quot.sound`
were observed. Leading whitespace is stripped during declaration scanning.
Forbidden proof tokens and unresolved imports were absent. Both source freeze
hashes matched.

Actual import-header closure: **5092 source files**; with all project/package
configuration files, **5125 hashes** were tracked unchanged. The compiler search
path used only this peer's fresh objects and canonical/official package paths,
not the author's research objects. Exact commands, declaration inventory,
source/configuration lists, logs and search paths are under `evidence/`, with
the final result at `evidence/verification.json`.

## Semantic review

1. **Only combinatorial input data.** `LevelTree` contains finite level widths,
   the root-width equation, independent kink counts and signs at vertices, and
   an equivalence between the next level and the present level's Sigma of kink
   indices. Thus every next vertex corresponds to a specific present vertex
   and its specific actual kink port. These are actual finite branching
   incidence data. No stage topology, embedding, atlas, homotopy equivalence,
   simple connectivity, framing or recognition conclusion is stored as a field.
   Zero counts and empty later levels are permitted. The one-root frontier is
   actually homeomorphic to its root block, not merely assumed so.
2. **Dependent children are retained under genuine reindexing.**
   `childCount` and `childSign` read the exact next vertex through the inverse
   incidence equivalence. `sigmaReindex` is a proved homeomorphism of the
   disjoint unions with their Sigma topologies. The resulting full child
   frontier homeomorphism therefore keeps every independent block and its
   actual count/sign rather than replacing all children by a common model.
3. **Actual full attaching tubes.** `frontierPort` uses the selected actual
   block's proved generator tube and the full radius-dependent outer-torus
   coordinates for the child's count, followed by its Sigma inclusion.
   Closed embedding follows by actual composition. Different frontier blocks
   cannot intersect by their Sigma index; within a block, distinct kink tubes
   have proved disjoint full images. This is not a premise supplying disjoint
   desired attachments and not multiple parallel copies of one generator.
4. **The recursive stage object has no hidden geometry fields.**
   `presentation T d` stores only a `TopCat` space and a continuous map from the
   entire frontier. At zero this is the literal frontier and its identity.
   At a successor it is the actual ordinary dependent-family adjunction with
   the previous stage, and the new frontier map is its actual children
   inclusion composed with the inverse reindexing homeomorphism. `Stage`,
   `attachingMap` and `step` refer to these actual quotient spaces and maps.
   No desired separation or stage manifold structure is assumed in the
   recursion.
5. **Compactness, separation and embeddings are derived by induction.**
   Compactness uses the actual finite-index compact block Sigma and quotient
   compactness. The separate `stage_geometry` induction derives T2 and full
   frontier closed embedding together: the predecessor frontier embedding
   gives actual attaching embeddings and pairwise disjointness; the genuine
   finite-family adjunction theorem then supplies successor T2 and entire
   children closed embedding. Composing the latter with the actual frontier
   homeomorphism proves the next frontier conclusion. `instT2SpaceStage` is
   defined only after that induction; it is not a circular stage assumption.
   The full stage step is then the actual closed embedded lower branch.
6. **Exact attaching coherence.** `attaching_coherence` follows the actual new
   frontier reindexing and the literal adjunction seam. It compares the actual
   old-stage attaching point with the new child's entire outer marking, not
   just the central core circle.
7. **Full next trace misses the full previous stage.** The entire common
   finite-kink model avoids the actual original outer mark: local branches
   use actual quotient-range disjointness, and outside branches use a proved
   strict outer-radius bound. Hence every point of each entire closed tube
   misses the old outer trace. Reindexing transports this to the actual child
   frontier. If a next attaching point equalled *any* old-stage image point,
   the actual cell-equals-lower quotient criterion, with the proved full parent
   trace injectivity, would force its child representative onto an outer mark.
   This contradicts that full-trace avoidance. The theorem is therefore not
   obtained from merely a pointwise statement on central circles or from an
   unsupported inference about preserved preimages.
8. **Empty-successor homeomorphism is genuine.** If the next width is zero,
   the incidence equivalence proves the entire current port index empty.
   Thus a child-Sigma quotient representative is impossible, while every
   parent representative is in the actual step image. Combined with the
   already proved closed embedding, this gives an actual continuous closed
   bijection and hence `emptyLevelHomeomorph`. No definitional equality of the
   two quotient types is claimed. The argument handles zero-kink leaves and
   empty frontiers without inserting a positivity/nonempty-index premise.

## Exact scope and remaining geometry

The two-source batch proves actual finite-depth branching quotient stages,
compactness, Hausdorffness, full frontier and step closed embeddings, actual
seam coherence, the full next-trace/previous-stage disjointness, and the true
empty-successor homeomorphism. It supplies no stage manifold/atlas field and
proves no complete recursively branched stage atlas in this batch. In
particular it does not yet prove a frontier-away open embedding, whole-stage
boundary-compatible atlas, target simple connectivity, preferred zero framing,
an infinite Casson-handle standardness theorem, or the original Poincare
recognition. Those remain separate obligations; they are not silently used.

Reproduce:
`python3 research/finite_branching_plumbing_tower_peer_review/verify.py`.
