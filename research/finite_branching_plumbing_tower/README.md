# Actual finite-level branching plumbing tower

This batch constructs the genuine recursive quotient topology and its basic geometry for arbitrary legal finite levels. It does not assume or prove a whole-stage manifold atlas in this batch.

`LevelTree` stores only combinatorial data: finite level widths, a single root (`width 0 = 1`), an independent finite kink count and signs at each vertex, and an equivalence from the next level to the disjoint union of the current vertices' kink indices. There is no positivity requirement: zero-kink leaves and empty later levels are permitted. It stores no homotopy equivalence, simple-connectivity, atlas, framing, or standardness field.

The recursive `presentation T d` stores **only** a genuine `TopCat` space and a continuous map from the entire dependent Sigma of frontier blocks. At each successor, the space is the ordinary adjunction of all actual next-level finite-kink child blocks, attached along every current frontier block's actual generator tube. `FiniteOuterCoordinates` supplies the full circle and normal-disk parameterization for each independent child count. The child frontier is reindexed by a proved topological homeomorphism.

## Frozen sources

- `BranchingData.lean` (138 lines): combinatorial data, actual single-root frontier homeomorphism, Sigma reindexing, the full attaching maps into the frontier, their closed embeddings and pairwise disjointness, and their avoidance of the frontier's original outer markings.
- `BranchingTower.lean` (127 lines): actual recursive `Stage`, `frontierInclusion`, `attachingMap`, and `step`; derived compactness and T2 separation; derived entire-frontier and step closed embeddings; exact attaching coherence; disjointness of the next entire attaching family from the entire previous stage; and an actual `emptyLevelHomeomorph` when the successor level is empty. Quotient types are never identified definitionally with the preceding stage.

Namespace: `Poincare4D.FiniteBranchingPlumbingTower`.

Key interfaces are `stage_geometry`, `isClosedEmbedding_frontierInclusion`, `isClosedEmbedding_attachingMap`, `disjoint_attachingMaps`, `isClosedEmbedding_step`, `attaching_coherence`, `markedAttachingMap`, `disjoint_next_attachment_previous_stage`, and `emptyLevelHomeomorph`.

## Verification

The author gate freshly compiled both complete sources into independent `objects/` using official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, with empty diagnostics. All **47** public/type/constructor/projection queries passed: 27 for `BranchingData` (including `LevelTree`, its constructor and every field) and 20 for `BranchingTower` (including both named instances). Only `propext`, `Classical.choice`, and `Quot.sound` occur. No forbidden proof tokens or unresolved imports were found. All 5,125 actual import-header/configuration hashes remained unchanged, and both source-freeze hashes matched.

See `source-freeze.json`, `evidence/verification.json`, `evidence/declarations.json`, `evidence/AxiomAudit.lean`, and the before/after source inventories. Run `python3 research/finite_branching_plumbing_tower/verify.py` from the repository root to replay the author gate. Independent peer review is separate and is not asserted by this author evidence.

## Next geometric work

Prove that the entire frontier's complement of its outer markings maps openly into the stage, then use the actual next-trace avoidance to compare successor neighborhoods with the proved one-parent finite-child attachment atlas. Exhaust all other points by the genuine off-trace parent branch and prove the whole-stage compatible boundary atlas by induction. These are future proofs, not fields or conclusions of this batch. No infinite Casson-handle standardness, required framing, or completion of the original benchmark is claimed. Canonical and older frozen source files were not modified.
