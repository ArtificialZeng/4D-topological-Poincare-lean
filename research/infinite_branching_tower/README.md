# Actual infinite branching plumbing quotient

Four frozen Lean sources (479 lines) construct the actual sequential quotient of the finite branching stages from canonical `FiniteBranchingPlumbingTower.LevelTree`. The only inputs are the existing legal finite-level combinatorial data and their already proved actual finite-stage geometry. No atlas, simple-connectivity, framing, engulfing, or standardness property is supplied as a field.

The essential space choice is **not** the union of stage interiors. `OpenStage T n` removes only the entire next attaching trace from the actual stage. Every whole compact stage, including that trace and its retained boundary, enters the next open stage by its real step map. The resulting open sequential system has the final topology of the original whole compact stages. See `SPACE_AUDIT.md` for the exact preserved-set semantics and the construction checklist.

## Frozen source order and endpoints

1. `InfiniteBranchingTower.lean` (22 declarations): actual `OpenStage`, real open successor maps and `SeqSystem`, its quotient `Limit`, T2 separation, `wholeInclusion` for each complete stage, their closed embeddings, step coherence, nested images, exhaustion, and compact-subset factorization through a complete stage.
2. `InfiniteBranchingFinalTopology.lean` (2): `isOpen_iff_wholeInclusion` and `continuous_iff_wholeInclusion` establish the genuine whole-stage final topology.
3. `InfiniteBranchingBoundary.lean` (26): literal `physicalBoundaryLimit` from the open-stage finite physical boundaries, exact inclusion preimages under all actual system maps, and compatible H4 charts on the real limit. Crucially, `preimage_wholeInclusion_boundary` is the finite **kept** boundary, not the entire old boundary: strict attaching-disk interiors become interior, while `wholeInclusion_mark_mem_boundary_iff` retains exactly the transverse edge. `rootMark` is an actual closed embedding of the full original outer marking and `rootMark_mem_boundary` preserves its entire closed normal disk. `leaf_boundary_iff` confirms that leaf blocks remain represented with their actual retained boundary even when they disappear from later frontier index sets. Closedness and the Mathlib boundary equality are derived.
4. `InfiniteBranchingInterior.lean` (12): sigma compactness and second countability of the entire limit, and actual E4 charts/C0 structure on the open complement of the proved literal boundary. No Euclidean standardness of that whole interior is asserted.

Namespaces: `Poincare4D.InfiniteBranchingPlumbingTower`, its `.Boundary`, and `.Interior`. The H4 atlas is `Boundary.boundaryChartedSpace_limit`; the E4 atlas is `Interior.chartedSpace`.

## Actual author verification

Official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`:

- All four complete sources freshly compiled to `objects/`, exit 0 with empty diagnostic logs.
- All **62** public declarations (22 + 2 + 26 + 12), including the named T2 instance and both instance-reducible atlas definitions, checked with `#print axioms`.
- Only `propext`, `Classical.choice`, and `Quot.sound` reported.
- No forbidden proof tokens or unresolved imports.
- All **5,152** actual import-header/configuration hashes unchanged, all four source-freeze hashes matching.

Evidence: `source-freeze.json`, `evidence/verification.json`, `evidence/declarations.json`, `evidence/AxiomAudit.lean`, source logs, and before/after hash inventories. Replay with `python3 research/infinite_branching_tower/verify.py` from the repository root. The independent review is separate; this directory's evidence is expressly the author gate.

## Scope

This is an actual infinite quotient with a proved boundary-compatible topological four-manifold structure. It includes leaves and empty levels without losing their previously included stage points. It does not establish simple-connectivity or contractibility of the limit in this batch, does not supply the framing and standardness of a Casson handle, and does not finish or submit the original 4D Poincare benchmark. Canonical sources, older frozen research sources, and the delivered ZIP were not modified.
