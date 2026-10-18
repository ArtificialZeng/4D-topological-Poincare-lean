# DS-001-NORMAL-TUBE-GEOMETRY handoff 29: explicit polygonal ray formula; engulfing build scope

Date 2026-10-18. Owner DeepSeek. Proof commit **`26faaa22`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`241be833a9fcbed7beee98c9a700a360fb945084f5d50dbb3a0e6c6241ffddd5`. Scoped proof commit only;
no acceptance, no global tube producer, no original theorem.

## What this round adds (compiled)

`RegularRayChart.shearSeqChart_ray_apply`: the ray of the shear-sequence chart at parameter `t`
is the **original chart evaluated at the explicit model point**

```
(1 + t,  - Σ_j max 0 (1 + t - c_j) • v_j).
```

This is the concrete axis formula the producer reads off (the closed-form axis of
`shearSeq_apply` transported through the ambient chart).  It makes the polygonal ray explicit at
the chart level, complementing `shearSeqChart_tube`, `shearSeqChart_center` and
`shearSeqChart_fixes_collar`.

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T124650Z/`: official Lean 4.35.0,
**266 owned declarations**, all transitive axioms exactly
`propext`, `Classical.choice`, `Quot.sound`, zero diagnostics, no
`sorry`/`admit`/own axioms/`unsafe`/`partial`/`implemented_by`.

## Engulfing build scope (from the previous round's cache finding)

The `DifferentialGeometry/Topology/Engulfing/` subtree contains many **source-only** files
(`Newman/**`, `Obstacle/**`, `Prism/**`, `Simplex/**`, `Local/**`, `ProtectedPolyhedron.lean`,
`NewmanTheorem.lean`, `CellEngulfing.lean`, `ConnellCover.lean`, `EngulfingSequence.lean`,
`MapEngulfingSequence.lean`), and none of them is built in the pinned differential-geometry
cache.  The import chain of `ProtectedPolyhedron` (`SubcomplexNeighborhood`, `NewmanProblem`,
`CompactSupportExtension`, `Mathlib.Geometry.Manifold.HasGroupoid`) still needs those
prerequisites built.  Making the engulfing reuse input importable is therefore a **dedicated
build task with its own provenance and axiom audit**, not a one-round addition; this worktree
did not attempt it and did not modify the read-only reference repository.

## Status and boundaries

Nothing new is assumed.  These 266 declarations are author-checked only.  The general tube
producer, the engulfing build, and the original theorem remain **open**.  No integration or peer
acceptance claimed.  No browser use.
