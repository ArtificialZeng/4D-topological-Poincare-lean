# Actual simplicial contraction of formal point germs

The terminal is now constructed on the existing carrier:

```lean
LashofPointSimplicialContraction.contractionHomotopy :
  SSet.Homotopy
    (𝟙 (LashofFormalGermSSet.formal (E := E) E Q ({0} : Set E)))
    (LashofPointSimplicialContraction.normalizer (E := E) (Q := Q))
```

Assumptions: `NormedAddCommGroup E`, `NormedSpace ℝ E`,
`TopologicalSpace Q`, `ChartedSpace E Q`. No finite-dimensionality,
parameter compactness, filler, or desired homotopy is assumed.

`normalizer_app` identifies each component with
`reparam (contractGerm F) (atTime 1)`. `cylinderMap` is the actual natural
transformation from the simplicial tensor product with `Δ[1]`.
At a pair `(F, θ)` it pulls `contractGerm F` back along
`x ↦ (x, simplexTime θ x)` on the original coordinate simplex.

The time helper uses the original `parameterMap (stdSimplex.objEquiv θ)`
and `coordinateHomeomorphI`, not an assumed time assignment. Its naturality
holds for every simplex-category map and its two simplicial endpoints are
the literal constant times zero and one. These facts and
`contractGerm_reparam` prove full cylinder naturality, including degeneracies.
The homotopy endpoints are proved as equalities of natural transformations.

## Files and author validation

- `SimplicialContraction.lean` source SHA-256:
  `7a645d44351d963beaa190495d3c9f5003dfb6f82b36d781158b38816f4fa6de`.
  Official Lean 4.35.0 succeeded in
  `build/SimplicialContraction-005.json` / `.log`, exit 0, 2.79 seconds,
  no warning/error diagnostics. `normalizer`, `cylinderMap`, and
  `contractionHomotopy` print only the standard three axioms.
- `SimplexIntervalTime.lean` is the disjoint helper authored by delegated
  `core_semantics`, source SHA-256
  `91d024876aed018b32c0e8d19a07a1405d4dae47130efeba6f8e7a2afeafd24c`.
  Its first official Lean 4.35 build succeeded in
  `build-time/run-001.json` / `.log`; all four printed declarations use
  only `propext`, `Classical.choice`, `Quot.sound`, with no diagnostics.
  The helper source and its recorded hash were inspected during assembly.

Failed main attempts are preserved. They concern the missing direct formal
SSet import and explicit product/formal-carrier types for rewriting;
none introduced additional mathematical assumptions. Run 002 proves the
earlier normalizer-only stage, not the full final homotopy.

## Consumption

Import `SimplicialContraction` using `environment.json`, which prepends both
private object directories to the existing contraction-naturality bank:

```text
/Users/zeng/Lean4D-worktrees/codex/research/git_codex/formal_point_comparison/simplicial_contraction/objects
/Users/zeng/Lean4D-worktrees/codex/research/git_codex/formal_point_comparison/simplicial_contraction/build-time/objects
```

Exact author commands, source hashes and inherited `LEAN_PATH` are recorded
in the corresponding build receipts. No old source or library object was
rebuilt or modified, and no Git operation was performed. This is author
compilation and assembly, not independent review of the two new modules.

The separate simplicial inverse and canonical normalized-endpoint equality
are root/other-agent work. This module proves the stated homotopy on formal
point germs; it does not alone claim a differential homotopy equivalence or
the original global smoothing theorem.
