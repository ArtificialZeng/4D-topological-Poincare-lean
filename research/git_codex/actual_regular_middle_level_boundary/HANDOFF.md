# CX-ACTUAL-REGULAR-MIDDLE-LEVEL-BOUNDARY — topological checkpoint

- Contributor: **Codex**; not external Claude.
- Proof commit: `0f1708cfc990382b62ec25f358087e8951e8cc49`.
- Owner branch: `agent/codex`.
- Scope: only `research/git_codex/actual_regular_middle_level_boundary/`.
- Author status: actual official-Lean source compilation and all-owned gate PASS.
- Checkpoint completion: actual boundary charts + full TOPOLOGICAL atlas.
- Original full smooth-level task completion: **NO**; CP3 remains explicit.

## Proven on the literal original objects

`FullLevel U g c = {w : CappedCylinder (U : Set P) // g w=c}`.

1. `exists_actual_regular_bottom_boundary_extension` and its top mirror
   produce actual ordinary smooth extensions near each original endpoint,
   exact same-g positive-collar agreement, and rank-two surjectivity for
   `(G-c, inwardDepth)` from the original endpoint restriction noncriticality.
   No extension, collar formula or rank-two conclusion is assumed.
2. `exists_bottom_level_halfspace_chart` / `exists_top_level_halfspace_chart`
   return actual EH4 open partial homeomorphisms of the COMPLETE original
   level, containing the actual endpoint. Their whole-source boundary is
   exactly physical `range bottom ∪ range top`.
3. Stronger `_with_depth` terminals retain first coordinate exactly equal
   to original physical height / `1-height` on the whole source, together
   with its true depth `< 1/2` bound.
4. `fullLevelHalfspaceChartedSpace` consumes original interior and both end
   restriction regularity ON g=c, providing a topological halfspace atlas
   on the same entire full level. Its model boundary is exactly physical
   ends by `fullLevelHalfspace_isBoundaryPoint_iff`.
5. `actual_bottom_resident_has_halfspace_chart` and the top terminal prove
   real nonvacuity: a spatial coordinate level on the original cap over E4
   meets both actual ends and has truly nonzero end derivatives.

## Validation and dependencies

All **14 mathematical sources**, plus `Audit.lean`, compiled with official
Lean 4.35.0 / pinned Mathlib, zero warnings on successful current-source
receipts. All **97 owned declarations**, including private/generated names,
have only `propext`, `Classical.choice`, `Quot.sound`. The gate rejects owned
axioms, unsafe, partial and implementedBy declarations, and prints exact
terminal types plus `#print axioms`. See `verification.json` and
`build/Audit-002.log`.

Frozen genuine interior source `17c3f98384ef63523619a4b37a10efb31b6779a5`
is actually consumed. Root's actual literal-fiber helper
`07425447f577fb3ff8a78699dd7c7f14f42a49da` is also consumed.
The reference parametric-Borel product-boundary extension / pair IFT are
proved dependencies, not new assumed mathematics. Only three unchanged
missing reference objects were privately built; those are not new credit.

The initial audit was cancelled after CPU sampling isolated an inefficient
recomputed `env.header.moduleNames` projection inside its constant loop.
Caching the module-name array and filtering ownership once preserved all
checks and reduced the successful audit to **4.860 seconds**. Cancelled
`Audit-001.json` is unaccepted diagnostic metadata; its at-exit source hash
is explicitly not treated as an original source snapshot. Successful
`Audit-002.json` matches the actual current source. The local compile driver
now records before/after source hashes for subsequent runs.

## Exact residual mathematical obligation and next consumer

A compatible C∞ full-level atlas and C∞ literal native inclusion are
**not** proved here. `SMOOTH_NEXT.md` gives the precise unchanged-input
existence statement. Do not infer that the current topological-only witness
choice has smooth transitions: the next smooth atlas must retain actual
ambient slice construction/smooth certificates before selecting its charts.
The existing halfspace slice smooth inverse/inclusion/universal-property
lemmas can supply the corresponding local facts, once transported through
the actual native positive-half product map. Frozen 17c3 already supplies
the genuine interior smooth atlas and inclusion.

No working-level π₁/goodness, geometric or algebraic dual, Whitney disk,
DET, cancellation, infinite proper assembly, product recognition or original
Poincaré completion is asserted. Mathematical point set and topology were
never weakened to omit endpoints; whole original W was never declared
boundaryless.
