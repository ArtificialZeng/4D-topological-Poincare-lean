# REPORT — CL-ACTUAL-FINITE-CHART-SUPPORTED-EXTENSION

Contract: integration `d7d5e09b3`. Author: Claude-Q, branch `agent/claude-q`, exclusive scope
`research/git_claude/actual_finite_chart_supported_extension/`.
Commits: ACK `72a4167bc`, freeze `cccc6c563`, proof `cd351e59a`, then this report and a separate handoff.

## Result

The frozen target `Poincare4D.ActualFiniteChartSupportedExtensionNext.finiteChartSupportedExtensionTarget` (sha
`b1adfbea`) is PROVED: `Poincare4D.ActualFiniteChartSupportedExtensionProof.finiteChartSupportedExtensionTarget_holds`.
Its axioms are `[propext, Classical.choice, Quot.sound]`, and it is compiled through the frozen `@exactRaw` (raw sha
`afd5ee08`).

It covers every `n`, `sign`, canonical `i : ChartIndex n`, compact `K ⊆ sourceSet i`, and Ambient homeomorphism `h`
fixing everything outside `K`:
- **(0)** Preservation is DERIVED: `x ∈ sourceSet i ↔ h x ∈ sourceSet i`, and `h '' K = K`. There is no extra
  hypothesis.
- **(1)** There is `H : Space sign ≃ₜ Space sign` on the SAME original finite quotient with
  `H (chartMap sign i p) = chartMap sign i ⟨h p, _⟩` for EVERY `p : sourceSet i`.
- **(2)**
  - `H` fixes every point outside the literal compact `chartMap sign i '' (val⁻¹' K)`;
  - `closure {x | H x ≠ x}` lies inside it;
  - `H` fixes EVERY point of `FiniteKinkBoundary.boundarySet sign`.
- **(3)** `H.symm (chartMap p) = chartMap ⟨h.symm p, _⟩`. `H.symm` fixes the complement of the compact image and
  the whole boundary.
- **(4)** `H '' (chartMap '' (val⁻¹' A)) = chartMap '' (val⁻¹' (h '' A))` for every `A ⊆ sourceSet i`. If
  `A, B ⊆ sourceSet i` and `Disjoint (h '' A) B`, then the transported sets are genuinely disjoint in the quotient.
  No ambient disjointness is assumed.
- **(5)** Every physical-interior `x` has `i`, `p` and `r > 0` with `closedBall p r ⊆ sourceSet i` and
  `chartMap i p = x`. These support balls do not change the chart domain.

## Route

- `maps_K`: if `h x ∉ K`, then `h (h x) = h x`, so `h x = x ∈ K`; the same holds for `h.symm`.
- The restriction `Homeomorph.subtype` is extended through the actual `isOpenEmbedding_chartMap` by DG's
  `exists_homeomorph_extension_of_isOpenEmbedding` (`Homeomorph/CompactSupportExtension.lean:82`), reused and not
  rewritten.
- Boundary fixation comes from `chartMap_not_mem_boundary`.
- Inverse laws come from `Homeomorph.symm_apply_eq`.
- Disjointness comes from the injectivity of `chartMap`.
- Availability comes from `exists_chartMap` + `isOpen_sourceSet`.

Bounded duplicate search: the extension theorem's existing users (`RetainedExpansion`, `CellMoves`,
`GeneratorRadiusChange`) do not touch the finite `chartMap`, and no SAME-object supplier exists.

## Evidence

| module | receipt | source sha | olean sha |
|---|---|---|---|
| ChartSupportedExtensionTarget | -001 exit 0, 0 warnings | b1adfbea | 454ed7e6 |
| ChartSupportedExtensionRaw | -001 exit 0, 0 warnings | afd5ee08 | 68fe8680 |
| ChartSupportedExtension | -001 exit 0, 0 warnings | b26b8e88 | d16a2fcf |
| GateChartSupportedExtension | -001 exit 0, 0 warnings | 767aab44 | 926c1960 |

- Environment `5bcb4dfd`: own objects, then the official435 path. `SUPPLIER_PINS.json` pins 5 canonical modules,
  including DG `CompactSupportExtension`.
- **Gate-001: ALL14** (private 0, generated 1). Every owned declaration has transitive std3 axioms. No owned axiom;
  no unsafe, partial or implementedBy declaration. Closure 17,522.
- **11 USES**: DG's extension theorem, `chartMap`/`sourceSet`/`isOpenEmbedding_chartMap`/`isOpen_sourceSet`/
  `chartMap_not_mem_boundary`/`exists_chartMap`, `FiniteKinkBoundary.boundarySet`, `Homeomorph.subtype`,
  `Subtype.isCompact_iff` and `closure_minimal`.
- Imports are canonical only. Root's `SupportedTranslation*` (GP-b) and `FiniteInteriorSmoothMain` are NOT imported.
- Development: 4 probe runs, one failure fixed (`PROBE_PROVENANCE.md`).

## Limits

`h` is an explicit input from root's compiled cutoff producer; this is not an unconditional ambient move. NOT
claimed: Stage PS, prescribed framing, changed `C_j` arcs, 4.3, DET. The original theorem is OPEN; there is no
completion percentage.
