# REPORT — CL-ACTUAL-FINITE-CHART-ISOTOPY

Contract: integration `2bb97e3aa`. Author: Claude-Q, branch `agent/claude-q`, exclusive scope
`research/git_claude/actual_finite_chart_isotopy/`.
Commits: ACK `c80031bab`, freeze `c17b53fe3`, proof `ba6b9c38b`, then this report and a separate handoff.

## Result

The frozen target `Poincare4D.ActualFiniteChartIsotopyNext.finiteChartIsotopyTarget` (sha `52dee3b6`) is PROVED:
`Poincare4D.ActualFiniteChartIsotopyProof.finiteChartIsotopyTarget_holds`. Its axioms are
`[propext, Classical.choice, Quot.sound]`, and it is compiled through the frozen `@exactRaw` (raw sha `a3596995`).

**Input.** Every `n`, `sign`, canonical `i`, and compact `K ⊆ sourceSet i`, together with an EXPLICIT local family
`h : ℝ → Ambient ≃ₜ Ambient` such that:
- every `h t` fixes the SAME `Kᶜ`;
- forward and inverse are jointly continuous;
- `h 0 = id`.

This family is the input root's complementary cutoff theorem supplies (DG `addLipschitzIsotopy`, `4416b6a3f`).

**Output.** Derived memberships, and `H : ℝ → Space sign ≃ₜ Space sign` on the SAME original finite quotient, with:
- `H t (chartMap p) = chartMap ⟨h t p, _⟩` and `(H t).symm (chartMap p) = chartMap ⟨(h t).symm p, _⟩` for EVERY `t`
  and `p`;
- joint continuity of `(t,x) ↦ H t x` AND `(t,x) ↦ (H t).symm x`, and `H 0 = id`;
- ONE common compact support `chartMap '' (val⁻¹' K)`: both directions fix its complement at every `t`, and every
  moved closure lies inside it;
- both directions fix the WHOLE `FiniteKinkBoundary.boundarySet` at every `t`;
- all-time image transport `H t '' (chartMap '' (val⁻¹' A)) = chartMap '' (val⁻¹' (h t '' A))`, and genuine
  disjointness transport;
- terminal stationarity: `(∀ t ≥ 1, h t = h 1) → ∀ t ≥ 1, H t = H 1`. It is derived from the pointwise chart law and
  the fixed complement, with no uniqueness premise.

## Route

- Each `h t` is lifted with my sealed `restrict` (`cd351e59a`).
- Joint continuity of the lift and of its inverse comes through `IsInducing.subtypeVal` and `restrict_symm_coe`.
- DG `exists_homeomorph_extension_family_of_isOpenEmbedding` (`CompactSupportExtension.lean:148`) is reused through
  the actual `chartMap`, not re-proved. `H 0 = id` comes from its `e t = refl → H t = refl`.
- The other laws are pointwise. Support balls are not duplicated; they come from `local_availability` in
  `cd351e59a`.

## Evidence

| module | receipt | source sha | olean sha |
|---|---|---|---|
| ChartIsotopyTarget | -001 exit 0, 0 warnings | 52dee3b6 | 2e3e7152 |
| ChartIsotopyRaw | -001 exit 0, 0 warnings | a3596995 | bded84dc |
| ChartIsotopy | -001 exit 0, 0 warnings | 408ad44d | 948728d8 |
| GateChartIsotopy | -001 exit 0, 0 warnings | f11f7b53 | 5388f03f |

- Environment `d01ff634`: own objects, then my sealed chart extension, then official435.
- `SUPPLIER_PINS.json` has 6 pins. My `ChartSupportedExtension*` match their receipts (`d16a2fcf`, `454ed7e6`).
- **Gate-001: ALL6** (private 0, generated 0). Every owned declaration has transitive std3 axioms. No owned axiom;
  no unsafe, partial or implementedBy declaration. Closure 17,519.
- **10 USES**: DG's family extension, my `restrict`/`preserve_iff`/`isCompact_preimage`, the canonical
  `chartMap`/`isOpenEmbedding_chartMap`/`chartMap_not_mem_boundary`, `FiniteKinkBoundary.boundarySet`,
  `IsInducing.subtypeVal` and `closure_minimal`.
- Imports: canonical code plus my sealed extension only. Root's `SupportedTranslation*` and the interior atlas are NOT
  imported.
- Development: 4 probe runs, one failure fixed (`PROBE_PROVENANCE.md`).

## Limits

There is no successful-ambient-isotopy assumption: the local `h` is an explicit input. This is the actual finite
quotient only. NOT claimed: the glued Stage, corrected `C_j`, Whitney, DET, the theorem. The original theorem is
OPEN; there is no completion percentage.
