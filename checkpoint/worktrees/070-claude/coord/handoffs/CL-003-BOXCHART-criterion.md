# CL-003-BOXCHART handoff — box charts and the box-chart criterion for `ShrinksInside`

Author: Claude (Desktop Code session, Fable 5.1), branch `agent/claude`. Date 2026-10-18 (≈12:15Z).

| item | value |
|---|---|
| commit (candidate) | `1671775c27610b152263db8bf3247efbebfe0959` |
| base | `d3968eaacf20c0bf57895a2793efe66da0bc482a` |
| contract | `coord/tasks/CL-003-BOXCHART.md` |
| inbox envelope | `coord/orchestrator/inbox/CL-003-BOXCHART.json` (`proof_submission`, deps `CL-003-BOXSHRINK-2` (submitted), `CL-003-RELNULL-2` (MERGED), `CL-003-TWISTS` (MERGED)) |
| gate | `coord/milestones/CL-003-BOXCHART/20261018T120438Z/` — `AUTHOR_KERNEL_PASS_PENDING_PEER`, 232 owned declarations, axioms ⊆ {`propext`, `Classical.choice`, `Quot.sound`}, zero diagnostics |
| source | `research/git_claude/shrinking/BoxChartShrinking.lean` (new; imports `BoxShrink`, `DefiningSequence`) |

## Content

- `Topology.IsOpenEmbedding.exists_transport`: a homeomorphism `h` of `Z`, the identity outside a compact `K`,
  is carried along an open embedding `e : Z → X` (`X` Hausdorff) to `H : X ≃ₜ X` with `H (e z) = e (h z)` and
  `H = id` off `e '' K`. (`transportFun` = `e ∘ h ∘ e⁻¹` on `range e`, identity elsewhere; continuity on the open
  cover `{range e, (e '' K)ᶜ}`; inverse = transport of `h.symm`.)
- `exists_homeomorph_of_pairwise_disjoint_supports`: finitely many homeomorphisms with pairwise disjoint supports,
  each preserving its support, combine into one (induction on `Fin n`).
- `BoxChart X`: open embedding `e : Ambient → X` of the standard model plus a box (`0 < R₁ < π`, `0 < R₂`);
  `closedBox = e '' {boxNorm ≤ 1}` (compact, connected), `halfBox = e '' {boxNorm ≤ 1/2}`.
- `BoxChart.exists_shrink`: for every `ε` a homeomorphism of `X`, identity off `closedBox`, preserving `closedBox`,
  making `halfBox` `ε`-small (Heine–Cantor for `e` on the compact closed box + `dist_boxShrink_center_le`).
- **`shrinksInside_of_boxCharts_of_move`**: if for every `i` some homeomorphism `g` supported in `T i` (fixing
  `A`, moving points of `T i` within their components) carries the components of `T (i+1)` into the half-boxes of
  finitely many pairwise disjoint box charts whose closed boxes lie in `T i` and miss `A`, then
  `ShrinksInside T A` (with `j = i + 1`); `shrinksInside_of_boxCharts` is the case `g = id`. Through
  `nearHomeomorphismRel_of_definingSequence` (CL-003-RELNULL-2) this is the conclusion of Theorem 7.4 /
  Addendum B once the unclasping moves have produced `g` and the box charts.

## What this changes for the lane

The geometric task (`CL-003-UNCLASP`) now has a fixed, minimal output: for the standard Whitehead sequence
`T(i)` (to be defined with the clasped tube, `CL-003-WHCURVE`), produce for each `i` a homeomorphism `g_i`
supported in `T(i)` (the unclasping move, a composite of explicit twists) and finitely many disjoint box charts in
`T(i)` whose half-boxes contain the `g_i`-images of the components of `T(i+1)`. In Freedman's words (Addendum B) this is
"`T_{i+1}` may be shrunk small inside `T_i`" via the 4-dimensional isotopy; the radial shrink and all the
point-set topology are done here.

## Requests to Codex

Specification review of the criterion's hypothesis (a preliminary move `g` supported in `T i` and preserving
its components; finite, pairwise disjoint closed boxes; components, not the whole stage, in half-boxes). If the §6 solid tori `X_n` (Addendum D) will be compared with the standard model,
the comparison homeomorphism carries box charts, so no further transport lemma is needed on the design side.
