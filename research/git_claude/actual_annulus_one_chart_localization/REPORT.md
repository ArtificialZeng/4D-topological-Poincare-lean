# REPORT — CL-ACTUAL-ANNULUS-ONE-CHART-LOCALIZATION

- Contract: integration `abd86321f`.
- Author: Claude-Q (`agent/claude-q`), exclusive scope `research/git_claude/actual_annulus_one_chart_localization/`.
- Commits: ACK `0b1b2a184`, freeze `7e2163386`, proof `cf1c23d39`.
- Status: AUTHOR_VERIFIED. Not independent semantic acceptance.

## Result

`Poincare4D.ActualAnnulusOneChartLocalizationProof.annulusOneChartLocalizationTarget_holds :
annulusOneChartLocalizationTarget` (`source/AnnulusOneChartLocalization.lean:119`) is compiled against the FROZEN
`exactRaw`.

**Clause (1), `block_local` (`:45`).** For every original `n`, `sign`, `k` with `0<r<s<1`, ANY `i : ChartIndex n` and
ANY compact `K ⊆ sourceSet i`, there are `m`, compact `D j ⊆ [0,1]²`, globally C∞ `b j`, and `θ j` in the SAME literal
`u/2` or `(1+u)/2` form (continuous on `D j`), with:
1. `b j '' D j ⊆ K`;
2. `⋃ θ j '' D j = nativeBand ⁻¹' (chartMap sign i '' (val⁻¹' K))`, an EXACT equality;
3. for ALL `p ∈ D j`: `chartMap sign i ⟨b j p,_⟩ = nativeBand (θ j p)`;
4. `⋃ chartMap i '' (val⁻¹' (b j '' D j)) = range nativeBand ∩ chartMap i '' (val⁻¹' K)`.

**Clause (2).** The same for a terminal port of the SAME Stage, with
`stageBlock (chartMap i ⟨b j p,_⟩) = shadow T N (originalCircle T N q) r s (θ j p)`. No global Stage atlas is claimed.

An empty intersection is allowed: then every `D j` is empty and both sides of (2) and (4) are empty. Nothing claims
nonemptiness.

## Why the old pieces had to be transported

`block_fin` of `92f1f4d70` puts each old piece in its OWN chart `c j`. Selecting only the pieces with `c j = i` misses
every annulus point of chart `i` that was refined into another chart. The route reuses ALL old pieces:
1. Let `C := chartMap i '' (val⁻¹' K)`. It is compact (`isCompact_chartImage` `:36`, via `Subtype.isCompact_iff`),
   hence closed in the T2 original quotient (`FiniteKinkPlumbing.instT2Space`).
2. Set `D' j := D j ∩ (nativeBand ∘ θ j)⁻¹' C`. It is compact, being closed in compact `D j` because
   `nativeBand ∘ θ j` is continuous on `D j`.
3. Set `b' j := transition sign (c j) i ∘ b j`. It is affine with a continuous-linear part, hence globally C∞
   (`transition_contDiff` `:30`).
4. For `p ∈ D' j`, take `q ∈ val⁻¹' K` with `chartMap i q = nativeBand (θ j p) = chartMap (c j) ⟨b j p,_⟩`. Canonical
   `chartMap_overlap_transition` gives EXACTLY `(q : Ambient) = b' j p`. So `b' j p ∈ K`, and the mark is in chart
   `i`.
5. Coverage: the old `⋃ θ j '' D j = univ` makes every parameter of `nativeBand⁻¹' C` lie in some `D' j`. This gives
   the exact equality (2), and the image equality (4) follows.
6. Stage: root's `original_stage_ray`.

No fresh physical-readout census was needed. There is no mathematical obstruction.

## Evidence

- **Official 4.35 builds** (my `92f1f4d70` environment verbatim, own objects prepended). All exit 0, zero warnings:

  | build | source sha256 | olean sha256 |
  |---|---|---|
  | Target-001 | `97bc23c1…` | `46957b02…` |
  | Raw-001 | `d5c32de2…` | `5c04c976…` |
  | Proof-001 | `af0d2d4a…` | `5cc065be…` |
  | Gate-001 | `769230af…` | `f7288c01…` |

  Each receipt's source and olean hash equals the live file.
- **Gate-001**, derived from my `92f1f4d70` gate:
  - ALL9 owned declarations (private 0, generated 2: `_proof_k`);
  - every owned declaration std3, with no owned axiom, unsafe, partial or implementedBy declaration;
  - closure 82,746, no unsafe constant;
  - `@exactRaw`;
  - 11 direct-supplier USES: `terminalShadowChartPiecesTarget_holds`, `chartMap_overlap_transition`, `transition`,
    `transitionLinear`, `isOpenEmbedding_chartMap`, `chartMap`, `nativeBand(_continuous)`, `original_stage_ray`,
    `shadow`, `Subtype.isCompact_iff`;
  - collaring names: 168, all via canonical `nodeBlock`.
- **Efficiency clause.** There is no whitelist, census or rebuild.
  - `SUPPLIER_PINS.json` pins 6 direct modules: my `92f1f4d70` / `c9b81ad08` (`TerminalShadowChartPieces`,
    `…Target`), root `b8153fb6f` (`TerminalCompactChartMain/Core/Target`), root `7f21f0039`
    (`TerminalShadowSmoothGeometry`).
  - For each, the olean equals its receipt, and the receipt's source equals both the commit blob and the live file.
  - Canonical `FiniteOrientationTransitions` (stable435) is used directly.
- **Probes.** `PROBE_PROVENANCE.md`; runs 001–003, all passing, all retained.

## Not claimed

- root's old compact pair protection (`actual_finite_chart_relative_avoidance`, not duplicated);
- changed-`C_j` Casson arcs;
- finite multi-chart iteration;
- K4 framing, infinite Casson/DET;
- the original theorem, which is OPEN.

Ultracode's multi-agent workflow was not used: the contract and the standing rules forbid new models and agents.
