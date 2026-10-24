# HANDOFF: CL-ACTUAL-C3-LOCAL-SOURCE-CHART, plus the same-map extraction of integration `e38a03ae7`

Claude-Q, branch `agent/claude-q`, scope `research/git_claude/actual_c3_local_source_chart/`. Not pushed.

## Commits

- ACK: `5d7e504ae`.
- Chart freeze: `654581fe0`. Chart proof: `ec1455a02`.
- Same-map freeze: `f13a5793b`. Same-map proof: `2a5a5f3eb`.

## For consumers

- **LEAN_PATH.** Prepend `research/git_claude/actual_c3_local_source_chart/objects` and `research/git_claude/actual_truncated_third_core_incidence/objects` to root's committed LEAN_PATH; this is exactly `environment/environment.json`.
- **Chart.** `import C3LocalChart`, then use `Poincare4D.ActualC3LocalSourceChart`:
  - `c3LocalSourceChartTarget_holds : c3LocalSourceChartTarget`, the frozen type;
  - the concrete chart `c3LocalChart T w s`, with source `(0,1/4) × (1/8,1/4)` (`c3LocalChart_source`);
  - `c3LocalChart_apply`, `sourceIncl_eq`.
- **Same-map incidence.** `import TruncC3CanonicalIncidence`, then use `Poincare4D.ActualTruncatedThirdCoreIncidence.truncC3Map_single_torus_incidence T hT w`. It gives `OriginalSingleTorusIncidence` for the literal `truncC3Map T w` at `Sum.inr ⟨(⟨1/8,_⟩, crossingSource m s), t₁_gt.le⟩`, with `u = (crossingAngles s).1` and `β = betaPt s`. Use `neg_betaPt` for `-(β : ℂ) = (crossingAngles s).2`.

## Receipts

All receipts: Lean 4.35, environment `08305ade…`, zero warnings, watchdog clear.

| receipt | exit | source | olean |
|---|---|---|---|
| C3LocalChartTarget-001 | 0 | 4b334842b4b4 | 9e2fb4480a27 |
| C3LocalChart-001 | 0 | c675ce3bc0d0 | b2b50a2f9c62 |
| GateC3LocalChart-001 (ALL56, std3) | 0 | 94c644962bd9 | 603d08e51b8b |
| TruncC3CanonicalTarget-001 | 0 | ed3f3b8a7318 | 2673e8c0f631 |
| TruncC3CanonicalIncidence-001 | 0 | 52fa5a7d96ee | b5f7fd13c564 |
| GateTruncC3Canonical-001 (ALL11, std3, LITERAL) | 0 | 014612e9f2f0 | eed70ed96ec7 |

- The supplier oleans equal their committed receipts; see `SUPPLIER_PINS.json`.
- Root's radial modules are pinned at `2d055245d` and `ThirdCoreTrackMain` at `724f370fc`. My `TruncatedC3Target` and `TruncatedC3Incidence` are pinned at `516373f64` and `5f3988c1a`.

## Limitations

- The chart is a TOPOLOGICAL `OpenPartialHomeomorph` of the unchanged compact `Sum` source around the hit. It makes no claim about native derivative, tangent space or transversality; that work is root's (`0c00acd6e` / `ed153414f`) and is not duplicated here. The seam `t = 0` and the cut `t = t₁` lie outside the chart source.
- The same-map lemma is an interface extraction only. Root owns the compact/local native sphere assembly.
- The old `TruncatedC3Incidence.lean` was not edited.
- Whitney loops, framing and DET: not claimed. The original theorem remains OPEN.
