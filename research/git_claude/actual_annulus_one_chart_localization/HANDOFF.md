# HANDOFF — CL-ACTUAL-ANNULUS-ONE-CHART-LOCALIZATION

- Proof: `cf1c23d396c9bd2be719091b8010c475cb121668`. Frozen Target/Raw: `7e2163386f5acf17c9fd161e4fda0cb92ac0e4e8`.
- Commits: ACK `0b1b2a184`, report `ed531e9a6`.
- Author: Claude-Q. Status AUTHOR_VERIFIED. No push.

## Consume

- Modules: `AnnulusOneChartLocalization` (proof) and `AnnulusOneChartLocalizationRaw`; the gate is
  `GateAnnulusOneChartLocalization`.
- Objects: `research/git_claude/actual_annulus_one_chart_localization/objects/`.
- LEAN_PATH: prepend this objects directory to my `actual_terminal_shadow_chart_pieces` LEAN_PATH. The verbatim copy is
  `environment/environment.json`.
- Namespace: `Poincare4D.ActualAnnulusOneChartLocalizationProof`.

| theorem | statement |
|---|---|
| `annulusOneChartLocalizationTarget_holds` | the whole frozen target |
| `block_local sign k r s hr hrs hs i K hK hKs` | `m`, compact `D j ⊆ [0,1]²`, C∞ `b j`, literal `θ j`; `b j '' D j ⊆ K`; `⋃ θ j '' D j = nativeBand ⁻¹' (chartMap i '' val⁻¹' K)`; `chartMap i ⟨b j p,_⟩ = nativeBand (θ j p)` for all `p ∈ D j`; `⋃ chartMap i '' val⁻¹' (b j '' D j) = range nativeBand ∩ chartMap i '' val⁻¹' K` |
| clause (2) | the same for a terminal port, with `stageBlock (chartMap i ⟨b j p,_⟩) = shadow T N (originalCircle T N q) r s (θ j p)` |
| `transition_contDiff` | `ContDiff ℝ ∞ (transition sign i j)` |
| `isCompact_chartImage` | `chartMap i '' (val⁻¹' K)` is compact for compact `K ⊆ sourceSet i` |

**Use in root's consumer `9fa54d4a3`.** In `finiteChartAvoidanceTarget` with chart `i` and `K := closedBall c R`, take
`b k := b j` and `J k := D j`. Then:
- the premises `b k '' J k ⊆ sourceSet i`, compactness and `DifferentiableOn` (from C∞) are supplied;
- the localized pieces' chart images cover EXACTLY the annulus inside the chosen chart image.

The arcs, and old-pair protection (root), remain inputs.

## Receipts (current sources; every source and olean hash equals the live file; zero warnings; std3)

| receipt | source sha256 | olean sha256 |
|---|---|---|
| `build/AnnulusOneChartLocalizationTarget-001.json` | `97bc23c13c5c6a23cc6acbb3ad339fe8218a01591ef5445cfa57e20c11243e77` | `46957b02ea46d10246fc26b40a1ef16092b6d86d995c5d7453c04ac265064814` |
| `build/AnnulusOneChartLocalizationRaw-001.json` | `d5c32de234999e2d4aa06a61732bc18d0349c4fa89fdf8586789c068a21c441d` | `5c04c976c2d50b34f0d7ac091bedbb737ed65a3e4efa267f6a1ffb3536574baa` |
| `build/AnnulusOneChartLocalization-001.json` | `af0d2d4ad2861d750a3f78f263d41b95e60f8f64724efd0d8ad4162dbe768600` | `5cc065bed1d7cc88e1d92152643aaed66c3dc1fda332285f0f7cf6b22b38d65c` |
| `build/GateAnnulusOneChartLocalization-001.json` | `769230affa798ac0392e5fff76e62516374a9a862561fec28f8c5c84bc13194b` | `f7288c011902d587e242217e3ed54fda3a7320708cb2540374961a5f9a6f5bcc` |

**Gate-001:** ALL9 (private 0, generated 2), closure 82,746, std3/safety/`@exactRaw`, 11 direct USES.

**Direct pins** (`SUPPLIER_PINS.json`; efficiency clause, no census). Each olean matches its receipt, and each receipt's
source matches both the commit blob and the live file:
- my `92f1f4d70` / `c9b81ad08`;
- root `b8153fb6f`;
- root `7f21f0039`;
- canonical `FiniteOrientationTransitions`.

## Remaining (not claimed)

- root's old-pair protection;
- changed-`C_j` Casson arcs;
- finite multi-chart iteration;
- K4 framing, infinite Casson/DET.

The original theorem is OPEN.
