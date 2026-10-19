# CX-ORIGINAL-BATCH-RECURRENCE-DATA

Status: AUTHOR_VERIFIED / available for the actual recurrence consumer.
Proof commit: `1fdd1c67eac7a5b4de6a480de629371ba8a93b10`.
Owner: Codex boundary_consumer_packet; branch `agent/codex`.
Scope: `research/git_codex/original_batch_recurrence_data/`.

## Actual terminal and consumer

Import `OriginalBatchRecurrenceData`.
`LashofOriginalBatchRecurrenceData.original_batch_recurrence_data g d` takes the
existing actual `BufferedShellData χ D K B C` and `OriginalHoleFamily g`.
It produces the original unnormalized chart ledger required for recursive DS058:
`originalCharts g s := (g.charts s).trans χ`, with unchanged radius 1/4.

It proves unit closed-ball source inclusion, the same whole-cell image,
open and closed radius-1/4 hole identity with d's unit holes, radius-1/2 doubled
carrier identity with d's radius-two carriers, and the complete original
unit-ball-minus-open-quarter-ball shell inside g.carrier. The original χ is
only required on its actual source; no global-whole-chart premise is added.

The exact original open-hole union is `originalOpenHoles g`. The module also
proves g.carrier is the final selected carrier minus that open-hole union,
disjointness from the open holes, original D retention, and
`(χ '' C) \ originalOpenHoles g ⊆ g.carrier`.
This is true coverage outside the OPEN holes and retains their boundary.
It uses the already proved exact carrier equality plus original g.covers;
no desired coverage or extra geometric certificate is assumed.

## Validation and attribution

Official Lean 4.35.0; exit 0, zero warnings. Sixteen public declarations have
only `propext`, `Classical.choice`, `Quot.sound`. Successful receipt:
`build/OriginalBatchRecurrenceData-002.json` and matching log. The exact source
hash is in that receipt and `verification.json`.

The actual finite producer (`866bb0fb`) supplies g/d; DeepSeek's DS056
normalization is consumed through d.formula/same1/same2. Mathlib supplies
`OpenPartialHomeomorph.trans_source`, `trans_apply`, `image_comp`, and
`smul_unitBall_of_pos`; no original source or producer is rewritten/recompiled.
No DS059 new-old separation or sigma-family LF work is duplicated.

## Remaining boundary

This constructs each actual batch's original-chart/whole-shell ledger, not an
infinite recursive sequence. Recursive previous-batch accumulation, exhaustion
core coverage, finite chart covering, and map/domain stationarity remain separate
obligations. This packet does not claim a global immersion, smoothing, Casson/DET
or the original Freedman theorem. Author kernel validation is distinct from any
later assembled semantic milestone review.
