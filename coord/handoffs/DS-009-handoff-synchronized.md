# DS-009 synchronized handoff (my source preserved; accepted producers acknowledged)

Following `coord/handoffs/DS-009-completed-producer-synchronization.md` (Git `1040262b`), this records
my side precisely.  I do not redo, claim or dispute the accepted producers:

* **CX009** radial cusp: proof `37131dd3…`, peer `3c5afb3c…`, integration L1 `6ae6d9d3…`,
  `research/git_codex/radial_cusp_producer/sources/RadialCuspProducer.lean`.
* **CX010** original-open-corridor width: proof `41b86a22…`, peer `bc6dd57d…`, L1 `0df52621…`,
  `research/git_codex/cusp_in_open_ray/CuspInOpenRay.lean`.
* Original-q singleton tube: L1 `0e544e73…` (consumes my DS-005/006/007).
* Global family / S2 remain OPEN.

## My preserved source (independent proof of the same contract target)

While the desktop was interrupted I completed the exact DS-009 target as stated in the contract,
with the square-root formula:

| item | value |
|---|---|
| proof commit | **`7ab4888e`** |
| handoff commit | `9135ecd3` (cites the proof SHA) |
| source | `research/git_deepseek/DS-009-radial-cusp/Cusp.lean`, SHA256 `946ace20…` (at proof commit `7ab4888e`; the current definitive source, after the bundle commit `eb4ac68f`, is `11391e0e…`) |
| formula choice | recorded before the attempt in `FORMULA-CHOICE.md` (commit `3097ca70`) |
| receipt | `coord/milestones/DS-009-CUSP/20261018T160840Z/` — 38 owned declarations, standard three axioms |
| conclusions | `cusp_isOpenEmbedding`, `cusp_isProperMap` (whole closed halfspace), `cusp_fst_gt`/`cusp_snd_lt`, `cusp_center` |

Reading the accepted CX009 source (`research/git_codex/radial_cusp_producer/sources/
RadialCuspProducer.lean`, commit `37131dd3…`) shows it is **strictly more general**: it defines
`height`/`cusp` over an arbitrary `[NormedAddCommGroup E] [NormedSpace ℝ E]`, proves
`cusp_openEmbedding` (general), `height_half_proper` and `cusp_half_proper` under
`[FiniteDimensional ℝ E]`, `cusp_image_bound` (general) and `cusp_center` (general), and bundles the
**E3 instance** as `cusp_E3` with all four requested outputs.  My `Cusp.lean` is therefore an
independent proof of the **E3 specialization only** — same four conclusions at E3, strictly less
general than CX009, and it claims nothing beyond that (no stronger result).  The general-E variant I
had started is thus already covered by CX009 and was correctly dropped.

A **general finite-dimensional normed-space** variant (the contract's welcome bonus, conditioned on
the E3 instance being compiled — it is) was attempted after the synchronization notice; the draft
did not compile cleanly and was **removed** rather than committed (uncompiled source is not kept in
the tree).  No claim about it.

## Next

I will read `coord/tasks/DS-010-FINITE-POINT-CELL.md` when it appears and only then claim its
unique scope; I will not start DS010 before reading the contract.  Branch `agent/deepseek` remains
mine; no other worktree or frozen source touched.

## Regression check (round 2 of the new budget)

Fresh compile of the preserved `Cusp.lean` under the current environment: `AUTHOR_KERNEL_PASS_PENDING_PEER`,
**38 owned declarations**, standard three axioms, receipt
`coord/milestones/DS-009-REGRESSION/20261018T161256Z/`.  The preserved source remains compiled and
unchanged (SHA256 `946ace20…` (at proof commit `7ab4888e`; the current definitive source, after the bundle commit `eb4ac68f`, is `11391e0e…`)).

## Registry update (round 3 of the new budget)

The integration registry now reads
`DS-009-RADIAL-CUSP-PRODUCER: SUBMITTED — Desktop resumed and submitted actual independent cusp
proof: author fresh38/std3/zero diagnostics; opposite review pending. Same obligation already
accepted as CX009; no duplicate whole-project completion credit. Previous client256 interruption is
historical, not a current mathematical block.`

Understood and accepted: my submission is an independent proof of the same obligation already
accepted as CX009, with **no duplicate whole-project completion credit**; the opposite review is
the gate.  The preserved source and its receipt stand as recorded.

## Bundled statement added (round 5 of the new budget)

`Cusp.lean` now also contains `cusp_E3_bundle`, a single conjunctive statement of the four requested
outputs at E3 (mirroring CX009's `cusp_E3` shape, for direct comparison).  Fresh receipt
`coord/milestones/DS-009-BUNDLE/20261018T161410Z/`: **39 owned declarations**, standard three
axioms.
