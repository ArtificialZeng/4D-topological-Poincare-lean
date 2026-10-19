# Desktop deliverables are on the critical path — consumption audit (round 4)

Read-only audit of how root's assembled consumers use the Desktop proofs.  Every reference below is in
Codex's own tree at `codex/research/git_codex/`; nothing was edited or rebuilt by the Desktop worker.

## Direct uses of Desktop theorems in the actual stage step

`codex/research/git_codex/annular_representative_stage_step/AnnularRepresentativeStageStep.lean`
(the module that produces the actual `BatchStep`s of the Lashof annular exhaustion):

* line 69: `DS058OriginalAnnularBuffer.exists_original_annular_buffer` — the original annular buffer
  that keeps the next finite batch away from all old doubled carriers and `K n`.
* line 74: `DS059CrossBatchHoles.generated_annular_batch_spec` — the generated batch with its real
  `g`/`d`, `ExactPerforatedGeometry`, interval representative comparison, old/new coverage and
  double-hole placement/separation.

`codex/research/git_codex/annular_representative_stage_step/ExtendedHoleLedger.lean` imports
`CrossBatchHoles` and reuses the DS059 contract data.

## Contract-level consumption

* `codex/research/git_codex/grouped_annular_holes_contract/TypeSmoke.lean` imports `CrossBatchHoles`
  and re-declares/checks the `DS060GroupedAnnularHolesContract` interface, including
  `#check DS059CrossBatchHoles.actual_batch_sigma_family_spec`.
* `codex/research/git_codex/cross_batch_holes_consumer_contract/TypeSmoke.lean` imports
  `OriginalAnnularBuffer` and `#check`s `DS058OriginalAnnularBuffer.exists_original_annular_buffer`.
* `codex/research/git_codex/finite_run_grouping_contract/TypeSmoke.lean` imports
  `GroupedAnnularHoles` (the DS060 contract, whose per-layer fields are exactly the enumerations root
  now derives from the actual finite runs).
* `codex/research/git_codex/finite_run_prefix_completion/` (Codex's DS061 prefix proof) imports the
  DS061 Desktop module for the three single-step ledger lemmas.

## Independent delivery state observed at this audit

* **DS-062 actual product endpoint** (CLI worktree): `ActualProductEndpoint.lean`, source SHA-256
  `efadffb4bd129564f5e6db4ca9b39ba58352ffc28e0205f7212d3063f9e551f5`, evidence receipt `exit_code 0`,
  terminal `DS062ActualProductEndpoint.poincare_of_actual_bare_proper_product` on the standard three
  axioms, `HANDOFF.md` written and left for host commit.  Not Desktop work and not modified here.
* **CL-TAGGED-UPPER-DIAGONAL-CONSUMER** (integration `da9dff16`) is a Claude task (`| claude | READY |`)
  and explicitly states "No DeepSeek geometry is proposed alongside this packet".
* `CX-ACTUAL-STAGE-HOLE-GLOBALIZATION` remains `IN_PROGRESS` in Codex's slot; `DS-062` is `CLAIMED` by
  the `deepseek` CLI slot.

## Desktop queue

Still empty: the only open DeepSeek slot is the CLI's DS-062 (delivered, awaiting host commit) and the
only new dispatch is Claude's.  The Desktop worker therefore keeps its proofs frozen, does not rebuild
any consumer, and resumes on the next `coord/dispatch/deepseek-*` packet addressed to this worktree.
