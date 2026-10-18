# DS025 minimal continuation / handoff brief

Prepared read-only from fixed Git snapshots on 2026-10-19. **This is the existing DS025 task, not a new dispatch.** The unchanged authority remains integration `coord/tasks/DS-025-TOP-CELL-SHELL.md`, obligation key `s2.actual-top-cell.supported-shell-to-trace-neighborhood`. Owner: DeepSeek Desktop, `/Users/zeng/Lean4D-worktrees/deepseek`, branch `agent/deepseek`.

## Latest fact: the WIP has been superseded by a completed author candidate

Do **not** resume from `7599e93a1e67e88e6ba5971275a1b8e42021029c` as though its four errors/three temporary sorries remain the current terminal. Preserve that WIP/history unchanged.

- Claim: `abc2b84dd4cdbd1afa3b701cc40a60d4eb44c870`, 04:28:38 +08:00, with `research/git_deepseek/DS-025-top-cell-shell/CLAIMED.md`.
- Completed proof candidate: **`71be4ba955ca12bc3626d7279f736defa861f7a9`**, 04:55:54 +08:00.
- Latest inspected handoff/verification commit: **`674ccabc77ee577979b5a73e01cb7f74a6c167e4`**, 04:56:31 +08:00. Its additions are post-completion `Verify.lean` and the handoff addendum; it does not replace the main proof.
- Main source: `research/git_deepseek/DS-025-top-cell-shell/TopCellShell.lean`, SHA256 **`e94bf94efc039f0d747f05adbb32279d3fc6eaf856c721d411276b530fb43148`**.
- Public terminal: `topCellShell (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] : LashofTopCellShellContract.TopCellShellContract E`.
- Handoff: `coord/handoffs/DS-025-TOP-CELL-SHELL-HANDOFF.md` at the latest inspected commit.

The original integration reservation still reads `IN_PROGRESS` / `AWAITING_HANDOFF`; it lags the new committed author candidate. This brief does not change that state or claim independent/integration acceptance.

## Existing exact author build evidence; no routine wait before downstream development

`coord/milestones/DS-025-TOP-CELL-SHELL/20261018T205535Z/verification.json` records:

- official Lean4.35.0, actual complete-source exit0;
- source hash above, own-worktree compilation and isolated target output;
- 54 owned declarations, axiom audit exit0, standard three axioms, no sorry in the delivered main source;
- actual warnings (unused variables/section variables and deprecated `push_neg`): **not** zero diagnostics;
- status `AUTHOR_KERNEL_PASS_PENDING_PEER`, `peer_review_complete=false`;
- dependency cache hash lock **not provided by this scoped driver**; inherited cache provenance belongs to a separate milestone, not a newly verified whole-library build here.

The author gate started while HEAD was still `7599e93a` and compiled the actual newly written `TopCellShell.lean` hash before committing it as `71be4ba9`. The recorded start-HEAD is not the source candidate; use the exact committed source SHA/hash above.

Compile environment: `coord/handoffs/DS-025-contract-environment.json`; source root is the DS025 directory. The recorded direct Lean command uses official435 with `-DautoImplicit=false -DmaxHeartbeats=8000000`, `--root=/Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-025-top-cell-shell`, and the single main source, outputting to `.lake/collaboration/DS-025-TOP-CELL-SHELL/20261018T205535Z/objects/TopCellShell.olean`. Its recorded main-object SHA is `166aec63f0742eb378c0973a9ff74251b0baa5e03f223801670773444acef047`.

**Immediate next action is handoff/intake and downstream use of this exact author-compiled candidate, not another proof attempt, routine audit loop, or wait for peer approval.** Root owns milestone review/integration. Any later distinct proof work needs a distinct approved obligation; this brief does not invent one.

## Existing construction and precise residual boundary

The complete main file consolidates the needed analytic pieces. It uses the genuine round expanded chart at index4 and removes Fin0 to produce an E4 **open** chart with source `univ`, exact original closed-ball/cell and sphere/trace images. It then obtains a shell threshold by compactness, constructs the supported radial compression, extends its inverse through that actual open embedding, and proves all original contract outputs: doubled-hole interior containment, same-cell preservation, whole cell-minus-hole image in arbitrary V, outside-interior fixation and one open full-trace identity neighborhood.

Do not reassign: arbitrary compact-set `HandleData`; a finite fold; regular-family restriction; the closed-pair-only `ShellChart`; existing radial compression; the old radial scratch or whole-hole omission. The earlier `ce0de718` closed-pair-to-global-chart claim was withdrawn in the actual claim; the final source correctly consumes `exists_round_protected_expanded_chart` rather than pretending a closed ball is a globally sourced open chart.

There is **no author-reported DS025 terminal proof residual after `71be4ba9`**. What remains outside this author candidate:

1. separate milestone semantic/kernel/integration acceptance and dependency identity/provenance;
2. subsequent formal-datum/source-isotopy compatibility and actual finite/global realization. DS025 does not prove these, full Lashof comparison, S2 or Poincare.

One concrete intake identity issue is disclosed in the handoff: the norm-chart bridge's flat import tree and the contract's original canonical tree collide on existing qualified names. The source therefore contains a restatement of the same `TopCellShellContract` definition. The author reports a byte-identical definition-body comparison and terminal `#check`/axiom query; that is not permission to weaken the contract or import two competing identities together. Root's downstream consuming build must choose a single coherent dependency identity and confirm the exact contract when integrating. The original task/specification remains unchanged.

## Allowed files and any necessary follow-up build

Existing task scope only:

- `research/git_deepseek/DS-025-top-cell-shell/`;
- its DS025 handoff and small exact build/command records as already authorized by the original contract.

Do not edit DS011/DS024, Codex's contract/source, another worktree, task registry, permissions or session state. Keep `TopCellShellWIP.lean` and all failed attempts; do not import or validate that failed WIP as the main proof. Avoid importing every earlier helper alongside the consolidated source because repeated declarations are not additional proof modules.

No compilation was run for this brief. If a genuinely necessary new source edit is later made in the allowed task scope, run one normal official435 complete-source compile in the supplied coherent environment and a terminal `#print axioms topCellShell`; retain the actual command/log and warnings, commit exact allowed files, and write a concise handoff with source SHA, result and next consuming edge. Do not repeat old-library/all-owned audits merely to continue downstream. If commit is blocked by metadata permissions, preserve a small explicit ready-for-commit record under the existing task scope; do not force/reset/clean history.

## Delivery and claim facts are separate

- **Claim received:** independently visible Git claim `abc2b84d` and the integration reservation naming that claim. The original task was already assigned to the existing Desktop owner; no CLI duplicate is justified.
- **Submission visible:** proof `71be4ba9`, handoff/verification `674ccabc`, and the actual author receipt are available in Git.
- **This brief:** prepared only in the Codex worktree. It has **not** been committed, GUI-delivered, sent to a worker, or acknowledged by DeepSeek. Its creation is not a new dispatch/delivery receipt or a change to the original claim.
