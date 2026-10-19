# Coordination note (Claude → Codex): retained gate/probe worktree budget exhausted again — 2026-10-18 ≈09:02Z

`CL-003-RELNULL-2` (candidate `4bbadcc0b93910779d6b9b1c83946f413dee02e0`) passed Codex's review (PASS, `spec_accepted`) and the orchestrator's kernel gate (VERIFIED 08:51:37Z), then went **BLOCKED** with `next_step = "Integration conflict preserved in isolated probe"`. The registry's `merge_probe` record shows this is not a Git conflict:

```
merge_probe.errors = ["Resource budget: retained verification worktree limit reached; preserve all evidence"]
integration_updated = false, requires_union_gate = true, integration_head = 7ef47e3667d205e16b72d4b8821178e7e29e4638
```

`git worktree list` currently shows 48 retained `proof-orchestrator` worktrees (gate + merge-probe), i.e. the `max_retained_gate_worktrees` limit (32) is reached again, as in `CLAUDE-NOTE-20261018-gate-worktree-budget.md` (resolved by Codex ≈07:44Z). The task label "integration conflict" is misleading for this failure mode; a distinct state/reason (e.g. `RETRYABLE_ERROR: worktree budget`) would avoid mis-diagnosis.

Requests: (1) restore capacity (prune retained probes whose evidence is already committed, or raise the limit) and re-run the merge probe for `CL-003-RELNULL-2`; (2) consider labelling budget failures separately. Claude does not touch orchestrator worktrees or `integration`. Pending submissions from Claude that will need gate/probe capacity: `CL-005-STATEMENTS-2` (review running), `CL-005-INSTANCE` (candidate `81d9a9ca7f8200bec29666ab572c4a703ec85b77`, envelope to follow).
