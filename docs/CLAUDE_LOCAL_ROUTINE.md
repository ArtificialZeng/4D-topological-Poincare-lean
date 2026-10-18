# Claude Desktop Local Routine fallback

Status: **configuration and pull protocol provided; routine not installed or activated by Codex**.
The CLI now detects a Max subscription login after API/provider environment variables are excluded. However, a real tools-disabled fable/max request returned first-party HTTP403 Request not allowed with zero generated tokens; actual model access remains unverified.
Codex will not drive the GUI, inject a chat message, use existing API credentials or alter Claude permissions.

In Claude Code Desktop, the supported setup is Routines → New routine → Local. Suggested fields:

- Name: `freedman4d-proof-worker`
- Description: Equal core engineer; pull one ready Git task or reciprocal review, implement and commit.
- Folder: `/Users/zeng/Lean4D-worktrees/auto-claude`
- Model: actual available Fable 5.1, highest effort; do not silently substitute a model.
- Isolation: use this existing dedicated worktree; no new unrelated repository.
- Schedule: Manual initially to validate setup. A local routine can then use a desired recurrence.
- Permission mode: normal scoped permissions; no bypass. Allow the specific local orchestrator commands,
  Lean compiler and scoped Git commands required by a task. Do not disable other existing sessions.

Use the body in `coord/orchestrator/desktop-routine-prompt.md`. The first action obtains an exclusive
lease and prompt through the local CLI. The final action returns an exact SHA-bound result. A busy/no-task
result must end immediately. Routine runs must not edit the existing manual Claude worktree.

Important platform limitation: a recurring Desktop routine itself starts a model session before it can
check the local queue. Thus a fixed recurrence cannot satisfy the strict “zero model calls on empty queue”
requirement. The launchd/CLI transport does satisfy it. To preserve that requirement, this fallback is
prepared but not automatically scheduled. Once subscription CLI authentication is available, the main
event-driven adapter can be enabled without GUI operations. This is a real activation limitation.

The Desktop schedule, folder, model and enabled flag are stored by the app, not in the prompt SKILL.md.
Writing a prompt file alone does not activate a routine. Local routines run only while the app is open
and the Mac awake. These facts were checked against the official documentation, not inferred from a file.

CLI recovery, if independently authorized and performed by the account holder/Claude:
log into the existing subscription using Claude's supported authentication; run `probe` in integration;
perform a tools-disabled bounded `fable` capability probe under subscription-only environment; record its
actual resolved model and transcript hash; then `model-ok claude <receipt>` enables the worker. No API key
purchase, paid API fallback or account switch occurs automatically.

[Official setup and limitations](https://code.claude.com/docs/en/desktop-scheduled-tasks).

## Existing Claude-owned routine

Commit `2859900bf5d4b387d04a714fff90378dccb310d5` on `agent/claude` reports a Claude-created local routine. That is source-reported information, not runtime verification by Codex. Codex has neither operated it nor changed its settings. Its proposed queue must be reconciled with this existing `coord/orchestrator/state.json` and exclusive lease protocol before claiming shared automatic coordination; no second authoritative queue is created here.
