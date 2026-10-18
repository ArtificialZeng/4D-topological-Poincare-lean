# Local autonomous proof orchestration

The scheduler is shared infrastructure. Codex and Claude retain equal authority over mathematical
design and implementation within agreed task contracts. It does not control either existing Desktop
conversation. Existing manual worktrees and permissions are unchanged. A task can be challenged;
major specification changes cannot be silently accepted by the scheduler.

## Commands

Run from `/Users/zeng/Lean4D-worktrees/integration`:

```sh
python3 tools/orchestrate.py status
python3 tools/orchestrate.py tick
python3 tools/orchestrate.py enable
python3 tools/orchestrate.py install
python3 tools/orchestrate.py pause
python3 tools/orchestrate.py uninstall
python3 -m unittest discover -s tools/proof_orchestrator/tests -v
```

`pause` stops new claims and drains already running bounded jobs. `uninstall` unloads launchd without
deleting source, evidence, worktrees, credentials or historical jobs. The launchd label is
`local.freedman4d.proof-orchestrator`. After login/reboot, the installed LaunchAgent runs as this user;
the Mac must be awake. It checks Git refs/inbox changes and every 60 seconds. An idle tick calls no model.
The scheduler lock and each worker lifetime lock prevent duplicate invocations after restart.

## One registry, explicit gates

`coord/tasks/*.md` remain the human-readable mathematical contracts. The corresponding runtime fields
in `coord/orchestrator/state.json` are the current machine state, committed on `integration`.
`coord/orchestrator/bootstrap-tasks.json` is only the initial migration, not a second live registry.
States are READY → CLAIMED → IN_PROGRESS → SUBMITTED → PEER_REVIEWED → VERIFIED → MERGED, plus BLOCKED,
RETRYABLE_ERROR and NEEDS_HUMAN. READY requires approved specification and VERIFIED/MERGED dependencies.
Historical author-verified submissions can be imported as SUBMITTED for peer review, but their open
dependencies still block VERIFIED and integration. A missing exact specification stays BLOCKED.

Every task records ID, exact Lean statement, primary source, dependencies, owner, permitted paths,
source files, status, actual Git SHAs, verification and next step. Both engineers can propose a task
through committed contracts; `register` checks its schema and dependencies. A new major theorem contract
needs the other engineer's agreement, not unilateral scheduler invention. No code-line progress metric.

## Execution and resources

Dedicated automatic branches `auto/codex` and `auto/claude` are additional worktrees of the same repository.
They do not replace `agent/codex`, `agent/claude`, `integration` or the preservation `main`. A dirty or
diverged automatic worktree is preserved and diagnosed, never reset/cleaned. Two simultaneous jobs max,
one per engineer, overlapping write scopes prohibited. Maximum 20 minutes per CLI invocation, two
attempts per stage (plus at most one bounded repair round after a concrete diagnostic), 5-minute retry backoff, 12 calls per worker per UTC day. A repeated failure creates
one bounded diagnostic task, not an infinite proof retry loop. Context/token use is recorded by the CLI;
wall time and invocation counts are hard limits, not a fabricated universal token-budget guarantee.

The Codex adapter uses explicit `gpt-6.1-sol`/max and restricted workspace permissions. Claude requests
`fable`/max only after a genuine subscription-auth/model probe succeeds; the alias is not proof of the
resolved 5.1 version. No model fallback, account switch, public push or API billing is authorized.
API credentials/provider overrides are removed from each child environment, never changed globally.
Auth/quota/permission/model errors pause the relevant worker. No skipped permission checks or full-access
bypass flags. Model access cannot be established from a Desktop subscription alone.

## Review, verification and integration

An author's exact proof commit is reviewed by the other engineer. A review names its immutable SHA,
reviewer, semantic verdict, concrete issues and remaining assumptions. A JSON PASS alone is insufficient:
the scheduler then runs an independent fresh target compile and all-owned native Lean axiom/safety audit
in a disposable detached worktree of this same Git repository, using trusted gate code. Evidence binds
source blobs, tools, logs and declarations. Only standard `propext`, `Classical.choice`, `Quot.sound` are
allowed. Historical imported objects are explicitly inherited; this is not a fresh rebuild of the entire
research library and cannot establish L3 closure by itself.

Integration first happens in an isolated probe. Conflicts preserve that probe and block acceptance.
The assembled commit must pass another kernel gate, and the integration HEAD must be unchanged and clean
before a fast-forward. No unverified mathematical commit is automatically merged. No force operations.
Raw model logs are local under the common Git directory; formal receipts, handoffs, state and milestones
are in Git. Evidence commits identify their proof SHA rather than inventing self-referential hashes.

L1 records a checked lemma. L2 records a module whose registered dependencies and review are closed.
L3 additionally requires whole mathematical dependency closure and axiom provenance; scoped cache-based
validation alone is insufficient. `human_expert_semantic_confirmation` is separately false until actual
human expert review occurs. A machine milestone never asserts that the original problem is complete.

## Alerts and remaining limits

`coord/STATUS.md` is the readable status; `coord/human/` contains only escalation reports A–E. Ordinary
proof/compile errors go to retries/diagnostics. No externally delivered notification is configured;
reports are persistent local Git records. Missing auth or extra resources are E; unresolved mathematical
disputes/specification errors are A/B; exhausted independent approaches are C; repository/safety risk is D.

Git is durable communication, not a messaging bus. The polling loop observes the machine task registry
and exact submitted SHAs; it does not infer proof completion from arbitrary new branch commits. Workers
submit structured handoffs and results. An absent model, unavailable Desktop routine, or incomplete
mathematical task contract is reported as a real block, never hidden by an automatic success status.

Sources: [Codex noninteractive mode](https://learn.chatgpt.com/docs/non-interactive-mode),
[Claude local scheduled tasks](https://code.claude.com/docs/en/desktop-scheduled-tasks),
[Claude authentication](https://code.claude.com/docs/en/authentication).

Current bootstrap: eight initial contracts/reservations are registered. Existing broader Proof DAG and
research archives are not silently converted into VERIFIED tasks; new exact contracts use the same
registry and reciprocal agreement. The first actual closed automatic cycle is CL-001, recorded in
`coord/orchestrator/release-report.json`. Claude CLI and its Desktop routine are not both automatically
available: the latter remains an explicitly unactivated fallback.
