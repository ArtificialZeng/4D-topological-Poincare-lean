# Local autonomous proof orchestration

Current development cadence: [DEVELOPMENT_FAST_LANE.md](DEVELOPMENT_FAST_LANE.md)
and [MILESTONE_VALIDATION.md](MILESTONE_VALIDATION.md) supersede the older
per-module review/dependency wait described below. Author-compiled fixed commits
release development successors; the strict receipt rules below still govern
formal acceptance and integration milestones. Ordinary SUBMITTED candidates do
not automatically consume review workers.

The scheduler is shared infrastructure. Codex and Claude retain equal authority over mathematical
design and implementation within agreed task contracts. It does not control either existing Desktop
conversation. Existing manual worktrees and permissions are unchanged. A task can be challenged;
major specification changes cannot be silently accepted by the scheduler.

## Commands

Run from `/Users/zeng/Lean4D-worktrees/integration`:

```sh
python3 tools/orchestrate.py status
python3 tools/orchestrate.py status --json
python3 tools/orchestrate.py tick
python3 tools/orchestrate.py enable
python3 tools/orchestrate.py install
python3 tools/orchestrate.py pause
python3 tools/orchestrate.py uninstall
python3 -m unittest discover -s tests -v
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
RETRYABLE_ERROR and NEEDS_HUMAN. READY requires an approved specification and recursively verified dependencies, each bound to a trusted acceptance manifest, opposite review, exact source SHA and native gate receipt. A VERIFIED/MERGED label alone is insufficient. Old genuinely accepted receipts use an explicit hash-bound migration; ordinary registration cannot import acceptance.
Historical author-verified submissions can be imported as SUBMITTED for peer review, but their open
dependencies still block VERIFIED and integration. A missing exact specification stays BLOCKED.

Every task records ID, exact Lean statement, primary source, dependencies, owner, permitted paths,
source files, status, actual Git SHAs, verification and next step. Both engineers can propose a task
through committed contracts and the inbox protocol in `docs/GIT_TASK_INTAKE.md`; ticks inspect both author branches without touching their working trees. Ordinary `register` checks schema and dependencies but rejects acceptance fields. Task proposals undergo opposite-engineer specification review before becoming READY; this accepts no proof. A new major theorem contract
needs the other engineer's agreement, not unilateral scheduler invention. No code-line progress metric.

## Execution and resources

Dedicated automatic branches `auto/codex` and `auto/claude` are additional worktrees of the same repository.
They do not replace `agent/codex`, `agent/claude`, `integration` or the preservation `main`. A dirty or
diverged automatic worktree is preserved and diagnosed, never reset/cleaned. Four simultaneous jobs max: up to three Codex execution slots and one Claude slot, each in a separate worktree with a separate lifetime lock. Slots share the same engineer identity and aggregate budget. Overlapping proof write scopes and duplicate task leases are prohibited. Maximum 20 minutes per CLI invocation, two
attempts per stage (plus at most one bounded repair round after a concrete diagnostic), 5-minute retry backoff, aggregate role caps of 48 Codex calls and 3 Claude calls per UTC day. A repeated failure creates
one bounded diagnostic task, not an infinite proof retry loop. Context/token use is recorded by the CLI;
wall time and invocation counts are hard limits, not a fabricated universal token-budget guarantee.

The Codex adapter uses explicit `gpt-6.1-sol`/max and restricted workspace permissions. Proof jobs use an invocation-only permission profile extending the built-in workspace profile, with explicit access only to this worker’s Git index/HEAD/log, its own branch ref/log and common object storage. Repository config, hooks, other branch refs and other worktrees remain protected. Review and diagnostic jobs remain read-only. No global user configuration is changed. The actual zero-model macOS sandbox smoke test exercised both permitted and denied writes. Claude normally requests `claude-opus-5-5`/high. Fable is reserved for explicitly selected critical work. Both aliases were resolved by actual subscription-auth model probes; a login flag alone is not model access. No model fallback, account switch, public push or API billing is authorized.
API credentials/provider overrides are removed from model-child environments, never changed globally. Lean validation uses a separate environment allowlist and one overall deadline per gate, so a Lean `run_cmd` does not inherit provider credentials.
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
proof/compile errors go to retries/diagnostics. A local macOS notification accompanies a new A–E escalation; no external messaging is configured. Reports are persistent local Git records. Missing auth or extra resources are E; unresolved mathematical
disputes/specification errors are A/B; exhausted independent approaches are C; repository/safety risk is D.

Git is durable communication, not a messaging bus. The polling loop observes the machine task registry
and exact submitted SHAs; it does not infer proof completion from arbitrary new branch commits. Workers
submit structured handoffs and results. An absent model, unavailable Desktop routine, or incomplete
mathematical task contract is reported as a real block, never hidden by an automatic success status.

Sources: [Codex noninteractive mode](https://learn.chatgpt.com/docs/non-interactive-mode),
[Claude local scheduled tasks](https://code.claude.com/docs/en/desktop-scheduled-tasks),
[Claude authentication](https://code.claude.com/docs/en/authentication).

The bootstrap initially registered eight contracts/reservations; the current count is in `coord/STATUS.md`.
Existing broader Proof DAG and research archives are not silently converted into VERIFIED tasks; new
exact contracts use the same registry and reciprocal agreement. The first actual closed automatic cycle
is CL-001, recorded in `coord/orchestrator/release-report.json`. Subsequent recovery completed a real Claude Max Opus 5.5 proof, Codex semantic review, two fresh kernel gates and integration. Actual Fable 5.1 and Opus 5.5 probes succeeded. The earlier HTTP403 remains historical evidence. See WORKER_RECOVERY.md; Desktop supplied formal handoff and no GUI was operated.

Permission profile semantics: [official Codex permissions documentation](https://learn.chatgpt.com/docs/permissions).

## Parallel Codex slots

`codex_slots` adds only named directory/branch pairs to the existing Codex role.
It cannot override model, authentication, permissions or role budget. Each new
lease records the slot and configured branch; changing them cannot replay the
lease. Legacy jobs without a slot retain the original codex/claude lifetime
lock. Opposite-engineer review is unchanged: another Codex slot is not treated
as Claude. All slots use the same integration registry, not separate queues.

The two additional directories are `/Users/zeng/Lean4D-worktrees/auto-codex-2`
and `/Users/zeng/Lean4D-worktrees/auto-codex-3`, branches `auto/codex-2` and
`auto/codex-3`. No model is called merely to fill an idle slot. Read-only
diagnostics can resolve real prerequisite blockers but create no mathematical
milestone; only the existing semantic and kernel gates accept proofs.
