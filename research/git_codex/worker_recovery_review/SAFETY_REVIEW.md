# Claude CLI recovery: bounded safety review

2026-10-18. Reviewed the Codex worktree's current recovery changes in
`tools/proof_orchestrator/{core,workers}.py`, `tools/orchestrate.py` and
`tests/test_workers.py`. Also read the narrowly relevant new tool-free probe and three recovery
tests. No software/proof/configuration file, Git ref, auth state, Claude session or launchd job was
modified. No model or authentication command was invoked. The earlier worker adapter was written
by this reviewer; this is review of root's current recovery changes, not an independent certification
of every line of the original adapter.

**Current disposition: no blocking defect found for the proposed isolated `RECOVERY-PULLBACK`
recovery with the current explicit configuration.** This does not authorize starting the scheduler,
claim CL-003/004/005, certify a mathematical proof, or certify full autonomous dual-agent operation.
Root owns deployment and the real model probes; this reviewer did not repeat those probes.

## Environment and permissions

- `worker_environment` is now used by `capability_probe`, by the actual `run_job → run_bounded`
  path, and by the dedicated tools-empty model probe. Per-worker environment overrides therefore
  reach the actual worker, including launchd without a login-shell proxy environment.
- The actual process runner sanitizes again. API-key/auth-token/provider variables are removed,
  including the configured extras. Neither process path writes account settings. Explicit HTTP and
  HTTPS loopback proxies are mirrored into lowercase variants, with ALL_PROXY cleared. The new
  recovery test checks the actual `run_job` argument rather than only the helper in isolation.
- Actual Claude workers and the tool-free model probe use explicit fable/max, `--safe-mode`,
  `--permission-mode dontAsk`, `--no-session-persistence`, no Chrome and strict empty MCP config.
  There is no new bypass-permissions/full-access flag. The tools-enabled worker retains granular
  tool allow rules; the probe has no tools. These are new CLI invocation settings, not a change to
  the existing Desktop session, its permissions or its working tree.
- Safe mode is **not** full permission access or an OS sandbox. The installed native CLI's primary
  help text describes disabling customizations, but explicitly preserves normal authentication,
  permissions and admin-managed policy settings. Consequently safe mode alone should not be
  documented as an unconditional ban on every possible future credential helper/provider. The
  current safety argument also uses stripped provider environment, subscription auth checking,
  rejection of a reported API-key source, and root's separately recorded firstParty model probe.
  Only helper-presence booleans were checked in current user/project configuration; no helper was
  configured at those inspected paths and no credential value is reproduced in this report.

## Reservation and lease checks

The original reviewed diff had one concrete issue: `overlaps` did not normalize a supported trailing
`/**` scope. An AWAITING_HANDOFF reservation of `research/git_claude/protected/**` allowed a new
task scoped to `research/git_claude/protected/New.lean`. A pure in-memory reproduction returned True.
Root corrected normalization while this review was active. The same reproduction now returns False.
The issue is **resolved in the hashes below**, not waived.

The current recovery allowlist restricts dispatch to `RECOVERY-PULLBACK`. `task_dispatch_allowed`
is called in both tick and the actual launch path, and in the external claim path. Active external
reservations exclude both their task IDs and overlapping paths, independently of an alternative
task ID. Desktop auto claims are disabled in current configuration. No expiry silently turns a
reservation into a proof or permits an already recorded handoff to be fabricated.

`run_job` additionally requires a live matching journal lease and job descriptor, the CLI transport,
an unexpired deadline, matching configured worktree/output paths and no completed result. It refuses
Desktop-pull and expired/completed-job replays before calling the capability probe. The new tests
verify those no-probe outcomes. An unchanged ID label alone is not a new claim. Existing lifetime
worker locking and exclusive creation of stdout/stderr logs remain in place.

The literal lease precheck currently occurs before acquiring the worker lifetime lock. Rechecking
inside the lock would strengthen atomicity against an independently delayed duplicate invocation.
This is not evidence of a duplicate model call: for a previously executed run, `run_bounded`'s `xb`
logs already reject replay rather than overwrite them. No concurrent replay was attempted here.

## Failures and bounded execution

- Billing/extra-usage failures have a distinct `billing_required` classification. Together with
  authentication, quota, model and permission failures, `complete_jobs` pauses the affected worker.
  Actual synthetic completion-handler checks produced PAUSED for billing_required,
  authentication_required and quota_exhausted even when the synthetic exit code was zero. None
  generated a proof acceptance. Task retry state is separate from worker availability; PAUSED
  prevents dispatch while the task waits for a legitimate recovery.
- A successful recovered transport turn is not failed solely for an earlier transient error. Final
  structured failure or nonzero CLI exit remains failure. An ordinary successful proof text that
  mentions quota is not classified as a billing error. There is no model/provider fallback or
  automatic purchase/extra-usage activation.
- CLI output remains capped/drained, written exclusively and flushed; process-group timeouts remain
  bounded. These controls were tested locally, not by requesting another model response.

## Nonblocking configuration observations

1. `capability_probe` has the same cleaned environment but does not pass the worker's `--safe-mode`
   flag to `auth status`. Future user-helper configuration can therefore affect the status probe
   differently from the actual worker. It fails closed if an API source is reported; this is not a
   current bypass, and root's real foreground/background probes already passed. Aligning the local
   status mode/cwd would reduce future false recovery failures.
2. The explicit-proxy checker is a string-prefix check, not a URL parser, and retains inherited
   NO_PROXY/no_proxy. Thus its reusable API does not prove every arbitrary configured URL is
   loopback or every destination is forced through the proxy. Current inspected settings use the
   intended literal loopback URLs. If this helper is later treated as a security boundary for
   untrusted config, validate the parsed hostname/port and explicitly define no-proxy policy.
3. CLI allowlists are not OS isolation of every possible command. Task allocation and subsequent
   immutable scope/kernel gates remain separate requirements. This recovery does not add broad
   Bash permission or modify the other engineer's rights.

These observations do not block the current single allowlisted task under the stated configuration.

## Tests actually run

All use temporary local files/mocked runners or Python subprocesses; no LLM/auth/network invocation:

- `tests/test_workers.py`: **17 PASS**.
- `tests/test_worker_recovery.py`: **3 PASS**, after the final lease-check addition.
- `tools/proof_orchestrator/tests/test_scheduler.py`: **11 PASS**, rerun after the scope fix.
- Pure in-memory checks: repaired `/**` reservation blocks its child; billing/auth/quota classifications
  pause the worker and cannot accept a proof.

This is 31 distinct unit tests, not a claim to have rerun root's reported complete 118-test suite.
Bytecode writing was disabled. No proof source or target cache was built.

## Reviewed source snapshot SHA256

Paths are relative to `/Users/zeng/Lean4D-worktrees/codex`.

| File | SHA256 |
|---|---|
| tools/proof_orchestrator/core.py | 60b05042fbcfc1a0fec82aae9fe7bd71076088874e1cbbc79fb5b2a11b80175e |
| tools/proof_orchestrator/workers.py | 69b8cc15ae073649436034ae5e1883ca5f3efbb8ca31d6754058ed7c3a215a36 |
| tools/orchestrate.py | 1e33168327e8fa26660bf28463a88aab47fb6241b310985e3d51d4f795566f2f |
| tests/test_workers.py | e9c2d1dde15a5ee9471e27667cd6dbe8114944ac13ade38ce9950c701d1d56b9 |
| tests/test_worker_recovery.py | aba42ea43376fe0f6a92d9cffbaa0c9c7d18d2a36ae122b996f5074b6765007a |
| tools/probe_claude_worker.py | e351d0edf1739c144c0d5c9d10b028a9441b64cccd5e8e467528d743ecdf2fa5 |
| tools/proof_orchestrator/tests/test_scheduler.py | 448800b7e4c888add8ca7bff3e73f0610f821be70f41b0eddcf5b9725160b91e |

Installed native Claude Code primary text was inspected statically, not executed: version 2.1.302,
binary SHA256 `5262ce9de86243fed0d21edc39b271555d56780d0112e2b194439fe1c6662d37`.
Any later configuration/source change requires checking that it stays within this bounded conclusion.

## Review freeze and later runtime scope

This report is frozen against the exact source hashes above. The tested recovery configuration and
model probe at the review snapshot used fable. Root subsequently reported an explicit two-model
allowlist and a new Opus 5.5 `RECOVERY-PULLBACK` invocation; that later source/configuration/runtime
change is not silently included in these unit-test or source-review receipts. This reviewer did not
start or inspect a model response. Runtime deployment, a successful CLI response, and this software
safety review are not mathematical proof validation or acceptance. No further report edits or
software changes are made by this reviewer after this freeze.
