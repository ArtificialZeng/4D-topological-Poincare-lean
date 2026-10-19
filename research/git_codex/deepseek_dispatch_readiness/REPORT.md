# DeepSeek bounded dispatch readiness — read-only check

The installed CLI **supports a new independent bounded headless task**. No task was started and no model/auth/quota probe was made.

- Executable: `/Users/zeng/.cache/dsh-npm/_npx/1e7f6d9597241db0/node_modules/.bin/dsh` (not on this shell's PATH).
- Actual `--version`: **0.2.0-rc.2**, exit 0.
- Actual launcher and `--profile headless --help`: exit 0. Headless explicitly says “Answer one task and exit”; `--json` emits events, `-` reads a task from stdin, and `--session-id` is the explicit existing-session option. For a new task, omit that option. No config dump, initialization, plugin install, auth command or model call was used.

## Existing workers and files

All recorded DS-002 / DS-003 bounded runs have finished. Their recorded runner/child PIDs do not exist, and neither `deepseek-2.lock` nor `deepseek-3.lock` has an open holder (`lsof` empty, exit 1). DS-004 and the readonly probe are likewise finished. A terminal `STOPPED_OR_FAILED` or step-limit status is runtime information, not a judgment of the mathematics; the runner never marks a proof accepted.

One separate old **web service remains alive**, node PID28412, parent npm `... dsh web`, cwd the preserved `research/build435stable`. It is not one of the recorded DS002/003 bounded workers. Its private conversation/goal was not read, it was not stopped, and its existence does not establish whether Desktop is currently idle.

Current worktree snapshots:

| Worktree | Branch | HEAD | Local status |
|---|---|---|---|
| `deepseek` | `agent/deepseek` | `9785dc6d249f83c18d8c0b67ab7ebaa1719b4a51` | clean |
| `deepseek-2` | `agent/deepseek-2` | `d59e17c53cce7521ea9a9ab552d202ba9cef8b0a` | 12 untracked historical evidence files |
| `deepseek-3` | `agent/deepseek-3` | `d99ba29804a72b0e448f80fd6783ca6761a48986` | 16 untracked historical evidence/WIP files |

All local files were retained. Status used `git --no-optional-locks` to avoid index refresh writes. No cleanup, reset, checkout or repository change occurred.

## Safe next dispatch

The shortest existing route is the checked-in `tools/dsh_bounded_worker.py`: register a **new task contract/lease**, prefer a **fresh isolated worktree/branch and new writable scope**, and choose a unique runtime directory under the existing `.git/proof-orchestrator/dsh-workers/` parent. Keep the same parent so the per-resolved-worktree-name nonblocking flock is shared. That lock protects participating CLI wrappers, not an unrelated Desktop writer, so confirm the lease before reuse of an existing tree. Do not repurpose or clean the dirty `-2/-3` trees merely because their CLI processes ended.

The wrapper invokes headless without an existing-session ID, using only a per-invocation overlay, the existing DeepSeek route, at most 20 minutes/40 steps, and bounded request/output budgets. It disables goal/subagent/plugin-manager tools and automatic retry. A smaller bounded task (for example 10 minutes/25 steps) can be selected without touching the old Desktop goal or its 256 ceiling. Do not redispatch the transferred DS009/CX009/CX010 proof as if unfinished; the next finite-center obligation must be a new exact consumer with current accepted dependencies and acceptance test.

This is a capability/readiness conclusion, **not authorization to launch from this audit or a claim of free/available quota**. Authentication, model availability and billing were not probed; no account, provider, payment, global setting, permission or old-session change is part of the plan. The usual real Lean gate and independent review remain required for any resulting proof.

`evidence.json` contains exact program hashes, selected worker status fields, worktree snapshots and the no-holder observation. No private reasoning, credential contents or event transcripts were read.
