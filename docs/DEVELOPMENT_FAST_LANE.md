# Development without routine review waits

This implements the user's 2026-10-19 instruction. A successful author build is a usable development candidate. It is not a final semantic or kernel/axiom acceptance receipt. The same rule applies to all three engineers.

## Two independent tracks

Development: scoped task → actual Lean build → immutable commit and small build record → next nonconflicting task. Downstream work pins the exact source commits it used, including pending candidates.

Acceptance: substantive assembled theorem/module milestone → one independent semantic review and necessary combined Lean/terminal axiom check → accepted integration milestone. A concrete correctness concern can trigger earlier review. Formal VERIFIED/MERGED statuses are never invented to release a developer.

One task waiting for review does not reserve an entire engineer or an execution slot. Keep the next one or two precise consumer tasks prepared. Do not assign extra wrappers merely to fill the queue. Fix task specifications and avoid duplicate producers before increasing the number of workers.

## Shared queue

### Five-minute supervision and continuous module goals (2026-10-19)

The existing `deepseek` heartbeat is ACTIVE every five minutes. This is a
recovery cadence, not a requirement to interrupt an active proof every five
minutes. At each check persist the actual HEAD, current scoped task, latest
source/build/handoff activity, and next action in `coord/monitoring/deepseek.json`.
No new commit alone is not evidence of inactivity. After two observations with
no source, compiler, session or handoff activity, diagnose the actual wait and
resume a ready nonconflicting task. Three unchanged failed attempts call for
specific guidance or transfer, preserving the author's drafts and credit.

Assign a bounded module goal with two or three explicit checkpoints where the
interfaces are already known. A successful checkpoint may immediately consume
its fixed-SHA predecessor and continue the next authorized checkpoint. Keep one
or two real consumer tasks ready; never stop an author merely for routine review.
A goal must name the exact final theorem, dependency SHAs, writable scope and
build command. It must not substitute a broad aspiration for a missing contract.
Record any goal UI change, actual delivery/ACK and source activity separately;
do not report a Git packet as an active task. No overlapping worker, unrestricted
permission change, installation, account switch or paid fallback is authorized.

`tools/proof_queue.py` uses the existing `coord/orchestrator/state.json`, existing Engine lock and normal Git persistence. No second task database exists. It provides `status`, `submit`, `claim-next`, `release`, `quarantine` and `request-milestone-review`. Run it with integration's `coord/orchestrator/config.json`; each writing engineer retains their own worktree.

An author build records the full candidate/base SHA, scoped source hashes, actual command, exit code and small log, plus exact task dependency commits. No repeated reference-library hash census is needed. Historical compiled baselines may list `build.inherited_commits`; an empty task-dependency list for such a baseline does NOT mean the Lean source has no imports or deep dependencies.

Example pull transport (no model call or GUI operation):

```sh
python3 tools/proof_queue.py claim-next --agent deepseek --slot deepseek-4
python3 tools/proof_queue.py submit --task TASK-ID --evidence /absolute/author-build.json
python3 tools/proof_queue.py status
```

Claims reserve exact task, scope, worktree and slot. A valid submitted candidate releases that claim, retaining review-pending status. Old Desktop write reservations remain until a real handoff; no CLI takes over their active files. The normal automatic scheduler also respects these pull slots.

## Correction without destroying work

If a milestone finds a defect, `quarantine` names the exact task and commit plus the concrete reason. Its recorded transitive consumers and inherited-snapshot consumers become unavailable; unrelated candidates continue. Running dependent work is marked so it can preserve its partial results. Repair is a new commit and new build record. Old commits, logs, rejected attempts and unaffected branches remain. No automatic reset, force push, clean or historical rewrite is used.

## Bottlenecks found and corrected

- The old readiness function was also used for development, requiring complete reviewed acceptance manifests before a successor could start.
- Every SUBMITTED task automatically consumed an opposite-model review slot, even after the written policy had changed.
- Automatic worktree reuse required old candidates to be integrated; new proof work now retains its own branch history and unrelated evidence without merging over them. Dirty target files remain protected.
- Shared DS012 next-step wording still required another independent review, and DS010 retained a stale review instruction despite being merged.
- DS012's proposed new split-ball route duplicated the available original whole-hole consumer. The exact stronger producer is now linked in the handoff.
- The bounded DeepSeek sandbox could not write common Git metadata; its host may administratively commit only a declared, checked scope after the worker finishes. This needs no permission broadening or Desktop control.

## Scion compatibility assessment

The inspected upstream README describes per-agent harnesses, Git worktrees, messaging, a local hub and container runtimes (Docker, Podman or Apple Container). It is a pre-1.0 project. These are useful execution facilities; our mathematical task DAG, candidate/acceptance distinction, Lean environment and milestone checks would still need integration.

Local preflight found no `scion`, `docker`, `podman`, `container` or `go` executable in the usual executable locations, and no `/Applications/Docker.app`. No Scion agent was launched. In particular, the current Darwin Lean objects have not been tested inside a Scion container. The immediate decision is to repair the existing proven CLI/worktree path, not migrate active proof writers or import credentials into another runtime. A future isolated pilot can compare time-to-first-Lean-build and successful handoff before any migration.

Sources inspected: <https://github.com/GoogleCloudPlatform/scion> and <https://raw.githubusercontent.com/GoogleCloudPlatform/scion/main/go.mod>. No speedup percentage or Scion end-to-end success is claimed.

## DeepSeek coordination cost policy — 2026-10-19

Retain DeepSeek for bounded real consumers that discharge a named missing input.
Its DS065/DS066 results are used in the integrated arbitrary-universe smoothing
assembly; DS070 supplies the actual compact-collapse and level-collapse proper
quotient interface. These are attributable mathematical contributions, not a
claim that DeepSeek has solved the remaining Casson/DET/product conclusions.
Do not infer net token savings from UI token totals, line counts or compilation
speed: no comparable cost baseline has been measured. Preserve the recorded
DS069/Claude nullity overlap as a coordinator-caused duplication, count that
mathematical node once, and check semantic claims before dispatch.

Keep the user's five-minute recovery cadence. Prefer Git/runtime observations;
use native UI for actual task delivery or a diagnosed execution/permission wait,
not repeated routine stimulation of an active author. Give two or three exact
checkpoints per module when independent prerequisites are already supplied.
Reuse author evidence; do not impose ordinary repeated reviews. Difficult
route-setting, unstable specifications and three guided failed attempts move to
Codex or selected Claude work, retaining DeepSeek drafts and credit. A missing
precise consumer calls for coordinator specification work, not an unrelated
busy-work proof or a larger vague goal.
