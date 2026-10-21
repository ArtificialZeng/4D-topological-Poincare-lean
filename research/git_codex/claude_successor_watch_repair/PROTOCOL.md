# Check the designated successor before waiting

Proposed integration point only. No service or runtime change is installed.

After the existing author completes a real handoff, use the coordinator's exact designated successor ID and full packet SHA to query the **existing shared Engine state**. They are selection constraints, not a separate task registry. The helper never discovers a successor from arbitrary historical READY rows. A missing designation means no automatic selection.

1. Read the exact task from `coord/orchestrator/state.json` **before recording a Git watcher baseline**. Check the current `packet_sha`, approved contract, allowed paths and full frozen input SHAs. Do not infer readiness from a new commit, a directory, a human status table, time since a commit or the previous handoff's prose.
2. If the designated task is CLAIMED/IN_PROGRESS, continue its existing writer. If an active task/lease/job occupies its scope, obligation or execution worktree/slot, preserve that writer. A SUBMITTED predecessor awaiting review does not reserve the engineer.
3. If the exact task is already READY, take the existing authorized claim/ACK route immediately. Revalidate the same ID, packet, dependency versions and exclusivity under the existing Engine lock before any claim. Use the existing author-build/dependency resolver and existing claim state; do not introduce another lock, lease database, status or acceptance rule. READY alone is not a receipt for compiled dependencies.
4. If no designated ready task exists, record the existing watcher's Git baseline and **repeat the state check after baselining, before sleeping**. On any Git notification, re-read state. Also re-read state on the existing bounded 60-second timeout; a Git event is only a wake-up hint. This covers a state update published after its final Git event and closes the prequeued-before-baseline gap.
5. Never reset the baseline and wait again without another shared-state check. Never mark a packet active until the existing author actually ACKs and begins its scoped work. Stop the waiting loop as soon as that author is active.

Minimal ordering, using the current watch transport rather than a new daemon:

```text
after actual handoff:
    check designated task in shared Engine state
    if READY: existing exact claim/ACK; revalidate under existing lock; stop waiting
    if CLAIMED/IN_PROGRESS: preserve/continue existing writer; stop waiting
    baseline = existing Git notification baseline
    check the same designated task in shared Engine state again
    if still unavailable: wait for existing Git event OR bounded timeout
    repeat shared-state check
```

`exact_successor_check.py` is an optional read-only advisory probe for steps 1 and 4. Its `READY_RECHECK_EXISTING_CLAIM` result is not a claim or a complete readiness certificate. The existing fast-lane resolver still owns author-build validation, recursive dependency holds, configured worker availability, pause/quota policy and the final atomic lease. Short hashes are rejected; frozen source identities are returned unchanged. The helper never invokes Engine, Git, a model, a worker or a state-changing tool.

## Existing API boundaries

`fast_lane.claim_next` already checks READY when invoked; it does not need a new queue or notification service. It also rejects overlapping jobs/leases and pins direct development dependencies. However, its current signature has no exact-task/packet selector and iterates the task pool. Do not call it unfiltered and assume it claimed the coordinator-designated successor. An existing configured pull transport could use a minimal exact-ID/packet filter inside the existing locked selection loop; that is an optional integration change, not implemented here.

The actual original Claude worktree is `/Users/zeng/Lean4D-worktrees/claude`, while the automatic Claude slot in the inspected config names `/Users/zeng/Lean4D-worktrees/auto-claude`. This proposal does not convert the existing manual author into an automatic slot or start another CLI. For the current author, keep the already used exact packet → actual ACK → scoped source/compiler activity route. The next original-session prompt can simply include the pre-wait state-check ordering above.

No helper result claims a new task has run, dependencies have passed formal acceptance, or the original mathematics has advanced.
