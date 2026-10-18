# Worker history reuse: preliminary design review

The complete DESIGN and relevant baseline scheduler/acceptance/lease paths were read. The implementation and new tests are not yet frozen; no final test gate or acceptance verdict is being issued. The reviewer previously authored parts of the baseline scheduler hardening, but is not the new reuse patch author. Only this peer directory is written.

The observed problem is a clean dedicated auto worker whose historical accepted proof commit was integrated through a separately gated scoped assembly, leaving a later exact handoff outside integration history. Ordinary tip ancestry alone correctly detects divergence but cannot distinguish harmless preserved history from unreviewed work. Comparing the complete prospective native merge tree against the pinned integration tree is the right boundary: integration-only journal/docs arrive normally, while any worker-contributed extra must be accounted for.

The final implementation must keep the new route restricted to a new proof task, a clean exact configured auto branch/worktree in the same repository, no live registered job for its slot/path and the runner's lifetime lock. A review/diagnostic, dirty same-task retry, manual branch/Desktop work or candidate resumption must not be silently converted into this new administrative route. Recheck both heads, branch/common-dir/path identity, idleness, durable pause and cleanliness while holding the per-slot lifetime lock before mutation.

A conflict-free native preview must differ from current integration only by literal ADDED nonexecutable regular `coord/handoffs/<task>/submission.json` paths retained unchanged from the worker tip. Each JSON must match the same-owner task's exact id/candidate/base/SUBMITTED outcome, be in that task's accepted scope, and be backed by its current sealed MERGED acceptance and actually ready dependency chain. The accepted candidate must be ancestral to the worker tip and its accepted assembled integration commit ancestral to the current pinned integration. Bare MERGED/VERIFIED labels, arbitrary coord paths, changed/deleted handoffs, unmatched Lean/code, symlinks and altered proof bytes must fail.

The already-descendant case requires the same preview/content guards: an up-to-date merge response is not evidence that the worker's later commits are accepted. An integration-equal prospective tree is harmless for current content, provided all old history remains preserved. The actual merge must retain both old heads as ancestors, produce exactly the preview tree and leave a clean worktree. No reset, clean, forced ref move, automatic abort or autostash may hide failure. Hooks/signing/interactive configuration should be disabled, and ignored files must not be overwritten by the new route.

The per-slot lifetime lock must protect the preview and actual mutation even after a stale scheduler record has disappeared. Persistent job state and branch/root/worker head changes between preview and merge deserve targeted race tests. Only a history-reconciliation administrative event may be recorded; accepted contracts, review/kernel/union gates, task states and mathematical milestones remain unchanged.

No initial design blocker was found. Final source-level review and actual temporary-repository fixtures will be recorded after the author freezes the patch. The current design observation about actual auto/codex/PRE-CX001-BUNDLE is inherited context, not a fresh operation or acceptance performed by this reviewer.

## Frozen revision-2 source review

The complete production diff from the frozen original baseline was read. The
current core SHA is `caedf782e201b711c62269cbac83aaec0eca615b098111900560b5fa328d790d`;
the targeted test SHA is
`73c46b5572247fa5678414d5898875be842f6a011140543273e8af4d399222f4`.
The first frozen version was rejected after the actual hidden-WIP counterexample
in FINDING_HIDDEN_TRACKED_WIP.md. That finding is fixed by this separate revision,
not erased by relabeling the original passing tests.

`_retained_worker_handoff` (core.py 425–454) requires the literal task directory
ID to equal the sealed task ID, same owner, MERGED state, exact persisted
acceptance and actual dependency readiness. Candidate and assembled integration
commits must respectively be ancestral to the worker and pinned integration
heads. Its sole permitted non-integration difference is an ADDED nonexecutable
regular `coord/handoffs/<ID>/submission.json`, byte-identical to the worker tree,
inside that accepted task's scope. The bounded JSON must bind task, owner,
candidate, base and SUBMITTED outcome. Other coord paths, source/code, changed or
deleted metadata, unmerged state labels, receipt tampering and borrowed seals
do not satisfy these checks. The existing reciprocal review, immutable kernel
receipt, dependency binding and assembled-union gate functions are unchanged.

`_reuse_worker_history` (485–535) verifies configured auto branch, exact worktree
root and common repository, and integration branch, then holds the same slot
flock as the worker runner. Persistent jobs for that slot or physical cwd block
reuse, while an unrelated Codex slot may continue. Repeated checks cover durable
pause, clean status, both pinned heads, branch and unfinished Git-operation
markers. Native `merge-tree --write-tree` is a non-worktree preview; every
prospective difference from integration passes the narrow handoff check. An
already-descendant branch must pass the same content preview, so its later
unaccepted commits are not excused by ancestry. An exactly integration-equal
preview can retain otherwise harmless history.

The new shared physical guard (456–483) checks every head-to-target changed path,
including deletions. Parents cannot be symlinks or obstructing files. Changed
tracked leaves must have regular Git blob type, physical regular-file type,
matching executable mode and raw bytes identical to HEAD. NOFOLLOW/NONBLOCK and
fstat prevent symlink traversal or blocking on nonregular leaves. No filter
normalization can hide raw differences. Missing leaves and any ignored/untracked
material at newly written paths are rejected. Unrelated ignored caches survive.
This same guard now runs before the old fast-forward branch's sanitized merge;
that branch also rechecks pause and current worker HEAD.

The normal pinned merge preserves both old histories, uses no reset, clean,
force, automatic abort or autostash, and disables hooks/signing/global Git
configuration through the existing trusted wrapper. Actual postconditions check
the preview tree, clean worktree, pinned integration/branch and both ancestors.
An unexpected native failure is retained for diagnosis. Only an administrative
reconciliation event is emitted. The original manual/dirty retry/read-only
review/current-candidate restrictions remain; the patch does not grant new proof
acceptance, model permissions or dispatch budget.

Twelve reviewer-added test methods exercised the receipt, history, pause,
literal-path and physical-preservation boundaries. Twelve nested physical cases
cover both merge routes, both hidden index flags, replacement/deletion, hidden
executable mode and missing physical leaves; all stop before native merge and
preserve actual bytes, modes, HEAD and index. The successful unrelated-cache
case also verifies no mathematical milestone appears. Two unsuccessful reviewer
entrypoint/fixture attempts are preserved separately and corrected honestly.

This is a review of the cooperative scheduler and its scoped Git mutations.
It does not claim an OS transaction against arbitrary external writers that
ignore its scheduler/lifetime locks. No actual project worktree, Git ref, task
state, service, model or mathematical source was operated by this reviewer.
