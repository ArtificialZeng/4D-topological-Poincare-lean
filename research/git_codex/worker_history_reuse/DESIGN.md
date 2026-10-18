# ORCH-WORKER-REUSE: narrow history-preserving lifecycle

Read-only diagnosis: auto/codex was observed clean at ec17ccef8b0d35f5f7f679adcf53b0affdea82fb.
Its two commits not ancestral to observed integration9cef22e26bf60aee8f3902994f7486f5da67cea5
are the accepted PRE-CX001-BUNDLE proof3edd81c1 and its later handoff ec17ccef.
The 28 worker-origin proof/evidence entries were identical to integration
after its separately gated scoped merge. The only worker-added
path absent from integration is coord/handoffs/PRE-CX001-BUNDLE/submission.json.
The integration task is MERGED and both its sealed acceptance and dependency
readiness actually rechecked True. Jobs were empty in that initial read-only
snapshot; root subsequently reported active jobs in other Codex slots. Reuse
checks only this exact slot/cwd and its lifetime lock, not the whole agent. No real merge,
merge-tree/write-tree, checkout, branch move or state write was run.

The complete tip-to-tip diff also includes integration-only later journal/docs;
those are not worker contributions and must be brought in normally. Comparing
that diff wholesale is therefore the wrong reuse predicate.

Proposed execution policy (only after peer acceptance/deployment): for a clean,
idle, exact configured auto/* worktree in the same repository, for a NEW proof
whose base is the current integration HEAD, use native merge-tree to preview
the complete merge. Reject conflicts without touching its index/worktree.
Require the prospective tree to equal the current integration tree except
ADDED literal coord/handoffs/<accepted-task>/submission.json files. Each such
file must be a regular nonexecutable file, be literally retained from the
worker tip, fit the accepted task's original scope and contain machine-readable
task_id/owner/candidate_sha/base_sha/outcome=SUBMITTED matching a genuinely
sealed MERGED same-owner task. Its accepted proof candidate must be ancestral
to the worker tip; its accepted assembled integration SHA must be ancestral
to the current integration. No author status label may substitute for the
existing sealed acceptance and real dependency checks.

There is no allowance for unmatched Lean/code, arbitrary coord files, deleted
paths, modified handoffs, Markdown guessing, or merely VERIFIED/unmerged
results. An exactly integration-equal prospective tree is also harmless: all
current content is already the trusted integration tree. Unmerged historical
commits are preserved rather than falsely classified as fresh mathematics.

Recheck branch/repository/heads/cleanliness and idle jobs before mutation, hold
the same per-slot file lock as the worker runner, disable Git hooks/signing and
interactive configuration, and merge the pinned integration commit normally.
Verify BOTH old heads remain ancestors, the actual tree equals the preview and
the worktree remains clean. Never reset/clean/force/abort to hide a problem;
if an unexpected merge problem occurs, retain it and fail for diagnosis. Log
an administrative history-reconciliation event, not a mathematical milestone.

Implementation/tests write only Codex core.py, NEW test_worker_reuse.py and
this directory. Actual automatic worktrees, refs, Git objects and task state
remain untouched during development; all mutating tests use disposable repos.

Implemented safety refinements: task registry key must equal its sealed task ID;
recheck durable pause and pinned heads immediately after the physical write-path
scan; inspect prospective write leaves/parents to preserve ignored material.
The native Git --no-overwrite-ignore flag alone failed in an isolated fixture,
so it is not relied upon as the preservation guard. Unrelated ignored caches
are preserved and do not prevent reuse. The prior failure and diagnosis logs
remain evidence, followed by passing regression tests.

Separate authorized prompt hygiene: ask workers to select minimal state fields
and bound artifacts rather than dump the whole task registry/kernel receipt.
No model, permissions, backend or billing configuration changes are included.
