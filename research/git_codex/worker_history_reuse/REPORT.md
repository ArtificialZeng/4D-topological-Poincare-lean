# ORCH-WORKER-REUSE — author verification

Status: AUTHOR FINAL PASS — targeted 22 tests and whole-suite 145 tests passed.
Exact commands/results are recorded in verification.json. Independent peer
acceptance and deployment remain separate. This batch has not operated any real
automatic worktree, Git ref, scheduler state/configuration, or model.

The change is limited to core.py (102 added / 3 removed lines against the bound
baseline), new test_worker_reuse.py, and this evidence directory. It does not
change the frozen alias validator, mathematics, model/backend/permissions, or
legacy fast-forward/review behavior.

## Exact reuse contract

Only a NEW proof on the pinned current integration HEAD may reuse a clean idle
configured auto/* branch in the same repository. While holding its per-slot
lifetime lock, native merge-tree must produce a conflict-free preview whose tree
is identical to integration except literal new nonexecutable regular files at
coord/handoffs/<task>/submission.json. Every retained file is scoped, bounded,
JSON-bound to the same registry ID/owner/candidate/base, and backed by the
existing sealed MERGED acceptance plus genuine dependency readiness. Candidate
and accepted integration ancestry are checked. No task label, arbitrary coord
file, Lean/code difference, or author-supplied PASS can authorize reuse.

The ordinary merge preserves both histories. Both old heads must remain ancestors;
its tree must equal the preview, the root integration ref must remain pinned,
and the worker must be clean. Conflict/dirty/unfinished-operation/unexpected
results fail without reset, clean, force, abort, or deleting user material.
Reconciliation logs an administrative event only, never a mathematical milestone.
A worker already descending integration is still previewed, so unaccepted extra
content cannot bypass checking as "already up to date". Other execution slots
may be busy; only the exact slot/cwd and its lifetime lock block this reuse.

Durable pause, HEAD/branch/cleanliness and active-slot guards are repeated after
preview and immediately after physical path scanning before the actual merge.
The scan rejects ignored/untracked write collisions and obstructing symlinks or
parent files, while allowing unrelated ignored caches. There is no claim of an
OS-level transaction against arbitrary external processes ignoring scheduler locks.
An unexpected later merge failure preserves the resulting state for diagnosis.

## Actual diagnosis and test scope

The initial read-only real-branch diagnosis is in DESIGN.md. The worker proof
content was already identical to separately accepted integration; its later
submission handoff caused non-ancestral history. We did not reconcile that real
branch. Root later reported two active jobs in different Codex slots, which do
not block the first slot by design.

All mutating tests use disposable local Git repositories. Their synthetic sealed
receipts exercise software trust boundaries; they do not represent actual Lean
verification or mathematical acceptance. The targeted suite includes scoped
cherry-pick divergence, preserved parents/history, safe descendants and exactly
equal trees, unaccepted code/math/coord rejection, dirty and ignored work,
conflicts, lifetime locks, other slots, invalid/missing acceptance and registry-ID
binding, forged handoffs, existing candidates, wrong repository/branch, worker
and root HEAD races, and pause both after preview and during physical scanning.
Python 3.9 syntax is separately parsed. A small authorized prompt-only change
requires minimal selected JSON state fields instead of entire registry/receipt
dumps; it does not change permissions or runtime model access.

The initial ignored-file regression actually failed: native Git's
--no-overwrite-ignore did not preserve the ignored content in our fixture.
The retained diagnosis and failed logs precede the explicit physical guard and
passing regressions. An earlier test setup error attempting to add an ignored
file is also preserved. No failure is relabeled a pass. The earlier 143-test
whole-suite pass predates the final two guards; only the final full-suite log is
the final-version regression result. It also reruns the existing pinned Lean
alias fixture, which is unrelated old software coverage, not a new mathematical
result of this worker-lifecycle patch.

## Freeze

SOURCE_FREEZE.json binds the exact implementation, new tests, original core
baseline and read-only validator dependency. core.patch is the literal baseline
diff. verification.json binds actual commands/results and logs. FINAL_FREEZE.json
binds the report/evidence, excluding itself. No Git commit, deployment, live worker
reuse, model call, or scheduler activation was performed for this task.
