# LEAD-001: compiled raw target; mandatory freeze commit blocked

`NativePBallMiddleTarget.lean` defines the exact raw target
`NativePBallMiddleTargets.nativePClosedBallReachMiddleTarget` on the original
capped W. Its only inputs are the assigned original D/F/hg/hp/hq/ε/hε/hchart/hlt,
C/K/NativeGood, and an arbitrary Flow Φ whose curves integrate the actual field.
It uses the existing literal `NativePFirstAxialEntryTargets.pClosedBall C`.
Radius, cutoff, exit, entry, and stay certificates are not raw inputs. The
conclusion includes actual middle carrier and closed height-strip membership,
exact lo₂ height, and the entire preceding closed time interval in the original
closed p-ball.

Official Lean 4.35.0 compiled Target001 with exit 0. The generated receipt is
`build/NativePBallMiddleTarget-001.json`; its source, preserved source snapshot,
environment, log, and local object SHA256 bindings were checked against the
actual files. `TARGET_FREEZE.json` records the target source SHA256.

The next mandatory operation, staging this new scope for the standalone
`spec(LEAD-001)` checkpoint, failed because the execution sandbox denied Git
creation of the shared worktree's `index.lock`. An explicit Git metadata path
failed identically. `build/GIT_FREEZE_BLOCKER.txt` preserves both observed
attempts. No commit was created and no staged files were changed. The active
approval policy is `never`; no escalation or alternate write mechanism was
attempted.

TASK.md requires committing the compiled raw target before writing Main. Main
has therefore not been started, and the all-owned Target+Main gate has not run.
There is no proof claim or Main/Gate success receipt. Target and Main commit
SHAs are null. Once ordinary Git metadata writes are available, the next action
is the standalone target commit, followed by the assigned same-radius proof
and gate.

The existing first-entry producer selects its one radius from the existing
inner-angular WithControls producer and returns the cutoff controls and all
prior closed-ball stay segments. The existing union identity and annulus-to-
middle terminal provide the remaining inputs for the assigned proof. These
dependencies were read only; no old scope, integration coordination file,
other worktree, or synced source was changed. No model was dispatched and
nothing was pushed.

Scope is only whole closed p-ball to middle. This checkpoint proves no q-side,
cancellation, product, DET, or original Freedman theorem result. Independent
semantic review remains pending.
