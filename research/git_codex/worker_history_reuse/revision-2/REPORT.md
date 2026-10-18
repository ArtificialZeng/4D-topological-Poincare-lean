# ORCH-WORKER-REUSE revision 2

AUTHOR FINAL PASS: 27 targeted tests and the full 150-test suite passed; exact
final runs are bound in verification.json. This revision
supersedes, rather than relabels, the original author-only PASS. Independent peer
review reproduced a real data-loss blocker in the original source: with a tracked
README modified under assume-unchanged, native merge failed but restored the HEAD
blob over the hidden manual bytes. Both replacement and deletion attempts lost
those bytes while leaving HEAD/index apparently unchanged. The original source,
freeze, passing test logs, and peer's counterexample are retained. Nothing was
deployed and no real worker Git/state/config was mutated by this author task.

## Repair

The shared _assert_worker_writes_preserved guard now applies to EVERY path in
head-to-target diff, including tracked deletion. Before inspecting the leaf it
checks every physical parent for symlink/non-directory obstruction. A tracked
path must be an ordinary HEAD blob with matching physical executable mode and
exact raw bytes. O_NOFOLLOW/O_NONBLOCK plus fstat prevents following a symlink or
blocking on a FIFO; comparison does not invoke clean/smudge filters. Missing,
nonregular, transformed, or raw-different tracked leaves fail conservatively.
New paths still reject any ignored/untracked material or dangling symlink.
Unrelated ignored caches are not scanned or touched.

Both the new non-ancestral reuse merge and the existing ancestor fast-forward
call the same guard before any native merge. Fast-forward additionally checks
durable pause/current HEAD again and uses the sanitized Git invocation. Its
normal clean success is regression-tested. Our separate pre-fix native Git
probe of the old fast-forward branch preserved WIP in all four flag/operation
cases; we do not claim data loss there. Proactive shared rejection removes the
reliance on that observed Git behavior. The documented real loss was in the
new non-ancestral merge path, from the peer's four-case probe.

All original reuse restrictions remain: exact dedicated same-repo automatic
branch, same-slot lifetime lock/idle check, native conflict-free prospective tree,
only sealed MERGED/ready same-owner exact-ID submission handoffs as retained
non-integration differences, pinned heads/branch/cleanliness and repeated pause
checks, both-history ancestry and exact-tree postconditions. No reset, clean,
force, abort, acceptance upgrade or mathematical milestone is introduced. This
is bounded worktree preservation, not an OS transaction against arbitrary
external writers that ignore scheduler locks. The aggregate production diff
from the original baseline is 125 added / 4 removed lines.

## Actual tests and scope

The 27-method targeted suite includes eight actual hidden-WIP cases: both
assume-unchanged and skip-worktree, replacement and deletion, reuse and
fast-forward. Each requires rejection BEFORE a native merge, and exact equality
of all fixture file bytes/modes, both HEADs and raw index bytes before/after.
Additional cases cover hidden executable mode with core.filemode=false,
ignored fast-forward collision and clean fast-forward success, alongside the
original conflict/dirty/slot-lock/other-slot/acceptance/ID/pause/race/history tests.
All Git mutations are in disposable TemporaryDirectory fixtures, with synthetic
software seals that are explicitly not mathematical acceptance. Python 3.9 AST
checks and the full existing test suite are recorded separately. The full suite
also reruns an older pinned Lean alias-reader fixture; that is existing software
coverage, not a mathematical result of this lifecycle patch.

The first revision's 145 passing tests did not cover this hidden-index behavior;
they do not validate revision 2. New logs and hashes are separate in this folder.
Original flat evidence remains historical; REVISION_STATUS.json identifies the
supersession. SOURCE_FREEZE.json binds source/test plus original and superseded
source copies, read-only validation dependency and exact peer counterexample.
Independent peer acceptance and any deployment require their own later receipt.
