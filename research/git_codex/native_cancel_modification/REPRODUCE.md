# Reproduce the owned packet

Use the existing codex-desk worktree and the pinned official Lean 4.35.0.
Do not rebuild or alter other author worktrees. The environment file points
read-only to their existing frozen dependency objects. Previous environment
versions are archived by SHA; current build receipts contain their exact
snapshot, command, working directory, source-before/after and object hashes.

From `/Users/zeng/Lean4D-worktrees/codex-desk`, invoke
`python3 research/git_codex/native_cancel_modification/environment/build.py MODULE`.
The topological order is:

1. NativeCancelModificationTarget
2. NativeCancelInterpolation
3. NativeCancelTimeCalculus
4. NativeCancelCollars
5. NativeCancelDynamicsTools
6. NativeCancelCollarDynamics
7. NativeCancelCollarTransport
8. NativeCancelCollarExact
9. NativeCancelSmoothTransfer
10. NativeCancelGivenSmooth
11. NativeCancelModificationCore
12. AuditNativeCancelModification
13. CoreGateAcceptance
14. NativeCancelTopTools
15. NativeCancelReachTop
16. NativeCancelFromBottom
17. NativeReachBottomLeaves
18. NativeReachBottomAssembly
19. AuditNativeCancelFinal
20. FinalGateAcceptance

Each actual attempt receives a new receipt/source snapshot/log; failed logs
are retained. `objects/` is ignored build output. The archived generators and
stage-only metadata script under `provenance/` record construction history;
they are not build commands and should not overwrite the frozen sources.

CORE_VERIFICATION.json and FINAL_VERIFICATION.json identify successful
receipts for the exact current source bytes. The all-owned axiom/safety gate
covers private/generated declarations as well as public theorems. The final
gate also verifies the original declaration/module identities.

These checks establish kernel validity of the stated CONDITIONAL theorems.
They do not discharge the OPEN bottom geometric obligations or replace the
leader's independent semantic review.
