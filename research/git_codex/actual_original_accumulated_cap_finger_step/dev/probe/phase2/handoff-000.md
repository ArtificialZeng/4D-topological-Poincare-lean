# LEAD-CX-Q2 phase 2

Status: IN_PROGRESS. Frozen phase-1 files preserved; prior handoff in dev/probe/phase2/. Initial state assumed. Remaining mixed lens–cap pairs decrease; a finger adds cap double points. No unconditional original application.

- CapFingerTypes probe-001 hit TIME_LIMIT (240 s), exit 124, no diagnostics. Split window data/read and native-move data/read; caps and environment unchanged. Failed probes for this module: 1.

- CapFingerTypes probe-002 TIME_LIMIT, exit 124, no diagnostics. Failed probes: 2. Changed to generic window interface importing only NativePipingCompactCapClearanceTarget; no original-state definitions copied/replaced. Frozen sources unchanged.

- CapFingerTypes probe-003 TIME_LIMIT, exit 124. Stack sample confirms importModules/findOLean/pathExists/stat work before declaration elaboration. Failed probes: 3. Removed project imports entirely: generic lens/axes/source type parameters, WindowModel = standard half-space model; only Mathlib LocalDiffeomorph and Complex.Basic imported. No environment repair.

- CapFingerTypes probe-004 reached elaboration, exit 1: missing half-space model definitions. Added only Mathlib.Geometry.Manifold.Instances.Real. Failed probes: 4.
