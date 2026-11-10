# LEAD-CX-Q2 phase 2

Status: IN_PROGRESS. Frozen phase-1 files preserved; prior handoff in dev/probe/phase2/. Initial state assumed. Remaining mixed lens–cap pairs decrease; a finger adds cap double points. No unconditional original application.

- CapFingerTypes probe-001 hit TIME_LIMIT (240 s), exit 124, no diagnostics. Split window data/read and native-move data/read; caps and environment unchanged. Failed probes for this module: 1.

- CapFingerTypes probe-002 TIME_LIMIT, exit 124, no diagnostics. Failed probes: 2. Changed to generic window interface importing only NativePipingCompactCapClearanceTarget; no original-state definitions copied/replaced. Frozen sources unchanged.

- CapFingerTypes probe-003 TIME_LIMIT, exit 124. Stack sample confirms importModules/findOLean/pathExists/stat work before declaration elaboration. Failed probes: 3. Removed project imports entirely: generic lens/axes/source type parameters, WindowModel = standard half-space model; only Mathlib LocalDiffeomorph and Complex.Basic imported. No environment repair.

- CapFingerTypes probe-004 reached elaboration, exit 1: missing half-space model definitions. Added only Mathlib.Geometry.Manifold.Instances.Real. Failed probes: 4.

- Official PASS: `CapFingerTypes`, `CapFingerTypes-001.json`, exit 0, source SHA-256 `c1c96ba98f7c22ad10ce215f768c2cc561e3b004de12647fb97ea4930053c194`. Frozen hashes rechecked.

- CapFingerWindow probe-001 exit 1: ω parsed as a reserved token in the existential binder. Renamed the binder to win. Failed probes for Window: 1.

- CapFingerWindow probe-002 TIME_LIMIT (240 s), no diagnostics. Failed probes: 2. Reduced unused projection witnesses and applied the existing consumer transparency setting for probe-003.

- CapFingerWindow probe-003 TIME_LIMIT, exit 124. Own-process stack sample locates deep RCases/FVarSubst. Changed long obtain patterns to shallow five-field groups. Failed probes: 3. No resource/environment change.

- CapFingerWindow probe-004 exit 1: extra matcher safety slot inherited from older second-finger template caused rcases to reach the final forall. Removed the extra slot; kept shallow projection groups. Window failed probes: 4.

- CapFingerWindow probe-005 exit 1: Q1 middle-support compactness shadowed current Pacc compactness (hPC). Renamed current support hypothesis hPaccCompact. Window failed probes: 5.

- Official PASS: `CapFingerWindow`, `CapFingerWindow-001.json`, exit 0, source SHA-256 `a5f208744748d725b8011f3c675cf4a42c6e79413978a5ce4c9c81fa94f24665`. Frozen hashes rechecked.

- Official PASS: `CapFingerUpdate`, `CapFingerUpdate-001.json`, exit 0, source SHA-256 `518d972cee1e188e69095f0651faf1b9555c9cbbfc3ca2a12d020798c834d7d6`. Frozen hashes rechecked.

- CapFingerFinish probe-001 exit 1: default Finite parameter of ncard_sdiff_singleton_add_one was attempted before the following tactic. Passed explicit finiteness proof from history and the exact ledger. Finish failed probes: 1.

- Official PASS: `CapFingerFinish`, `CapFingerFinish-001.json`, exit 0, source SHA-256 `83b066ea9118f7d754d075b1b77ee9509d8208bdd30299a6d0bef1209e94128e`. Frozen hashes rechecked.

- Official PASS: `CapFingerCore`, `CapFingerCore-001.json`, exit 0, source SHA-256 `4d219a133e47e64f2fefd23ca6716f5d412f21a32b5b1ee01f42d57918ead345`. Frozen hashes rechecked.

- Official PASS: `CapFingerMain`, `CapFingerMain-001.json`, exit 0, source SHA-256 `eb061773318235601fe2f003c20c7fb6354301e9f17ff0cea2b5e708e4a6da9c`. Frozen hashes rechecked.

- Official PASS: `CapFingerFiniteWalk`, `CapFingerFiniteWalk-001.json`, exit 0, source SHA-256 `dacbacd8ab0da6e380fc684a4b4a7f900c4a642911c43e64a75571f95c334904`. Frozen hashes rechecked.

- Official PASS: `CapFingerIteration`, `CapFingerIteration-001.json`, exit 0, source SHA-256 `fef2f59ad7a27f902ce37a45b785d5c5e233d24c31efa0b2fb5f7bfc3ce936b9`. Frozen hashes rechecked.

- Official PASS: `CapFingerAuditOwned`, `CapFingerAuditOwned-001.json`, exit 0, source SHA-256 `a392365c563d6d852e2e741da2d80082cff73cdd9fc65b8a24c85b689bd9d85d`. Frozen hashes rechecked.

- Official PASS: `CapFingerAuditContracts`, `CapFingerAuditContracts-001.json`, exit 0, source SHA-256 `9af104d889b7d3773c809e92b93f78f9de407d0456a519225dbaaa9e65e72319`. Frozen hashes rechecked.

- Official PASS: `CapFingerAuditConsumption`, `CapFingerAuditConsumption-001.json`, exit 0, source SHA-256 `52f9a3b99b9848873266b5d0ba7b6c19a8d89cb558eeb8408b4735cbb98c8a79`. Frozen hashes rechecked.

- Official PASS: `CapFingerAudit`, `CapFingerAudit-001.json`, exit 0, source SHA-256 `4c33aff9239e36bfcc142d34519704e642a142db5787c136ad99cd6362ec7405`. Frozen hashes rechecked.
