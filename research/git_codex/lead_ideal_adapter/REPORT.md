# LEAD-CX-ADAPTER phase 2 report — 2026-11-11

Status: **PHASE 2 COMPLETE — AUTHOR OFFICIAL BUILDS + THROWING AUDIT PASS.** All five exported proofs have their exact frozen types.
The original four-dimensional topological Poincaré theorem remains **INCOMPLETE**.

## Results and exact declarations

All names below are in `Poincare4D.IdealAdapter`.

| Declaration | Exact frozen proposition | Proof module |
|---|---|---|
| `oneStepAdapter_holds` | `oneStepAdapterTarget` | `IdealOneStepAdapter` |
| `treePathDesign_holds` | `treePathDesignTarget` | `IdealTreePaths` |
| `treeTubeAdapter_holds` | `treeTubeAdapterTarget` | `IdealRootAdapter` |
| `decompositionAdapter_holds` | `decompositionAdapterTarget` | `IdealDecompositionAdapter` |
| `actualIdealRootComparison_holds` | `actualIdealRootComparisonTarget` | `ActualIdealRootComparison` |

The three original target files are byte-identical to the independently reviewed freeze. The new
`ActualIdealRootComparisonTarget.lean` was officially compiled before its source hash was appended to
`TARGET_FREEZE.sha256`, and before its proof was written. The audit checks all FIVE exported proofs, including the
separate path-design proof, against their exact frozen proposition constants.

## Construction

The one-step adapter lifts each continuous correction phase through the real-angle covering, multiplies the real
lifts by continuous radial cutoffs, and sums over the finite ports. Core disks lie in disjoint hosting disks with a
parent-boundary collar. The resulting shear preserves the cross-section; affine cancellation gives the exact
factorization on the closed frame. The raw-factor computation follows the independently compiled calculation in
the reviewer's `LocalChecks.lean`; the lift, cutoff and complete adapter construction are proved in this packet.
The suggested complex-log route was unavailable in the prepared imports, so the proof uses the already available
`AddCircle.isCoveringMap_coe` and `IsCoveringMap.existsUnique_continuousMap_lifts`. No environment was repaired.

The tree bridge proves path lengths, injectivity, the first differing equal-valence port, the equality with
`relIdeal`, and the path-design/no-empty-path conditions with the reviewed depth `|e|+1` convention.

The finite-family implementation refines the original proof DAG: each inverse node shear is pasted in STANDARD
parent tubes, using their existing positions and frontier facts. Corrections are PRECOMPOSED with the previous
finite map. This gives the same deepest standard-to-ideal identity while reusing standard tube topology. The
pasted increment preserves every shallower indexed standard tube. Image transport then proves compactness,
disjointness and nesting of the ideal tubes. Conjugating the support statement by the previous finite map gives
exactly the target-coordinate `SupportedFamily.support` law. This is a construction of the families; no successful
adapter, tube-data or shrinking hypothesis is added.

The boundary-fixing parameter family is lifted by `ActualDepthDesign.exists_lift` through the original root coface.
The proof verifies the literal `standardPoint` tube images, every indexed image law, identity at zero, global
hosting support and the exact parameter/root intertwining. The quotient corollary applies S3 once, rewrites its
residual sets to the canonical sets, proves BOTH depth-one support inclusions, and gives the extra relative clause
by the exterior formula at an escape stage.

The final theorem composes the original actual-to-standard quotient homeomorphism from `rootDecomposition_holds`
with the new standard-to-ideal one. Its source uses the literal `range (actualPoint T d w)`, never a relabelled
standard tube. It exports the composite exterior map, both end-partner clauses, the same-index path law, identity
on the whole original attaching solid torus, and the original tube-boundary markings evaluated at stage `d+1`.

## Official builds

Commands are `python3 environment/build.py <Module>` from this scope. Each module was officially compiled before
the next module was started. All official builds succeeded on their first attempt. Mathematical module logs are empty; the audit log records the checks and PASS marker.

| Module | Receipt | Exit | Seconds | Peak RSS KiB |
|---|---|---:|---:|---:|
| `IdealOneStepAdapter` | `build/IdealOneStepAdapter-001.json` | 0 | 21.2 | 3,874,736 |
| `IdealTreePaths` | `build/IdealTreePaths-001.json` | 0 | 31.8 | 3,834,224 |
| `IdealStandardPasting` | `build/IdealStandardPasting-001.json` | 0 | 56.5 | 3,827,872 |
| `IdealParameterAdapter` | `build/IdealParameterAdapter-001.json` | 0 | 92.0 | 4,370,080 |
| `IdealRootAdapter` | `build/IdealRootAdapter-001.json` | 0 | 40.7 | 3,833,024 |
| `IdealDecompositionAdapter` | `build/IdealDecompositionAdapter-001.json` | 0 | 37.6 | 3,826,480 |
| `ActualIdealRootComparisonTarget` | `build/ActualIdealRootComparisonTarget-001.json` | 0 | 36.7 | 3,807,712 |
| `ActualIdealRootComparison` | `build/ActualIdealRootComparison-001.json` | 0 | 19.6 | 3,803,392 |

Official audit: `build/AuditIdealAdapter-001.json`, **exit 0**, 112.502 seconds, peak RSS 4,574,224 KiB. `AUDIT_IDEAL_ADAPTER_PASS` appears in its receipt-bound log. The 240-second / 8-GiB caps and prepared environment are
unchanged. Lean 4.35.0 Release is recorded in `build/toolchain-version.txt`.

## Throwing audit

`AuditIdealAdapter.lean` throws on a wrong proof type or frozen-target module origin, missing/unsafe/partial/
implementedBy owned declaration, owned axiom, or nonstandard transitive axiom. It includes ALL owned mathematical
declarations in all eleven target/proof/helper modules, including private and generated names. A single shared
walk of their types and bodies validates the union of their transitive dependency closures; therefore each owned
constant individually has only allowed axiom dependencies. The audit module itself is an elaborator command and
introduces no mathematical theorem or axiom.

It separately follows OWNED auxiliary proof bodies and throws unless `decompositionAdapter_holds` consumes S3 and
`actualIdealRootComparison_holds` consumes both `rootDecomposition_holds` and `decompositionAdapter_holds`.
This tests semantic use, not just imports. Probe `029-AuditIdealAdapter` passed: 190 owned declarations, 53 private
or generated, 87,639 closure declarations; only `propext`, `Classical.choice`, `Quot.sound`; all five exact types and
all target origins passed, as did the three consumption checks. The official `AuditIdealAdapter-001` gate returned **exit 0** with the same counts and PASS marker.

## Failures, integrity and limits

No official failure has occurred. All probe snapshots and logs are retained in `dev/probe/runs/`.

| Phase-2 failed probes | Cause |
|---|---|
| 009 diagnostic, 010 one-step | Missing optional complex-log import; switched to available covering theorem without environment changes |
| 011–012 one-step | Geometry/algebra simplifications and angle rewriting |
| 014–018 tree paths | Dependent Fin equality and dependent list-length/range transport |
| 021 parameter family | Projection type, explicit ambient-point inference, and image unfolding |
| 023 root lift | Extensionality descended too far; support rewrite needed its definitional form |
| 025 decomposition | Proof-only section parameters required explicit binders |

Successful phase-2 probes: 013, 019, 020, 022, 024, 026, 027, 028, 029. No module reached a strike threshold.
One-step has three failed proof probes plus one associated diagnostic; paths five; parameter, root and decomposition
one each; the other modules have zero. Phase-1 failure history remains in the chronological HANDOFF.

The existing frozen source hashes and all successful receipt snapshots/objects were checked again at delivery.
Proof hashes are in `PROOF_FREEZE.sha256`; the target hashes, including the new target, are in
`TARGET_FREEZE.sha256`. All work is inside the authorized scope; no Git, environment, config, install, foreign-file
write, sub-agent, session-control or external-message operation was used.

This closes only the reviewed THREE-DIMENSIONAL tree/root adapter and its original-actual quotient composition.
No arbitrary branch-dependent heightwise comparison, four-dimensional alpha transfer, shrinkability transfer,
ambient extension on uncollapsed ends, completed Step 3, Casson standardness, DET or proper product is claimed.
The separate heightwise branch-comparison leaf was not started.

Review source SHA256: `4e9dea74addecb25f05533f26dfc39e6cc4b655d74047e3de7afe5beca81e479`.
The review's PASS/PASS_WITH_SCOPE verdicts and the lead's dispositions authorized this phase; this report is
AUTHOR compilation/audit evidence, not a fresh independent review of the completed proofs.
