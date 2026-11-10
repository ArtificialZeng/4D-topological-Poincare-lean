# Phase 2 COMPLETE — official builds and audit PASS

2026-11-11. Scope: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_ideal_adapter`.
**All requested items 1–5 are complete. The original Poincaré theorem remains INCOMPLETE.**
Claude remains the lead. No 4D heightwise branch-comparison work was started.

All FIVE exported proofs have exactly their frozen types: `oneStepAdapter_holds`, `treePathDesign_holds`,
`treeTubeAdapter_holds`, `decompositionAdapter_holds`, and `actualIdealRootComparison_holds`, in namespace
`Poincare4D.IdealAdapter`. The latter retains the literal original actual relation and composes the two proved
quotient homeomorphisms. See `REPORT.md` for construction, scope and proof dependencies.

## Official phase-2 receipts

All commands: `python3 environment/build.py <Module>`. First official attempt succeeded for every module.
No failed official build, watchdog kill, threshold violation, placeholder or new axiom. All source/after/snapshot,
object, log and environment hashes in the receipts were checked against delivered bytes.

| Module | Receipt | Exit |
|---|---|---:|
| `IdealOneStepAdapter` | `build/IdealOneStepAdapter-001.json` | 0 |
| `IdealTreePaths` | `build/IdealTreePaths-001.json` | 0 |
| `IdealStandardPasting` | `build/IdealStandardPasting-001.json` | 0 |
| `IdealParameterAdapter` | `build/IdealParameterAdapter-001.json` | 0 |
| `IdealRootAdapter` | `build/IdealRootAdapter-001.json` | 0 |
| `IdealDecompositionAdapter` | `build/IdealDecompositionAdapter-001.json` | 0 |
| `ActualIdealRootComparisonTarget` | `build/ActualIdealRootComparisonTarget-001.json` | 0 |
| `ActualIdealRootComparison` | `build/ActualIdealRootComparison-001.json` | 0 |
| `AuditIdealAdapter` | `build/AuditIdealAdapter-001.json` | 0 |

`AuditIdealAdapter-001` ends with `AUDIT_IDEAL_ADAPTER_PASS`: 190 owned declarations across all eleven mathematical
modules; 53 private/generated declarations included; transitive closure 87,639; exactly the allowed standard
axioms `propext`, `Classical.choice`, `Quot.sound`. The throwing gate checks five exact types and frozen-module
origins, safety/partial/implementedBy, and actual body consumption of S3 by item 3 and of the original
`rootDecomposition_holds` plus item 3 by item 4, following owned auxiliaries. The audit is an elaborator command;
it introduces no new mathematical theorem or axiom.

## Freeze and source hashes

The original THREE frozen target files retain their reviewed bytes. The new target was officially compiled,
then appended to `TARGET_FREEZE.sha256`, before its proof. All four target hashes and all proof hashes were checked.

```
4ade13c10c19f210c34c13af8ae671035e7ec49345dee520ca47002ee45239af  source/ActualIdealRootComparison.lean
e252c2fb1760fa23edc59f4b2af335a6d45b547e97db37e6bc7dcac66ac60c04  source/ActualIdealRootComparisonTarget.lean
681963b621cb93f3089963e73a944ef9a5b55109e789ce1ae8c5081186d74729  source/AuditIdealAdapter.lean
f0cdc9c8fefded84d9fbfa7746e5172d371fd61cc7752c84fab151fc55c20f24  source/IdealDecompositionAdapter.lean
b81396d134e5d94b5372c5b87b692c89bd96cef127da27bfdf1fe0d0c00d2c0d  source/IdealDecompositionAdapterTarget.lean
0417f906ac852c9bf9e0c4483b7d70e4ae6b4823c27681262579cf8b7f05da3c  source/IdealOneStepAdapter.lean
a6cf9ee1617fa799b723f6118f5fbd6bb2c564ec7d052e72bc8b7f4115b85f7b  source/IdealOneStepAdapterTarget.lean
b197080577f4b92e9b4e699e53c8ed6a6ef84589ff4272fbbf88c53f87e34f27  source/IdealParameterAdapter.lean
95c8ca76498670e3f654070ac88c2fef4ba002104a6127d769728228d699d16a  source/IdealRootAdapter.lean
29b3c6df38a6a2f89281364c77eab7087bf4af8962cbc4428b024a1e3011aefa  source/IdealStandardPasting.lean
e8a44bc0fa417b865a65f846bc427402f8b858e2b16e3317a346878b07ad8ca9  source/IdealTreeAdapterTarget.lean
9db59162096efed46b126043997bb46f37ba8dddfe4d40b5e1a4b710c1169891  source/IdealTreePaths.lean

```

Target manifest SHA256: `66a0115280a395c47de66bd767887079d5297bd0a0ff8cd8c96b9d05dfc3e9c6`.
Proof manifest SHA256: `8f8a21d76543fd29c3de34da2610de135401d20c07d2aa6d3fc3fe1bcfa39bbf`.

## Failures and boundaries

All failed probes are retained. Phase-2 failed runs: 009 (diagnostic), 010–012 (one-step), 014–018 (paths),
021 (parameter), 023 (root), 025 (decomposition). Successful runs: 013, 019, 020, 022, 024, 026–029.
The largest failed-probe count for any module is five (tree paths); one-step has three plus one associated
diagnostic; parameter/root/decomposition one each; all others zero. No strike cap was reached. Detailed causes
are in REPORT and the chronological entries below. Phase-1 evidence and failures remain preserved.

Only authorized-scope files were written. No Git state change, environment/config edit, install, sub-agent,
foreign-file write, session control or external message. The frozen targets were not weakened. The unsupported
optional log import was replaced by an available covering-map proof route without any dependency rebuild.

**STOPPED after the requested audit and documentation.** Ready for the lead's review/commit decision. This is
AUTHOR official compilation and audit evidence, not a new independent proof review. The result is the reviewed
3D/root comparison only; no ambient extension on uncollapsed ends, general height/branch adapter, 4D alpha
transfer, shrinkability transfer, finished Step 3, Casson standardness, DET or proper product is claimed.

---

## Preserved phase-1 and phase-2 chronological record

# LEAD-CX-ADAPTER phase 1 handoff — 2026-11-11

**Status: PHASE1_COMPLETE / TARGETS_FROZEN / INDEPENDENT_TARGET_REVIEW_PENDING.**
**No frozen target is proved. The original theorem remains INCOMPLETE.**

Scope: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_ideal_adapter`.
Claude retains leadership and allocation authority. All authored files, snapshots, logs and objects are inside this
scope. No Git commands/state changes, installations, configuration edits, environment edits, sub-agents, other-session
control or external messages were used. Existing WIP and all failed probes are preserved.

## Deliverables

* `SPEC.md`: source check, corrected parent-coordinate shear and support, literal standard root tubes, exact
  LevelTree/path-design indexing, hypotheses, consumers and limits of scope.
* `source/IdealOneStepAdapterTarget.lean`: I2(a), `oneStepAdapterTarget` and `IsOneStepAdapter`.
* `source/IdealTreeAdapterTarget.lean`: `treePathDesignTarget`; I2(b), `treeTubeAdapterTarget`, parameter and ROOT
  `IsTubeData` contracts in the standard-to-ideal orientation, including the coface compatibility.
* `source/IdealDecompositionAdapterTarget.lean`: I2(c), `decompositionAdapterTarget`, all S3 path/exterior clauses
  and quotient identity off the explicit hosting region.
* `PROOF_DAG.md`: proposed dependencies and new proof obligations, including source-grounded existing suppliers.
* `TARGET_FREEZE.sha256`: final target-source freeze; `INPUT_PROVENANCE.sha256`: bounded read-only input hashes.
* `build/`: official source snapshots, empty compiler logs, receipts and the actual toolchain version.
* `dev/probe/`: archived preliminary runs and optional statement checks; probes are not official evidence.

## Official evidence

Commands were run from the scope root, sequentially to respect local import dependencies, using the prepared
`environment/build.py` unchanged. Lean reports 4.35.0 Release, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, arm64-apple-darwin24.6.0.

| Command | Receipt | Official exit | Failed official attempts |
|---|---|---:|---:|
| `python3 environment/build.py IdealOneStepAdapterTarget` | `build/IdealOneStepAdapterTarget-001.json` | 0 | 0 |
| `python3 environment/build.py IdealTreeAdapterTarget` | `build/IdealTreeAdapterTarget-001.json` | 0 | 0 |
| `python3 environment/build.py IdealDecompositionAdapterTarget` | `build/IdealDecompositionAdapterTarget-001.json` | 0 | 0 |

All three official logs are empty. No watchdog kill. Peak RSS respectively 3,807,760 / 3,797,760 / 3,790,160 KiB;
all runs satisfy the 240-second / 8-GiB limits. Receipts bind unchanged source-before/source-after hashes,
source snapshots, environment, logs and objects. These are **statement elaboration results**, not proof results.

## Frozen source hashes

```
a6cf9ee1617fa799b723f6118f5fbd6bb2c564ec7d052e72bc8b7f4115b85f7b  source/IdealOneStepAdapterTarget.lean
e8a44bc0fa417b865a65f846bc427402f8b858e2b16e3317a346878b07ad8ca9  source/IdealTreeAdapterTarget.lean
b81396d134e5d94b5372c5b87b692c89bd96cef127da27bfdf1fe0d0c00d2c0d  source/IdealDecompositionAdapterTarget.lean
```

SHA256 of `TARGET_FREEZE.sha256`:
`30cef82f025a79d72b08a32685e7aaf6563b00050b17019117ceb41c8d6899e5`.
SHA256 of `INPUT_PROVENANCE.sha256`:
`d815b76114029b053f9b4c6a35405855e0ca8290e03e64ea98b05a5348346bd4`.

The source bytes in the three official `-001` receipts match this freeze; no target edits followed their builds.

## First THREE independent review checks

1. **One-step formula and cutoff.** Check the affine pullback `c⁻¹ • (Z − a_k)` and subtraction of `idealShift`, the
   additive angle convention of `angleH`/`rotC`, and the dependence of `childPhase` on all sibling signs. Check that
   the core/support radii `2*c` and `9*c/4` are disjoint and lie inside the parent radius 2, that the child image
   lies in the core (`idealStep_sub_le`), and that a REAL lift can be cut off without an angle-branch error. In
   particular the raw unary correction is a nontrivial constant rotation; it has no boundary collar by itself.
2. **Exact objects and scope.** Check `vertexPath` ordering, depth `|e|+1`, omitted empty paths, and the literal
   `range (standardPoint T d w)` used on the root side. `treeDesign T` is constant over same-length Cantor cells;
   it is not every branch-dependent path design. Decide whether this 3D/root end-quotient bridge is the intended
   I2 leaf: the later 4D height/piece/disks/holes compatibility is explicitly still owed, not supplied by S3.
3. **Direction, stabilization and relative claim.** `G : standard → ideal`, `Ξ_D = (G D).symm`. Check all indexed
   tube images at depths `d ≤ D`, not just unions, and the supported-increment field in TARGET coordinates. The
   final quotient fixes the complement of the first-generation HOSTING region. It does not assert identity off
   the depth-1 child-tube union or an ambient extension across the uncollapsed ends. Check the canonical endRel
   types and the four S3 clauses against `decompositionHomeomorph_holds`.

## Failure ledger and stop

Prepared import probe `001-Imp` was already present, exit 0. New retained failed probes:

* `002-Signatures`: exit 1, wrong namespace in a diagnostic `#check toPair`; the correct namespace is
  `ActualDesignOpenCharts`. No target source was involved.
* `003-IdealOneStepAdapterTarget`: exit 1, source argument outside the probe runner's `dev/probe` root. Corrected by
  copying the target bytes into `dev/probe` and using that path; no environment or runner edit.
* `005-IdealTreeAdapterTarget`: exit 1, `Vertex T d` versus `Vertex T (0+d)` in the bridge statement. Corrected the
  binder to state the equality at depth `0+d`, without introducing a proof or coercion assumption.

Successful target probes: `004-IdealOneStepAdapterTarget`, `006-IdealTreeAdapterTarget`,
`007-IdealDecompositionAdapterTarget`, all exit 0. The official modules then passed at first attempt.
The optional statement-check run is recorded separately in `STATEMENT_CHECKS.md` and its archived probe log.
No target reached a strike cap (official failures 0 each; target-probe failures 1 / 1 / 0).

**STOPPED after items 1–3.** No proof module, successful-input substitute, or proof of a frozen statement was written.
Next action belongs to the lead: an independent review of these frozen targets, then a separately authorized proof
phase if accepted. No new task was claimed or dispatched. This packet alone discharges no mathematical leaf.

---

# Phase 2 execution record — 2026-11-11

Independent target review read first: `codex-4/research/git_codex/lead_review_adapter/REVIEW.md`.
PASS / PASS / PASS_WITH_SCOPE / PASS_WITH_SCOPE; lead dispositions accepted.
Phase 1 record above is retained as historical evidence. Phase 2 is ACTIVE; no completion claim.
The four original target definitions remain byte-identical.

Item 1: supported real-phase shear implemented; successful probe `013-IdealOneStepAdapter` exit 0.
New failed probes so far: `009-AdapterAPIs` (unavailable BranchLogRoot import),
`010-IdealOneStepAdapter` (same unavailable import), `011` (geometry simplifications),
`012` (two algebra/simplification goals). No environment repair was attempted.
The lift now uses the already available AddCircle covering-map theorem. Official item-1 build running.

Item 1 OFFICIAL COMPLETE: `IdealOneStepAdapter-001`, exit 0, empty log, no watchdog kill.
Exact declaration: `Poincare4D.IdealAdapter.oneStepAdapter_holds : oneStepAdapterTarget`.
Next: item 2, tree/path bridge then finite standard-to-ideal families. The implementation will precompose
corrections pasted in standard tubes; this reuses proved standard frontier topology without altering the target.

Item 2a OFFICIAL COMPLETE: `IdealTreePaths-001`, exit 0, empty log, no watchdog kill.
`treePathDesign_holds` has the exact frozen type. Failed path probes `014`–`018` are retained
(dependent Fin equality and list-length transport fixes); successful probe `019` exit 0.
Next: generic supported pasting in standard tubes, then the finite adapter and root lift.

Item 2 helper OFFICIAL COMPLETE: `IdealStandardPasting-001`, exit 0, empty log, no watchdog kill.
Successful probe `020`, exit 0; no failed probes of this module. The new reusable gluing lemma uses the
existing standard tube positions/frontiers and proves preservation of all shallower indexed tubes.

Item 2 parameter family: successful probe `022-IdealParameterAdapter`, exit 0 (144 s).
Failed probe `021` is retained (explicit projection type, implicit ambient point, and one unfolding in the image proof).
The precomposition construction now proves all parameter adapter fields; official build is running.

Item 2 parameter family OFFICIAL COMPLETE: `IdealParameterAdapter-001`, exit 0, empty log, no watchdog kill.
The parameter `SupportedFamily` and `IsParameterAdapter` are constructed unconditionally for every LevelTree.
Next: root coface lift and the exact `treeTubeAdapter_holds` target.

Item 2 OFFICIAL COMPLETE: `IdealRootAdapter-001`, exit 0, empty log, no watchdog kill.
`treeTubeAdapter_holds : treeTubeAdapterTarget` supplies the parameter and original-root families and their
coface intertwining. Root probe `023` failed (over-eager extensionality and a definitional rewrite);
`024` passed. Next: item 3, the canonical end-quotient comparison and relative support clause.

Item 3 OFFICIAL COMPLETE: `IdealDecompositionAdapter-001`, exit 0, empty log, no watchdog kill.
`decompositionAdapter_holds` has the exact frozen type and calls S3 once. Both depth-1 hosting inclusions,
canonical end-set rewrites and the extra relative exterior argument are proved. Probe `025` failed because
proof-only section parameters needed explicit binders; `026` passed. Next: freeze and prove item 4.

Item 4 TARGET FROZEN: `ActualIdealRootComparisonTarget-001`, official exit 0, empty log, no watchdog kill;
probe `027` exit 0. Its source hash is appended to `TARGET_FREEZE.sha256` after the successful official build.
The three pre-existing target files remain unchanged. The new statement retains literal `actualPoint` source
tubes, the composite exterior, both partner clauses, same-path classes, the whole attaching solid torus fixed,
and the original tube-boundary markings at escape stage d+1. Proof next.

Item 4 OFFICIAL COMPLETE: `ActualIdealRootComparison-001`, exit 0, empty log, no watchdog kill;
probe `028` exit 0 on the first attempt. The composed comparison has its exact new frozen type and directly
consumes `rootDecomposition_holds` and `decompositionAdapter_holds`. Next: item 5, the throwing audit.
