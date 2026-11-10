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
