# HANDOFF — LEAD-CX-H10B

**Status: DONE for the requested definitions/statements/sanity phase; REVIEW READY.** No proof of the frozen recognition/reduction statements was attempted. Theorem8.1, Casson standardness and the original theorem remain INCOMPLETE.

Scope: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_handle_model`. Claude remains lead. Writes were confined to this scope; no Git state changes, toolchain/environment edits, installs, dependency rebuilds or subagents. The prohibited review scope was not read.

## Delivered endpoints

- Explicit normalized open handle, attaching region, two collars and protected closed collar; literal annular chart and central product cell.
- Explicit ideal full alpha decomposition relation, its elements and canonical topological quotient.
- Frozen `Poincare4D.IdealHandleModel.idealTheorem81Target : Prop` and `idealTheorem81ReductionTarget : Prop`, plus eight named unproved obligations.
- Proved coordinate/nonempty/disjointness/cover sanity and exact typeIII equivalence-class sanity.
- SPEC with source/line references and actual consumer/branch scope, PROOF_DAG with size estimates, full build/failure REPORT, target freeze and complete artifact hashes.

## The first three independent review checks

1. **Coordinates and endpoints.** Verify t↦1+3t on 0<t<1, angle in the normal disk, base frame and explicit CIII. Check absorption at t=0 and deletion at t=1 against Freedman §§5–6 and p.426. Check the protected collar ≥7/2 leaves a buffer from the product cell base radius3. A fixed collar starting at3 would be false for the desired collapse.
2. **The full relation and completion topology.** Verify that the transported annular relation plus one product-cell class gives the intended ideal D(alpha), with no missing disk/hole amalgamations. Review annular saturation, metrizability/properness at the inner seam, the induced quotient diagram, the relative manifold restriction hypotheses, buffered collar gluing and generic flat-cell completion. Elaboration and the central-class sanity lemma do not prove those targets.
3. **Actual scope and consumer.** Verify the distinction between general branch-dependent IsPathDesign and adapter treeDesign(T), which repeats one tree. The actual S(Q) six-stage/height/endpoint/disk/hole/zero-framed comparison is still missing. The ideal target cannot directly supply RelativeOpenStandard P of the threading contract without actual alpha/beta common quotient and prescribed-collar comparisons.

## Official exits and strike counts

Final current-source receipts, all exit0:

| Module | Final receipt | Exit | Official failures | Failed probes |
|---|---|---:|---:|---:|
| IdealHandleModel | build/IdealHandleModel-002.json | 0 | 0 | 0 |
| IdealHandleDecomposition | build/IdealHandleDecomposition-001.json | 0 | 0 | 0 |
| IdealHandleTargets | build/IdealHandleTargets-003.json | 0 | 0 | 0 |
| IdealHandleSanity | build/IdealHandleSanity-001.json | 0 | 0 | 1 |
| IdealHandleRelationSanity | build/IdealHandleRelationSanity-002.json | 0 | 0 | 0 |
| AuditIdealHandleModel | build/AuditIdealHandleModel-002.json | 0 | 0 | 0 |

Every one of the 11 official attempts exited0; REPORT.md lists every receipt, including superseded successes. All eight probes are listed there; only probe003 IdealHandleSanity failed (exit1). It was repaired in probe004. Last failure diagnosis: reversed norm equality substitution, absent complex nonzero denominator facts, and wrong isOpen_ne application. Exact errors and source snapshot remain in dev/probe/runs/003-IdealHandleSanity/. No kill and no exhausted strike rule. Imports had no failures.

Audit002: `OWNED_CONSTANTS 88`, `IDEAL_HANDLE_DEFINITIONS_AND_SANITY_STD3_PASS`. All five owned model/target/sanity modules were enumerated through moduleData.constNames; no axioms, unsafe, partial or implementedBy declarations; transitive axioms only propext/Classical.choice/Quot.sound. Frozen targets are verified to be definitions of Prop in IdealHandleTargets, not asserted theorems.

## Open mathematics and next action

Independent review first. Stop here as instructed. After acceptance the lead may assign proofs of the named obligations; this handoff does not initiate them. Phase1 c1/c2 and full Step3 are explicit premises of the reduction. Majorant restriction/localization and central completion are real new tools, not established just by core compact support. General MSP may have a large deformation-theorem dependency; application-specific replacements require the same consumer and a reviewed target change. The actual branch comparison, beta side and geometric/framing/model comparisons remain outside this ideal packet.

The threading consumer file was absent at first inspection; the instructed skeleton review was used. It became available and was then read; SPEC now cites its exact RelativeOpenStandard collar consumer. No assumption was made that the reembedded infinite tree equals the original finite six-stage tree.

## SHA256 of final primary files

`TARGET_FREEZE.sha256` binds the three definition/statement modules. This table also binds the proved sanity modules, gate and documents. `ARTIFACTS.sha256` includes every authored/generated file, including this HANDOFF and all receipts/logs/snapshots/objects/probes; it excludes itself and the three unchanged prepared environment/runner files to avoid a recursive self-hash.

| File | SHA256 |
|---|---|
| source/AuditIdealHandleModel.lean | `366409e5dd777d6c7e82b98a8480daa998dea93f7e8fb81aebc50c55c55cdd6c` |
| source/IdealHandleDecomposition.lean | `8702f9a0433f1025f28f8630518a3b99e2f65a408d785cd14a8374b28ce08fa8` |
| source/IdealHandleModel.lean | `70a90e006a0aca1b7e39cbf1a2fd65980cbc3a5d2cbfbb8f72f4e79e0cafac65` |
| source/IdealHandleRelationSanity.lean | `42701d752477ec3476291c609e1048ecf24abb3689d532b283b0ae1c774f7a3c` |
| source/IdealHandleSanity.lean | `29e98216d607c5d33ab00415adadb41482fc36a4fdcc799cc27c5c3395212651` |
| source/IdealHandleTargets.lean | `38f7b7e023d1f5a37cfc5ecac4f5763ee04e08454f3d31ad2ce65f8f15ff3c49` |
| SPEC.md | `6911413f12f3b0e21a32929b2f119c0fc45f26a631e3be332820949652ab1015` |
| PROOF_DAG.md | `8a3b69087bcf8ea8d52a0e70e4392bd13cd29022efbc57a0afd8aea9c715b1bb` |
| REPORT.md | `60091d05cafef74941ef7d1d95fc6a396affdd45dcc61d3396c19cb14c821a0b` |
| TARGET_FREEZE.sha256 | `835fcfd48cd29561bbadc1e819580f80770d5d3ebdd47c339c13a9185b4e9b43` |

The full file inventory is relative to this scope. No self-referential hash is claimed. Current sources and official snapshots match at every final endpoint.
