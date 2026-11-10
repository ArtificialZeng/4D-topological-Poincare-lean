# LEAD-CX-H10 phase 1 handoff

Status: **REVIEW-READY / PARTIAL (item b DESIGN-OPEN)**. The brief's fallback is used: (a), the SPEC, and two intermediate (c) targets are delivered; no full standard-handle target (b) is frozen. **STOPPED at the mandated independent-review boundary. No proofs were started.** The original theorem remains INCOMPLETE.

Scope: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_whole_model`.

## Delivered statements

All names are in `Poincare4D.IdealWholeModel`:

- `idealCompactAssemblyTarget` (a): explicit `idealStepThreeTarget →` the original two compact-core assembly conclusions, with local `hstar` removed. Its remaining body was compared textually with the original frozen target and matches.
- `idealAmbientRelationTarget` (c1): defines the Wh/disk/hole generator relation, its equivalence closure, decomposition classes, canonical topological quotient and quotient-map specification; asserts the nontrivial-class support and agreement with the core composite's fibre relation.
- `idealAmbientLocalizationTarget` (c2): explicit Step 3 hypothesis; metric quotient existence, canonical quotient homeomorphism fixed off coreU, properness, and relative source-majorant approximation on all of Ambient. It is explicitly an alpha-minus intermediate, not the whole handle.

`SPEC.md` answers the paper/model/adapter/consumer questions with source and line references. `PROOF_DAG.md` lists the proposed producers, missing lemmas and proof-size estimates. `SOURCE_REFERENCES.json` hashes the 26 referenced read-only files. `VALIDATION.json` records the final source/object/receipt and phase-boundary checks.

## Why b remains DESIGN-OPEN

The existing path-design data do not define the central type III cell, the actual attaching collar, or a marked four-dimensional annular chart and its overlap/gluing data in a literal standard handle. Ambient is S¹×R³, whereas a standard open 2-handle is contractible and retains an attaching boundary. The adapter under review supplies a special one-LevelTree 3D/root end-quotient comparison; it explicitly does not supply the missing 4D, heightwise, disk/hole or arbitrary branch-dependent design identification. A whole-model Ambient quotient theorem cannot be relabeled as Theorem 8.1. See SPEC §§3–5 for the exact missing definitions and the distinction between an ideal whole-handle endpoint and its further identification with CH/gaps⁺.

This is not a claim that the full theorem is false, a length-based stop, or an exhausted strike rule. It is the brief's authorized statement-design fallback, followed by the required review stop.

## The independent review should check these three points first

1. **Relation semantics:** does the equivalence closure of Wh classes, disks and closed holes give exactly the core composite's fibres, including hairs and endpoint amalgamation, with no unwanted identifications? The fibre comparison is a conclusion of c1, not assumed.
2. **Noncompact and relative topology:** c2 uses a genuine quotient map, arbitrary positive continuous source majorants, properness as a conclusion, and agreement with q on A∪coreUᶜ. Review the existence/metrizability claim and whether the compact-support localization plan suffices. No closedness/properness/approximation conclusion is hidden among its inputs.
3. **Whole-handle boundary:** accept or revise the explicit b fallback. Select the literal handle pair, central cell, marked collar and annular/branch-dependent comparison before freezing a full alpha relation. Check that the 3D end adapter and the artificial frame are not mistaken for those missing data.

## Official builds and strike counters

Every frozen statement module has one official build, exit 0. Compilation and printed axiom dependencies concern proposition definitions, not proofs of the propositions. All frozen modules have zero failed official builds and zero failed probe compiles.

| Module | Official receipt | Exit | Official failures | Probe failures |
|---|---|---:|---:|---:|
| `IdealAmbientLocalizationTarget` | `build/IdealAmbientLocalizationTarget-001.json` | 0 | 0 | 0 |
| `IdealAmbientRelationTarget` | `build/IdealAmbientRelationTarget-001.json` | 0 | 0 | 0 |
| `IdealCompactAssemblyTarget` | `build/IdealCompactAssemblyTarget-001.json` | 0 | 0 | 0 |

The import/API probe failed once (`dev/probe/runs/001-Imports/log.txt`): `IsQuotientMap` required the `Topology` namespace and the quotient topology instance name was `instTopologicalSpaceQuot`, not `Quot.instTopologicalSpace`. Corrected probe 005 exits 0. Probe 006 checks the final declaration surface and prints only `propext`, `Classical.choice`, `Quot.sound` as dependencies of each target definition. No job was killed; no strike cap was exhausted.

All probe runs (no-receipt iteration records):

| Run | Exit |
|---|---:|
| `001-Imports` | 1 |
| `002-IdealCompactAssemblyTarget` | 0 |
| `003-IdealAmbientRelationTarget` | 0 |
| `004-IdealAmbientLocalizationTarget` | 0 |
| `005-Imports` | 0 |
| `006-ReviewSurface` | 0 |

A read-only inventory command also encountered a missing `top_down_skeleton/source/*.lean` glob; the current Section10 skeleton was then read at the worker's actual scope. This was not a Lean build or an environment change.

## Integrity and boundaries

The target source bytes are frozen in `TARGET_FREEZE.sha256`. Final statement sources, official snapshots, logs, environment hashes and objects match their receipts. `SHA256SUMS` hashes every scope file except itself, including this handoff, all evidence and the prepared environment. Its self-exclusion avoids a circular hash requirement.

No write occurred outside this new scope; the accepted C′ scope and all lead/integration/reference sources remained read-only. No Git state change, sub-agent, install, dependency rebuild, toolchain/configuration edit or session control occurred. No mathematical producer, axiom or admitted theorem was added.

Key final file hashes:

| File | SHA-256 |
|---|---|
| `source/IdealAmbientLocalizationTarget.lean` | `033fb046700312d8aaa61904306236a8554f22d4f7c0f6aedfee1310e23d0f41` |
| `source/IdealAmbientRelationTarget.lean` | `7360ee19bdeedc5905e1989cfd527779db5ace8a8ced54afaeb9a6a642f358a6` |
| `source/IdealCompactAssemblyTarget.lean` | `8f68c4b8d786a326d55cd506e570cec04d81f0e73ad46e849ffa0486a8b4696c` |
| `SPEC.md` | `17fa578f02ce89e829a04a2864ca29dc5df7866374c8eac0a50c2872e8c1ef11` |
| `PROOF_DAG.md` | `e0ef064a8e3fc0b04cbffca0beb57ddf8ad3c8d529b766d4dd09f36d8a8ae662` |
| `TARGET_FREEZE.sha256` | `a2ae890aa1b4074d526bd01182e50a206730daa9bcf8a8a68f4ac3b038b31521` |
| `SOURCE_REFERENCES.json` | `bcb6c0a6071aff668ccc7aa2ce01a26c07c772a9bcd0d566d2fc6773188a4974` |
| `VALIDATION.json` | `52bc2018ec0e2d041d89c44ebe450e84829cea530b21a6165b60be3ea2d6c673` |
