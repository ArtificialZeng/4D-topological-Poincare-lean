# LEAD-CL-SMOOTH-STAGE handoff

2026-11-13. Status: **DELIVERED AS DESIGN PLUS PROVED REDUCTION. `SmoothStage` IS NOT CONSTRUCTED.**
Author-verified only. The original theorem `poincare_4d_topological` is INCOMPLETE. The lead keeps all route
decisions. Read `REPORT.md` first, then `PLAN.md`, then `PROOF_DAG.md`.

## Status per deliverable

| # | Deliverable | Status |
|---|---|---|
| 1 | Satisfiability of the frozen `SmoothStage T m` | ANSWERED, ARGUED: satisfiable as far as I can determine; no obstruction found, no construction. `blockSrc i` contains no boundary or corner point (compiled: block interiors are open in the Stage and miss `blockBoundary`). No refutation, no revision; `SmoothStageR4Target.lean` was NOT written. |
| 2 | Reduction design and freeze | DONE with one change of shape: every seam statement is relative to an off-seam structure `StageBase`, because seam neighbourhoods meet the rest of the atlas in boundary points. Frozen: `StageBase`, `SeamCollar` (explicit `U = Γ '' seamModel δ ε`, child formula complete), `RoundedSeam`, `singleSeamRoundingTarget`, `stageBaseTarget`, `smoothStageOfSeamsTarget`. PARTIAL: the parent inclusion is given by formulas for `‖ζ‖ < δ` (three existing exact pieces) and only by an ARGUED proposal past the rim. Sanity: combinatorial inputs inhabited for the unary tree; NO inhabitant of `StageBase`/`SeamCollar`/`RoundedSeam`. |
| 3 | Prove what is bounded | DONE: `smoothStage_of_seams : smoothStageOfSeamsTarget` proved (148 lines plus 621 lines of suppliers of this scope). `PROOF_DAG.md` covers the two open targets (estimates 1100–1600 and 3200–5700 lines). |
| 4 | Audit, report, handoff | DONE: `SmoothStageAudit` official exit 0. |

## Official builds (all exit 0, no warning, none failed)

| Receipt | Module | Exit | Peak RSS (KiB) |
|---|---|---|---|
| `build/StageInterior-001.json` | StageInterior | 0 | 4,090,960 |
| `build/ChartFamily-001.json` | ChartFamily | 0 | 4,123,968 |
| `build/CanonCharts-001.json` | CanonCharts | 0 | 4,118,976 |
| `build/SmoothStageTargets-001.json` | SmoothStageTargets (FROZEN) | 0 | 4,078,016 |
| `build/SmoothStageReduction-001.json` | SmoothStageReduction | 0 | 4,092,640 |
| `build/SmoothStageSanity-001.json` | SmoothStageSanity | 0 | 4,032,704 |
| `build/SmoothStageAudit-001.json` | SmoothStageAudit | 0 | 4,746,848 |

Audit output: `SMOOTH_STAGE_OWNED 278; THEOREMS 160; CLOSURE 81612; AXIOMS #[propext, Quot.sound,
Classical.choice]`.

## Probes (dev/probe/runs; 001 was prepared before this work)

| Runs | Exit | Meaning |
|---|---|---|
| 002, 003, 011 Scratch | 1 | name lookups; each ended on one unknown identifier |
| 004–006 StageInterior | 1 | namespace ambiguity, two proof-term fixes |
| 007 StageInterior, 008–009 ChartFamily, 010 CanonCharts, 012–013 SmoothStageTargets, 014 SmoothStageReduction, 015 SmoothStageSanity | 0 | final sources (the official sources are these files) |
| 016 FalseVariant | 1 | DELIBERATE: the false variant is rejected; its negation `false_variant_refuted` is official |
| 017–022 SmoothStageAudit | 1 | audit rules too strict for auto-generated constants; fixed one by one |
| 023 SmoothStageAudit | 0 | final audit |
| 024, 025 AuditNeg | 1 | failed for the wrong reason (elaboration) |
| 026 AuditNeg | 1 | INTENDED: the closure walk rejects `sorryAx`; contains a `sorry` and is not a deliverable |

## What the next worker needs to know

1. Do not hand out "round one seam" with only `T, m, d, w` as inputs. It cannot be assembled (REPORT section 1).
2. `singleSeamRoundingTarget` is tree-free calculus on `seamModel`; PROOF_DAG S1, S2, S6 suit a weaker prover.
3. `stageBaseTarget` carries all geometry. Its hardest leaf is the parent collar past the rim (PROOF_DAG A2,
   A3). The formula with `D̃` in PLAN 2.2 is a proposal; check it by a probe before freezing anything on it.
4. `SeamCollar` has no instance. Before any long proof of `singleSeamRoundingTarget`, compile at least the
   outside-arc part of a collar for the unary tree against the frozen fields.
5. `ThreeStageSmoothAtlas.childCoord`, `parentCoord`, `collarReal`, `jParent` are not on this scope's
   `LEAN_PATH`. A worker on A2 needs an environment that adds
   `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_three_stage_smooth_atlas/objects`.

## Scope

All writes are inside this directory. No Git state change, no install, no network, no sub-agent. No `sorry`,
`admit`, `unsafe`, `partial`, `implemented_by`, `native_decide` or new axiom in `source/`; the only `sorry` is in
the negative probe `dev/probe/AuditNeg.lean`.

## SHA-256

| File | SHA-256 |
|---|---|
| `PLAN.md` | `2cffb064a01250f649af3c17ca4e4322dc045535dfdd184aededc1a49d058f0e` |
| `PROOF_DAG.md` | `65b9c55285a646e058f72b4c88e294ad39040fc91adb96ab5a47c3bea5c729e7` |
| `REPORT.md` | `08de5523042720cdb965115a738960d2fc375d0a33b083a6d6e05d3fff6364da` |
| `TARGET_FREEZE.sha256` | `a1220decd0aff92718e641aafb8664b9a2bf438c09d15174792e6bf8ae906bc1` |
| `build/CanonCharts-001.json` | `1edcb370caa63cbf91c7bb6f4e772d935967cdc3cc2cea86b5974f7531e7eaba` |
| `build/ChartFamily-001.json` | `4adc56fdd41bdcb599c1bebbd30528774744ab34fa1361d770b3d321bffc6f64` |
| `build/SmoothStageAudit-001.json` | `705a677b8b2a26e8872d3e87dbdc38115ec2bd11b3eb24065ff4e498b7ea3747` |
| `build/SmoothStageReduction-001.json` | `cef3347f354d5f3925d5fc311b2a33042639ee602e7eb2a18d25359a86dddb6f` |
| `build/SmoothStageSanity-001.json` | `aa61a627ccb3afa1ee32735a1d96675a788e1203c0d57803ee5fa5f9886f2bab` |
| `build/SmoothStageTargets-001.json` | `b229a839ff3f3d9c2ea64391c299859e828664e2aa625a966667c2c8a5dfa79c` |
| `build/StageInterior-001.json` | `333c9e76abad6a5d7b52b25b9a9609b47bc894cd41f28c42c0e757a640b02ac2` |
| `dev/probe/AuditNeg.lean` | `af49004497436a79c92916229946d48da125dc249c1780eba2ca6c4bfbfc6574` |
| `dev/probe/FalseVariant.lean` | `122ac8eef1711b831bea03bfbb7f9b8166449adba2c768b9b9bfd13a604303af` |
| `objects/CanonCharts.olean` | `04fcbbe3f9c2539307d1073f3cb9e76b555a235bf086403c6236d4a41a6f1bf4` |
| `objects/ChartFamily.olean` | `edd48e747f47270c58f8567a54860f9d70aef6e628542423dd7d3fadf2657944` |
| `objects/SmoothStageAudit.olean` | `c961a3012cbc7746e3b484490a67d219d543ad12af21498d4b8a2e826f7af6f4` |
| `objects/SmoothStageReduction.olean` | `8ec8e5d32ec921ae38e76a1842a3a53e479a5b653a4f450a77b49e004355689a` |
| `objects/SmoothStageSanity.olean` | `e1301a0cf845f3a3d495f7b350d198c867a3b1c3c040520d90b2fd88e3f30af0` |
| `objects/SmoothStageTargets.olean` | `24b3968ef06269925dc6a9737d3baefbe9522df59ee459743198f97c850bf9cc` |
| `objects/StageInterior.olean` | `a2aad9f5daa05251fc733603376d9f858451bbbc02862abaa4ee958a786902b8` |
| `source/CanonCharts.lean` | `40ebd6c61bf49ebe6f7cc7a992bdf7acb4cb7bf7249e26d1491aa7e109dac83e` |
| `source/ChartFamily.lean` | `8d210e86c4372492dc03928c0e22ae0900a58be0ac4e50ec2c74f595e730306f` |
| `source/SmoothStageAudit.lean` | `87dccab736bd8f8ff348617730ed1f3891bde37e5c8558976e618123bd995fdf` |
| `source/SmoothStageReduction.lean` | `754de0f95cd8df626f67ed1161dcdd4150813754a77fd8065ce92c1b9d1b3601` |
| `source/SmoothStageSanity.lean` | `48649aa215ab23e5d943430d8096eedb3fd04c09d7604af60ec9a5b2d54b4b3f` |
| `source/SmoothStageTargets.lean` | `0abd07d29f710607942ea9018d942d5cb54c93ef1f4ce5121ae3815a6da2bacd` |
| `source/StageInterior.lean` | `384a448017eaf194c60d21f670b2d3787a9e89a796344a314fa59967aac6b46c` |
