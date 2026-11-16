# B7A final handoff — 2026-11-16

Lead: Claude. Task: LEAD-CX-ROW4-B7A. Status: ALL SIX ITEMS COMPLETED;
tree/topological half proved, exact smooth-input reduction compiled and audited.
No unconditional smooth-stage producer or full subTowerTarget is claimed.

## Results and checkpoints

1. PLAN.md: complete field-by-field supplier plan, finite-fiber tree and actual
   nodeEmbedding construction, inspected library constructors and seam issue.
2. B7ATree: LevelTree above the root port; vertex/port fiber equivalences;
   exact signs, kink counts, root, children and child-count data proved.
3. B7AMap: exact blockwise continuous inclusion, injectivity, IsEmbedding,
   and range = frozen branchSet proved without new smooth assumptions.
4. B7ASpines: BOTH spine_eq and root_eq proved. The canonical spines restrict
   the original pinned spines; no frozen field was changed or weakened.
5. B7AReduce: original nonterminal counts and calibration, canonical spines,
   pin, and all topological fields supplied. The only residual named input is
   SubTowerSmoothInput G a, with exactly the following two fields:
   - smoothStage : SmoothStage (tree Q a) m;
   - smooth : SmoothEmbedding4 (into Q a m), for that smoothStage.charts and
     G.smoothStage.charts.
   subTower_of_smoothInput G hp a has type
   SubTowerSmoothInput G a → Nonempty (SubTower G a).
   hp : BlockPin G is the ORIGINAL frozen target premise, not a new input.
   subTowerTarget_of_smoothInput gives the exact frozen family conclusion.
6. B7AAudit: throwing gate passed. REPORT.md explains the geometry, limitations,
   provenance and audit scope, and includes a standalone 44-line Mathlib-level
   fiber/sigma equivalence with exact statement, proof and hints for a weaker
   prover. The isolated snippet passed probe 037 (not an official module).

## Official builds (one attempt each; no failed official attempts)

| Module | Receipt | Exit |
|---|---|---|
| B7ATree | build/B7ATree-001.json | 0 |
| B7AMap | build/B7AMap-001.json | 0 |
| B7ASpines | build/B7ASpines-001.json | 0 |
| B7AReduce | build/B7AReduce-001.json | 0 |
| B7AAudit | build/B7AAudit-001.json | 0 |

All were probed before official builds. Final probes: tree 005, map 009,
spines 034, reduction 035, audit 038, all exit 0. Failed development probes
are retained; probes 029/030 were deliberately terminated during elaboration
localization. They are not successful proof evidence. No official strike was
spent on them. Peak official RSS: 4,750,304 KiB, below 8 GiB. All official
builds completed below the configured 240-second limit.

Audit: 117 owned declarations, 86 theorems, dependency closure of 81,586.
Allowed transitive axioms only: propext, Classical.choice, Quot.sound.
Owned safety/partial/implemented-by flags checked; recursive auxiliary and
sorryAx names rejected by the dependency scan; exact two input fields checked.
Frozen R4DStatements hash verified:
25b5ce6751e65bd6fd5eebb92639abeb5d0872f78819d1c9ba9637317ee335a7.
B7A_MANIFEST.json records receipt paths and current source/object hashes;
all five current sources, snapshots, objects and logs were checked against
their official receipts after completion.

## Lead's next obligation

Produce the two smooth input fields for the SAME fixed subtree and inclusion.
No additional topology, pin, root or spine hypothesis remains in this reduction.
Do not interpret the conditional reduction as unconditional B7a existence or
as an inhabitant of GeometricTower. Independent acceptance remains with Claude.

All implementation/artifact writes stayed in this B7A directory. No Git state
changes, dependency rebuilds, installs, environment edits, subagents, network,
or frozen statement edits were used. No other task was dispatched.
