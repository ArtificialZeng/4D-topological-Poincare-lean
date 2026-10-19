# Compile and axiom receipt 21 — WhiteheadUpperDiagonal.lean, checkpoint 2 part (a): future upper-box avoidance

- Source: `research/git_claude/shrinking/WhiteheadUpperDiagonal.lean`, 301 lines, sha256
  `a9efc02ca2bcd9afae523ec5135319c8d18b84c2345ea7e760065dfade24c588`, 28 theorems.
- It extends checkpoint 1 (`31755733`, receipt 20); checkpoint 1's declarations are unchanged.
- Compiler: official Lean 4.35.0, `leancheck-combined-path.sh`. Result: exit 0, empty output, on the first attempt.
- Axioms (`AxCheckWUD2a.lean.txt`, output `axioms-run-21.txt`): 38 entries, each exactly
  `[propext, Classical.choice, Quot.sound]`. There is no `sorryAx`, and the source contains no `sorry`, `admit` or
  `axiom`.
- New declarations:
  - `placedDisk_disjoint_futureUpperBoxes`, packaged as `UpperDiagonal.futureBoxConsumer :
    UpperDiagonal.FutureBoxConsumer` (contract verbatim). Its hypotheses are exactly the producer's `truncEdge` level
    and the all-depth hatch avoidance; future-box avoidance is not an input.
  - The index step: strip `|v|` parent maps with `spatialParent_mem_rotStage_iff`; local stage
    `j + 1 = m - |v|`; `truncDisk_stage_cases`.
    - Boundary case: `gapCentre v` lies in `closedGap v`, which is disjoint from `closedGap e` (DS045
      `closedGap_pairwise_disjoint`, since `e ≠ v`).
    - Hatch case: `e.length ≤ |v| + j + 1 = m`.
  - `isCompact_placedDisk`, via `continuousOn_parentLift` on the lifted disk, whose spatial part lies in `stageT`.
- Still to come in checkpoint 2: the finite-layer radial clearance and the `Checkpoint2` terminal. They will import
  DeepSeek's DS063 `exists_finite_uniform_radial_clearance` when it is built, not re-prove it.
