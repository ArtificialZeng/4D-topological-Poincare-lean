# Compile and axiom receipt 20 — WhiteheadUpperDiagonal.lean, checkpoint 1 (CL-TAGGED-UPPER-DIAGONAL-CONSUMER)

- Source: `research/git_claude/shrinking/WhiteheadUpperDiagonal.lean`, 219 lines, sha256
  `7b7f96e7a8bdace6616444c50f8f96130908d99b8c5c7d0dd62f90e0b1d9ec51`. It has 20 theorems, the packet definitions
  (`spatialParent`, `parentLift`, `upperBox`, `futureUpperBoxes`, `radialThickening`, `placedDisk`, `TaggedOutput`),
  the helper `radialEmbed`, the contract `UpperDiagonal.Checkpoint1` (verbatim from `TypeSmoke.lean`) and its proof
  `UpperDiagonal.checkpoint1`.
- Packet: `coord/dispatch/tagged-height-next/` (integration `da9dff16`). Import: frozen `WhiteheadTaggedRelevel`
  (`5c819b3b`). No earlier file was edited.
- Compiler: official Lean 4.35.0 with `-DautoImplicit=false -DmaxHeartbeats=8000000`, via
  `leancheck-combined-path.sh`. Result: exit 0, empty output.
  - One repair before success: `rotStage 1 = tubeChart '' stageT` is the theorem `rotStage_one`, not a definitional
    equality, so it is rewritten explicitly.
- Control: a copy with clause 3's proof replaced by `Iff.rfl` fails with an error and exit 1.
- Axioms (`AxCheckWUD1.lean.txt`, output `axioms-run-20.txt`): 29 entries, each exactly
  `[propext, Classical.choice, Quot.sound]`. There is no `sorryAx`, and the source contains no `sorry`, `admit` or
  `axiom`.
- The five clauses:
  - `injOn_spatialParent`;
  - `rotStage_add`;
  - `spatialParent_mem_rotStage_iff`;
  - `truncDisk_stage_cases`: whole retained disk, boundary alternative kept;
  - `isCompact_upperBox`.

  Continuity of the iterates uses `continuousOn_rotChart`, the actual source restriction of `tubeChart` composed with
  `rotSrc`. No global continuity of `rotChart` is assumed.
