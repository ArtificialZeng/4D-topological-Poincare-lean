# Compile and axiom receipt 22 — WhiteheadUpperDiagonal.lean, checkpoint 2 terminal (CL-TAGGED-UPPER-DIAGONAL-CONSUMER)

- Source: `research/git_claude/shrinking/WhiteheadUpperDiagonal.lean`, 391 lines, sha256
  `ba85efdaf9945390c9a488e982d12014f680bccae4489518b24a0ecf0358c41b`, 32 theorems.
- It extends checkpoint 1 (`31755733`) and checkpoint 2(a) (`298030ac`); their declarations are unchanged.
- Imports:
  - frozen `WhiteheadTaggedRelevel` (`5c819b3b`);
  - DeepSeek's DS063 `CompactRadialClearance`, read-only. Its object is
    `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-063-compact-radial-clearance/objects/CompactRadialClearance.olean`,
    built by the host from source sha256 `fc2e27817266b5559c74d428a5563d74df120d3a8553c798eccbf7b53b22f178`. That is
    DeepSeek's proof with the scoped one-line host name repair recorded in `HOST_REPAIR.md`. Its build was exit 0, and
    both DS063 theorems are on the standard axioms.
- Compiler: official Lean 4.35.0 with `-DautoImplicit=false -DmaxHeartbeats=8000000`, via the new script
  `leancheck-upper-diagonal-path.sh`. Its `LEAN_PATH` is the receipt-15 path followed by the DS063 objects. Result: exit
  0, empty output.
  - A scratch draft, compiled to scratch objects against the same DS063 signature, flagged only a `haveI` style note.
    It was fixed (`have`) before this build.
- Control: a copy whose final clearance step is replaced fails with an error and exit 1.
- Axioms (`AxCheckWUD.lean.txt`, output `axioms-run-22.txt`): 44 entries, each exactly
  `[propext, Classical.choice, Quot.sound]`. They cover every theorem and definition of the module, the three
  contracts and their proofs, and DS063's `exists_finite_uniform_radial_clearance`. There is no `sorryAx`, and the
  source contains no `sorry`, `admit` or `axiom`.
- New declarations:
  - `isClosed_rotStage`;
  - `exists_finite_layer_clearance`. The DS063 hypotheses are discharged by actual geometry: compactness of the
    placed disks, closed stages and closed gaps, continuity of the coordinate maps, and `havoid` from
    `placedDisk_disjoint_futureUpperBoxes`. The radius is not assumed.
  - `exists_tagged_upper_diagonal_clearance`, and `UpperDiagonal.checkpoint2 : UpperDiagonal.Checkpoint2` (contract
    verbatim, with `I : Type`).
