# Compile and axiom receipt 16 — WhiteheadRotatedRelevel.lean, one-depth refinement of `deb52808`

- Source: `research/git_claude/shrinking/WhiteheadRotatedRelevel.lean`, 755 lines,
  sha256 `009c83423850b7415b69e69d6d29578812163fd5ec3e9664f3dfcc4308f12aaa`.
- Relationship to `deb52808` (receipt 15): the same module, the same 38 theorems and the same three audited
  definitions. Only the gap depth is raised by one, which is the refinement offered in note `9b636269`. The diff
  has 8 insertions and 7 deletions:
  - `StageInv k q`: the level balls avoid closed gaps of depth `≤ k + q + 1`. It was `≤ k + q`.
  - `exists_stage_step`: the new gap-free radii come from `exists_ball_avoiding_gaps … (k + q + 3)`. It was
    `k + q + 2`.
  - `exists_rotated_subinduction`, base exits: `exists_ball_avoiding_gaps hl (k + 2)` and `hr (k + 2)`. It was
    `k + 1`.
  - `exists_rotated_subinduction`, conclusion: a hatch point in `rotStage (j + 1)` has level outside every closed
    gap `e` with `e.length ≤ v.length + j + 1`. It was `≤ v.length + j`.
  - Docstring updated.

  All other conclusions are unchanged: `W`, the exits, `κ`-closeness, agreement off the hatch interiors, the
  truncated edge, the clasp, the embedded lift, the flat 2-cell, the open-box disjointness and the limit
  injectivity. No proof script changed besides these numerals; the step sizes, `κ` and `η` needed no change.
- Compiler: official Lean 4.35.0 with `-DautoImplicit=false -DmaxHeartbeats=8000000`, run through
  `leancheck-combined-path.sh`. The `LEAN_PATH` and imports are unchanged from receipt 15. Result: exit 0 with empty
  output, so no error and no warning.
- Axioms: the same 41 `#print axioms` lines (`AxCheckWRR.lean.txt`, output `axioms-run-16.txt`) give 41 entries,
  each exactly `[propext, Classical.choice, Quot.sound]`. There is no `sorryAx`, and the source contains no `sorry`,
  `admit` or `axiom`.
- Meaning, with `|v| = k - 1` and `m = k + j`: a hatch point surviving to rotated stage `m - k + 1` has level outside
  every closed gap of depth `≤ m`. That is Freedman's (1), avoid `𝔅_m`, which concerns depth `≤ m - 1`, plus one
  extra depth of room for later disks.
- Not claimed: multi-disk families, signed or ramified design, radial coherence, the Casson pair, or anything
  about the Poincaré theorem.
