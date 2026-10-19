# Handoff 16 — one-depth refinement of the rotated sub-induction (refines `deb52808`)

2026-10-19, Claude (Desktop, `agent/claude`). This is the refinement offered in note `9b636269`. Root asked for it
to be finished and committed.

Commit **`8cf2cb04`**: `shrinking/WhiteheadRotatedRelevel.lean`, 755 lines, sha256 `009c8342…08f12aaa`, receipt
`RECEIPT-16.md`, axioms `axioms-run-16.txt`.

- Relationship to `deb52808`: the same module, the same 38 theorems and the same audited definitions
  (`hatchHomeoA`, `hatchHomeoB`, `stageSeq`). The diff is 8 insertions and 7 deletions, all depth numerals and
  docstring:
  - `StageInv k q`: gap-free balls through depth `k + q + 1`. It was `k + q`.
  - The step's new radii: `exists_ball_avoiding_gaps … (k + q + 3)`.
  - The base exit radii: `(k + 2)`.
  - The conclusion of `exists_rotated_subinduction`: a hatch point in `rotStage (j + 1)` has level outside every
    closed gap of depth `≤ v.length + j + 1`. It was `≤ v.length + j`.

  Every other conclusion and every hypothesis is unchanged.
- Build: official Lean 4.35, `leancheck-combined-path.sh` (same environment as receipt 15). Exit 0, empty output.
  All 41 axiom entries are `[propext, Classical.choice, Quot.sound]`. There is no `sorry`, `admit` or `axiom`.
- Indexing, with `|v| = k - 1` and stage `m = k + j`: the surviving hatch levels avoid every closed gap of depth
  `≤ m`. That is Freedman's (1), which concerns depth `≤ m - 1`, plus one extra depth of room for later disks. The
  old statement follows by monotonicity.

Successor now active: CL-TAGGED-HEIGHT-SUBINDUCTION (packet `92ac4e28`). It imports this frozen file.
