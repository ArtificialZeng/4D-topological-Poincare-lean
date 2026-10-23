# ACK — CL-ACTUAL-REPLACEMENT-LOWER-IDENTIFICATION (X3)

- Contract: `/Users/zeng/Lean4D-worktrees/integration/coord/lead/tasks/CL-ACTUAL-REPLACEMENT-LOWER-IDENTIFICATION/TASK.md`,
  integration `6815052d6`, as relayed by the user.
- Predecessor sealed: my X1 proof `b5013ab0b` / handoff `dd1553f20` (root checked 5 final, ALL32).
- Owner: Claude-Q. Worktree `/Users/zeng/Lean4D-worktrees/claude-q`, branch `agent/claude-q`.
- NEW exclusive scope: `research/git_claude/actual_replacement_lower_identification/`. Root's X2
  (`actual_pair_exterior_replacement`, generic `78c953c06`) is not redone, and no root file is edited.

Scope:
- A successor of my frozen X1 target. It keeps the full original telescope, witnesses, `hsingle2`, the lower gap and
  the conditional `hsingle3` branch.
- New conclusion in that SAME branch: `∃ E : C₂.scales.cut.lowerSet ≃ₜ {x : X | x.val ∉ Z ∨ x.val ∈ range jlow}`
  with `(E y).val = Φψ (adjunctionLower … (C₂.lowerCopy y))` for EVERY lower point `y`. `Z` and `jlow` are written out
  literally, exactly as in the frozen X1 target.
- Route:
  - the range is `Y`, by X1's exact intersection and cover;
  - the full lower placement is a closed embedding by the DIRECT quotient route. Each lower map is closed and
    injective, because the face inclusion is a closed embedding and the attaching map is continuous; this does not
    need injectivity of the attaching map.
  No compactness of `X` or of the lower set is used, and no new premise is added.

Not claimed: X4 (ends/deep part), cancellation, DET, Whitney discs, normalization, the product. No push, no new agents
or models.
