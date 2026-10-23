# ACK — CL-ACTUAL-RELATIVE-CANCELLATION-ASSEMBLY (X3 + X4 final finite consumer)

- Contract: `/Users/zeng/Lean4D-worktrees/integration/coord/lead/tasks/CL-ACTUAL-RELATIVE-CANCELLATION-ASSEMBLY/TASK.md`,
  integration `5fdb5bed5`, as relayed by the user.
- Owner: Claude-Q. Worktree `/Users/zeng/Lean4D-worktrees/claude-q`, branch `agent/claude-q`.
- NEW exclusive scope: `research/git_claude/actual_relative_cancellation_assembly/`. No frozen predecessor scope and no
  root directory is modified; root objects are imported read-only.
- Dependencies:
  - root X4a author checkpoint `b01b7a5e3` (`PairRelativeMain-002`, `PairRelativeTools-002` exit 0, std3). Root's
    whole-owned gate is still pending, and the final assembly gate will record that;
  - my X3 proof `4bc896039` / handoff `a196bec58`, whose generic closed-adjunction-lower tool is reused.

Scope:
- Freeze the ENTIRE original X4a target, retaining every witness and explicit input (`ψ`, the given `Ψ`, `hsingle2`,
  `hsingle3`, the gap).
- In its SAME `hsingle3` branch, add `∃ C : X ≃ₜ C₂.scales.cut.lowerSet` with:
  - the iff for EACH physical end separately (bottom, top);
  - one common deep threshold `d ≤ c₂ − δ₂`, `d ≤ c₃ + b₃/4`, with forward and inverse pointwise fixing below it;
  - one extra pointwise marking law off `Z`.
- Construction: `C = K ≫ E⁻¹`. `K` is X4a's replacement and `E` is the X3-style marked identification, both built on the
  witnesses of THIS ONE X4a call; nothing assumes witnesses from different existence calls are equal.
- End laws: `C₃`/`C₂.ends` with the per-end trace, `L` through retained `r6` and `B₃.ends`, `H₂` through `r7`, and `M`
  fixing the ends.
- Deep law: retained `r8`, `collarDrop_of_le` (existing), `M`'s carrier location `hM5`, `C₃.deep`, and `K`'s threshold.
- It does NOT claim that all boundary points of unequal sublevels are fixed.

Not claimed: Whitney/DET, normalization, arbitrary simultaneous cancellation, infinite Casson, proper cancellation, the
SAME-W product. No push, no new agents or models.
