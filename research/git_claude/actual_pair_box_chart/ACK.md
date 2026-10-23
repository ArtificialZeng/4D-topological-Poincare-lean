# ACK — CL-ACTUAL-PAIR-BOX-CHART

- Contract: `/Users/zeng/Lean4D-worktrees/integration/coord/lead/tasks/CL-ACTUAL-PAIR-BOX-CHART/TASK.md`, integration
  `b2fe62736`, as relayed by the user on 2026-10-23.
- Owner: Claude-Q, in the same Desktop session. Worktree `/Users/zeng/Lean4D-worktrees/claude-q`, branch `agent/claude-q`.
- NEW exclusive scope: `research/git_claude/actual_pair_box_chart/`.
- Dependency: LB-2 (freeze `cbeb05a6a`, proof `a7f85f435`, handoff `6fb72b59f`). The bounded non-author review of LB-2
  does not block this task unless it reports a concrete defect.

Scope:
- A successor of the frozen LB-2 target, on the SAME telescope, premises and witnesses.
- The new chart is placed inside the GIVEN-`Ψ` branch, under the SAME `M`, `Mres`, `Φψ`, `G`.
- The lower data is placed through the SAME realization: `jlow x = Φψ (adjunctionLower (C₂.lowerCopy x))`. The literal
  `Zlow` of the original `W` is NOT united with the moved cells.
- `Z = jlow (Zlow) ∪ range j₂ ∪ range j₃`, where `j₂`, `j₃` are EXACTLY `G`'s two source maps.
- `ΨZ : Z ≃ₜ BOX ∪ H2 ∪ H3`, extending `Ψlow` on `jlow`, `φ2 ∘ Ec₂ ∘ Dtwo.sourceEquiv` on `j₂`, and
  `φ3 ∘ Ec₃ ∘ Dthree.sourceEquiv` on `j₃`, on EVERY complete original parameter; `IsCompact Z`; exact intersections.
- Deliverables: frozen Target, raw consumer and input inhabitance, then the proof, the projection back onto frozen
  LB-2, and a handoff.

Not claimed: the restriction of `cp3`, its conjugation or identity extension, cancellation, the product, the original
theorem. Those stay an explicit next task.

Discipline: no push, no new agents (the contract forbids them, so no multi-agent workflow is used), no account, API
or permission change, no whole-repository rescan; only this scope is written.
