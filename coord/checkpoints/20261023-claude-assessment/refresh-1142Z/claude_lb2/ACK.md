# ACK — CL-ACTUAL-PAIR-LOWER-BLOCK (LB-2), started per user instruction

- Basis: the user's instruction of 2026-10-23: "Start LB-2 (the lower block): freeze the target first in a new
  scope, building Zlow from the explicit C₂ chart and the pulled-down ψ-moved tube; escalate if a topological
  regular-neighbourhood theorem turns out to be required."
- Contract text: my assessment `930510eb0` §2 item 2, with erratum `29c640ea5`. There is no root `TASK.md`; root may
  re-scope.
- Owner: Claude-Q. Worktree `/Users/zeng/Lean4D-worktrees/claude-q`, branch `agent/claude-q`.
- NEW scope: `research/git_claude/actual_pair_lower_block/`.
- Dependency: LB-1 (freeze `a8267d87b`, proof `ac875fc56`, handoff `cfd3239f6`), whole3 (freeze `85a83d0aa`, proof
  `e46436ec3`). Only my own scopes are read; nothing outside this scope is written.

Scope:
- A successor of the frozen LB-1 target, on the SAME telescope and premises.
- ONE new conjunct inside LB-1's `Gl` scope, conditional on ONE further explicit premise on the ORIGINAL data: the
  window of width `η₂` below `c₂` is regular (`AdjacentGap U g f₀ f₁ (c₂ - η₂) c₂`). Under it:
  - both literal pieces of LB-1's `Lconf` lie on the top level `c₂ − δ₂` of the ORIGINAL lower set;
  - the lower block `Zlow ⊆ C₂.lowerSet`, with `Ψlow : Zlow ≃ₜ BOX` extending LB-1's `Gl`. It is the literal
    downward collar of `Lconf` along ONE produced original band flow, with a level law and a frontier (openness) law.
- Two RETAINED laws of the SAME `H₂`: ends and deep part. Both come from the SAME strong-N3 call that whole3 already
  replays; LB-1 had discarded them. They are needed because `H₂` is otherwise an unconstrained homeomorphism near
  the ends (see `FREEZE.md`).
- No `Ψ`. The moved singleton and `ψ` stay premises.

Not claimed: the `cp3` transfer, cancellation, the product. No push, no new agent, no account/security change.
