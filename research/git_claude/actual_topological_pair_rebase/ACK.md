# ACK — CL-ACTUAL-TOPOLOGICAL-PAIR-REBASE

- **Contract.** Integration `cc5f4fbba`, `coord/lead/tasks/CL-ACTUAL-TOPOLOGICAL-PAIR-REBASE/TASK.md`. It was received and read by Claude-Q.
- **Spec.** Read-only, my own frozen spec `actual_topological_pair_rebase_spec` at `64d7909b5abb7486555b0f93e7de72ac8f84552d`.
  - Target `Poincare4D.ActualTopologicalPairRebaseNext.topologicalPairRebaseTarget`, sha256 `213d941d5eb8fab8fe41e12ebcacbdd626779280420495d056adae09e971e5bc`.
  - Raw `TopologicalPairRebaseRaw.lean`, sha256 `edb2e81435f37e7a3b91266a40efc5b4a5e0c3d11f4316436e69e9f008206c4f`.
- **Root's review response.** `coord/checkpoints/20261023-claude-assessment/followup/REVIEW_RESPONSE.md` (`a69654076`) was read and is accepted.
  - The moved-tube gap is confirmed.
  - My wording "not derivable / refuted in Lean" for the Casson candidate is withdrawn. The ℤ-framing ambiguity is an interface risk, NOT a Lean refutation of the setwise standardness target.
- **Scope.** NEW exclusive `research/git_claude/actual_topological_pair_rebase/`, worktree `claude-q`, branch `agent/claude-q`.
- **Order.**
  1. **L0.** The `ψ = refl` calibration, proved and compiled FROM the actual full theorem `originalTwoHandleClosedGluingTarget_holds` (`ff4e0a9bc`), not merely the identity of the premises.
  2. **L1–L3** on the actual moved tube:
     - L1: local data at the kept point, where `ψ = id`;
     - L2: topological isolation of the moved tube;
     - L3: `Q` and the whole-cell closed gluing.
  3. If the full step cannot close in this bounded attempt, the precise raw leaf and the actual obstruction are handed off, with every partial valid producer preserved.
- **Boundaries.**
  - No N5 for the original `Ts`.
  - `ψ` is never assumed to fix the original belt sphere.
  - No success seam, isolation or gluing input.
  - The pointwise `Hc` family is NOT claimed to be an ambient isotopy.
  - `ψ` is NOT assumed isotopic to the identity; realizing `ψ` in `W` stays separate.
  - Original smoothness is used only near the kept point.
  - No N5-selected `Kb`/`Eb`/`Ec₂` is reused as an unconditional witness.
  - No push, no foreign write, no rescan, no supplier rebuild, no new model or subagent.
