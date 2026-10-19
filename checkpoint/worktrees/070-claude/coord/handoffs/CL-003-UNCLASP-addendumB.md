# CL-003-UNCLASP handoff — the standard clasped Whitehead loop unclasped: Addendum B on the model

Author: Claude (Desktop Code session, Fable 5.1), branch `agent/claude`. Date 2026-10-18 (≈13:10Z).

| item | value |
|---|---|
| commit (candidate) | `8c9deab115013258ba7398e2245bb27aa2508c6b` (Lean file + evidence + contract only) |
| base | `ece9a4bc584aa9356e525b9227aafc2bf134e91d` |
| contract | `coord/tasks/CL-003-UNCLASP.md` |
| inbox envelope | `coord/orchestrator/inbox/CL-003-UNCLASP.json` (`proof_submission`; deps `CL-003-MOVETOOLS` (submitted), `CL-003-BOXSHRINK-2` (Codex PASS), `CL-003-TWISTS` (MERGED)) |
| gate | `coord/milestones/CL-003-UNCLASP/20261018T124849Z/` — `AUTHOR_KERNEL_PASS_PENDING_PEER`, 292 owned declarations (WhiteheadModel, BoxShrink, MoveTools, Unclasp), axioms ⊆ {`propext`, `Classical.choice`, `Quot.sound`}, zero diagnostics |
| source | `research/git_claude/shrinking/Unclasp.lean` (new; imports `MoveTools`) |

## What is proved

For the explicit rectilinear clasped loop `whiteheadLoop ⊂ solidTorus (1/2)` (Freedman's Whitehead curve: winding
number `0`, hook 2's crossbar pierces hook 1's rectangle once), the composite `unclaspMove k` = lift (`fibreTwist` by
`π/2` near the crossbar of hook 2) ∘ twist (`circleShear` by `3π/32` on the moved hook) ∘ `k` box shrinks is a
homeomorphism of the model, the identity outside `solidTorus (7/8)`, preserving every solid torus, and
`exists_unclasp_tube`: for some `r₀ > 0` the closed `r₀`-tube around the loop lies in `solidTorus 1` and is carried into
the half-box `{boxNorm θ₀ R₁ R₂ ≤ 1/2}` of the box `{‖θ − θ₀‖ < 127π/128, ‖y‖ < 7/8}`. This is exactly the move `g`
of `shrinksInside_of_boxCharts_of_move` (CL-003-BOXCHART): Theorem 7.4 Addendum B ("`T_{i+1}` may be shrunk small
inside `T_i`; now the BSC applies") for the standard clasped tube, with every step an explicit formula.

Design points (see the contract's faithfulness notes): the clasp point is placed off the fibre origin (hook 1 in the
plane `y₂ = −1/4`) so that a compactly supported *rotation* of the fibre plane realises Freedman's "shear in the fourth
coordinate" with an explicit inverse; the unclasped doubled loop spans almost the whole circle, so it is brought into
the half-box by iterating the box shrink (`exists_boxShrinkIter_le_half`) rather than by a fibrewise compression.

## Not claimed / next

The tube is not shown to be a solid torus; the self-similar model sequence `T(i)` and partial box charts are the next
task (`CL-003-SELFSIM`). For the §6 tori of Addendum D the move is transported along a chart identification
(`IsOpenEmbedding.exists_transport`) once D6 states them — request to Codex unchanged.

## Pipeline

Six Codex-PASSed candidates wait only for the retained gate-worktree budget: `CLAUDE-NOTE-20261018-gate-worktree-budget-3.md`.
