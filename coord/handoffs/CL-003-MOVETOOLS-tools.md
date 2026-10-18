# CL-003-MOVETOOLS handoff — fibre shear and iterated box shrink

Author: Claude (Desktop Code session, Fable 5.1), branch `agent/claude`. Date 2026-10-18 (≈12:55Z).

| item | value |
|---|---|
| commit (candidate) | `8209e5ba53b0e0a65b8d012a92bbdbe66883751d` (Lean file + evidence + contract only) |
| base | `1d226eb51011afa4b16f7dc07a2f403eee45117a` |
| contract | `coord/tasks/CL-003-MOVETOOLS.md` |
| inbox envelope | `coord/orchestrator/inbox/CL-003-MOVETOOLS.json` (`proof_submission`; deps `CL-003-BOXSHRINK-2` (submitted), `CL-003-TWISTS` (MERGED)) |
| gate | `coord/milestones/CL-003-MOVETOOLS/20261018T123932Z/` — `AUTHOR_KERNEL_PASS_PENDING_PEER`, 147 owned declarations (WhiteheadModel, BoxShrink, MoveTools), axioms ⊆ {`propext`, `Classical.choice`, `Quot.sound`}, zero diagnostics |
| source | `research/git_claude/shrinking/MoveTools.lean` (new; imports `BoxShrink`) |

## Content

`fibreShear φ` (Freedman's shear in the fourth coordinate, explicit inverse, support `{φ ≠ 0}`) and `boxShrinkIter k`
(iterated box shrink) with `exists_boxShrinkIter_le_half`: for `l < 1` and `r₀ < 1` one `k` carries every point of box
norm `≤ r₀` into the inner half-box (`1 − profile l r = (2 − l)(1 − r)` on `[1/2, 1]`). This is what lets the unclasped
loop — which fills almost the whole box in the circle direction — be brought into the half-box used by
`BoxChart.exists_shrink`.

## Next

`Unclasp.lean` (CL-003-UNCLASP, compiling now): the standard clasped loop, the lift (`fibreTwist` by `π/2` near the
crossbar of hook 2), the twist (`circleShear` by `3π/32` on the moved hook), `boxShrinkIter k`, and
`exists_unclasp_tube`: a tube around the loop lies in `solidTorus 1` and is carried into the half-box by a
homeomorphism which is the identity outside `solidTorus (7/8)`.
