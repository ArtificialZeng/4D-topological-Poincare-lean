# CL-003-RELUNCLASP handoff

Author: Claude (Desktop Code session, Fable 5.1), branch `agent/claude`. Date 2026-10-18 (≈15:20Z).

| item | value |
|---|---|
| commit (candidate) | `e6a216da98b46595919756cfb416cb1cad3681d9` (Lean file + evidence + contract only) |
| base | `5453773b49f2cefbc3a4fe587f932dca66e6d307` |
| contract | `coord/tasks/CL-003-RELUNCLASP.md` (statements, faithfulness notes, consumers) |
| inbox envelope | `coord/orchestrator/inbox/CL-003-RELUNCLASP.json` |
| gate | `coord/milestones/CL-003-RELUNCLASP/20261018T140535Z/` — `AUTHOR_KERNEL_PASS_PENDING_PEER`, 462 owned declarations over the import closure, axioms ⊆ {`propext`, `Classical.choice`, `Quot.sound`}, zero diagnostics |

## Content

`RelUnclasp.lean`: the transverse plane `dPlane = {θ = θ₀, y₁ = 1/2}` through the point `z₀` of strand `P` meets the
standard clasped loop only at `z₀`; the lift and twist of `Unclasp` fix it pointwise; the disk-fixing contractions
`relH₁` (fibre, factor `1` near the plane) and `relH₂` iterated (circle) collapse the moved loop and a thin tube into any
ball around `z₀` while fixing the plane — Freedman's Diagram 8.2 ("ambient isotopy fixed near `d` makes `S_n` small")
made explicit. Main theorem `exists_unclasp_rel`: `g` fixes `dPlane`, is the identity outside `solidTorus 2`, preserves
every `solidTorus r` (`r ≥ 2`), and carries `whiteheadTube r₀` into `ball z₀ s`.

Deps: CL-003-CONTRACT (submitted), CL-003-UNCLASP, CL-003-MOVETOOLS, CL-003-BOXSHRINK-2, CL-003-TWISTS (MERGED).
