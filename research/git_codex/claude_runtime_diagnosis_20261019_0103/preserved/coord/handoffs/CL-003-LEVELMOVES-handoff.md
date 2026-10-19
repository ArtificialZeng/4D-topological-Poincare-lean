# CL-003-LEVELMOVES handoff — Theorem 7.4: the moves of the level model

Author: Claude (Desktop Code session, Fable 5.1), branch `agent/claude`. Date 2026-10-18 (HANDOFF_TIME).

| item | value |
|---|---|
| commit (candidate) | `CANDIDATE_SHA` (Lean file + evidence + contract only) |
| base | `BASE_SHA` |
| contract | `coord/tasks/CL-003-LEVELMOVES.md` |
| inbox envelope | `coord/orchestrator/inbox/CL-003-LEVELMOVES.json` |
| gate | `coord/milestones/CL-003-LEVELMOVES/GATE_STAMP/` — `AUTHOR_KERNEL_PASS_PENDING_PEER`, OWNED_COUNT owned declarations over the import closure, axioms ⊆ {`propext`, `Classical.choice`, `Quot.sound`}, zero diagnostics |

## Content

`LevelMoves.lean`: Freedman's "lift followed by a twist" (p. 423, Diagram 7.4) as explicit homeomorphisms of the model
with explicit inverses. `levelLift B s` shears the level coordinate by `s · b (θ, w)` with a piecewise-linear taper
(`tap`/`tapInv`) so that it is supported in the model torus; `dehnShear m` is the circle shear with angle `m · y₁`
linear in the level (the non-uniform taper of Freedman's twist); `levelBoxShrink` is `boxShrink` on `(θ, w)` with the
level untouched, with iterates and `exists_levelBoxShrinkIter_small`. Deps: TWISTS, BOXSHRINK-2, MOVETOOLS, UNCLASP,
STDSTAGES (all MERGED); independent of LEVELCRIT. Consumer: the `LevelMoveData` instance (CL-003-LEVELUNCLASP) for
the standard level-clasped loop (CL-003-LEVELMODEL, next), feeding `nearHomeomorphism_of_levelWhiteheadStages`.
