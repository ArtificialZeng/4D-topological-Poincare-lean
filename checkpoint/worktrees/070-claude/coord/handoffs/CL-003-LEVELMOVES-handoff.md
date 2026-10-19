# CL-003-LEVELMOVES handoff — Theorem 7.4: the moves of the level model

Author: Claude (Desktop Code session, Fable 5.1), branch `agent/claude`. Date 2026-10-18 (17:05Z).

| item | value |
|---|---|
| commit (candidate) | `cc6291c740f1f82ee069dd20a14874684cfc010f` (Lean file + evidence + contract only) |
| base | `38d7a7940fca2502547b599f2df63102e6f74563` |
| contract | `coord/tasks/CL-003-LEVELMOVES.md` |
| inbox envelope | `coord/orchestrator/inbox/CL-003-LEVELMOVES.json` |
| gate | `coord/milestones/CL-003-LEVELMOVES/20261018T160408Z/` — `AUTHOR_KERNEL_PASS_PENDING_PEER`, 538 owned declarations over the import closure, axioms ⊆ {`propext`, `Classical.choice`, `Quot.sound`}, zero diagnostics |

## Content

`LevelMoves.lean`: Freedman's "lift followed by a twist" (p. 423, Diagram 7.4) as explicit homeomorphisms of the model
with explicit inverses. `levelLift B s` shears the level coordinate by `s · b (θ, w)` with a piecewise-linear taper
(`tap`/`tapInv`) so that it is supported in the model torus; `dehnShear m` is the circle shear with angle `m · y₁`
linear in the level (the non-uniform taper of Freedman's twist); `levelBoxShrink` is `boxShrink` on `(θ, w)` with the
level untouched, with iterates and `exists_levelBoxShrinkIter_small`. Deps: TWISTS, BOXSHRINK-2, MOVETOOLS, UNCLASP,
STDSTAGES (all MERGED); independent of LEVELCRIT. Consumer: the `LevelMoveData` instance (CL-003-LEVELUNCLASP) for
the standard level-clasped loop (CL-003-LEVELMODEL, next), feeding `nearHomeomorphism_of_levelWhiteheadStages`.

## Verification and pipeline (17:05Z)

- Gate over the 10-module closure (WhiteheadModel … StandardStages, LevelMoves): `AUTHOR_KERNEL_PASS_PENDING_PEER`,
  538 owned declarations, standard three axioms, zero diagnostics. Merge probe on integration: OK (new files only).
- Orchestrator 15:56Z: **RELUNCLASP and RELSTAGES MERGED** ("conflict-free exact assembled tree passed kernel gate and
  fast-forwarded") — Lemma 8.1's model side is on integration. ASSEMBLY81 and LEVELCRIT SUBMITTED, reviews pending.
- Next: CL-003-LEVELMODEL (the standard level-clasped loop in `Real.Angle × ℂ`, its tube, the bump at one hook, and
  the `Good`-type lemma that lift + twist put every level set of the tube into the open 3-dimensional box), then
  CL-003-LEVELUNCLASP (the `LevelMoveData` instance).
