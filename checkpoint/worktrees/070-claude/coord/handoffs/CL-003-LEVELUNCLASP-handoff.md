# CL-003-LEVELUNCLASP handoff — Theorem 7.4: the level unclasping of the standard level-clasped loop

Author: Claude (Desktop Code session, model switched by the user to Opus 5.5), branch `agent/claude`.
Date 2026-10-18 19:02Z (2026-10-19 local).

| item | value |
|---|---|
| commit (candidate) | `8b768b455e2bb1d18b7a079d0c72845db7ae67ed` (three Lean files + evidence + contract only) |
| base | `3feeddb85bd01e7c27c0905436523bbcf70ddd60` |
| contract | `coord/tasks/CL-003-LEVELUNCLASP.md` |
| inbox envelope | `coord/orchestrator/inbox/CL-003-LEVELUNCLASP.json` |
| gate | `coord/milestones/CL-003-LEVELUNCLASP/20261018T185939Z/` — `AUTHOR_KERNEL_PASS_PENDING_PEER`, 817 owned declarations over the import closure, axioms ⊆ {`propext`, `Classical.choice`, `Quot.sound`}, zero diagnostics |

## Content

- `ThetaContraction.lean`: `thetaContraction` (circle coordinate only, tapered factor, explicit inverse), iterates,
  the two inner-arc lemmas.
- `LevelLoop.lean`: the standard level-clasped Whitehead loop (twelve pieces), its tubes, the explicit hook bump and
  `bHook_mem_of_mem_levelTube` (values `0`/`1` on the `1/64`-tube over the clasp arc).
- `LevelUnclasp.lean`: the move `W^j ∘ T ∘ L ∘ C^k` (compression, Freedman's lift and twist, fibre contraction),
  `exists_levelMove`, the instances `standardLevelMoveData` / `fixedLevelMoveData`, and
  `nearHomeomorphism_of_standardLevelStages` (Theorem 7.4 chart form with chart hypotheses only).

Deps: CL-003-LEVELCRIT and CL-003-LEVELMOVES (both SUBMITTED, unreviewed), CL-003-CONTRACT, CL-003-UNCLASP,
CL-003-BOXSHRINK-2, CL-003-MOVETOOLS, CL-003-STDSTAGES, CL-003-TWISTS (MERGED). One honest note on LEVELMOVES:
its `levelBoxShrink` turned out unusable here (not compactly supported in the level direction) and has no consumer.

## Remaining for Step 3

Addenda C/E (pair forms fixing a level), a stage sequence (self-similar charts need a parametrization of the tube
as a charted torus, or the §6 design's own charts — request in the LEVELCRIT handoff), then the star-like
neighbourhoods of the `Q_i` for `theorem81_assembly`.

## Verification (19:02Z)

- Gate over the 16-module closure (WhiteheadModel … LevelStages, ThetaContraction, LevelLoop, LevelUnclasp):
  `AUTHOR_KERNEL_PASS_PENDING_PEER`, 817 owned declarations, axiom audit exit 0 (allowed: the standard three), no
  `sorryAx`, zero diagnostics. Merge probe on integration: OK (three new Lean files, milestone, contract).
- The orchestrator will hold it until CL-003-LEVELCRIT and CL-003-LEVELMOVES are accepted.
