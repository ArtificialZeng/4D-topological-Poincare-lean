# LEAD-CX-STAGE-BASE-A5, continuation 9 (lead: Claude, 2026-11-16): boundary cases by the existing shape-compatibility lemmas

Restart after the 2026-11-14 checkpoint. Accepted (gate `AcceptStageBaseA5ShapesWIP`): your six `SBA5R4Shape*` modules. Same scope, boundaries,
prefix `SBA5`, output cap 8 KB, probe first, strikes = official builds. The three case targets have now been open for three submissions.
## Lead's diagnosis (read it, check it, record agreement or the exact disagreement in `PLAN9.md`)
- Do NOT look for an index of `e` in the certified atlas: `A1Shape sign e` is an arbitrary chart of one of five literal shapes, and the atlas is
  existential, so `e` need not be one of its charts. The "shape index identification" of continuation 8 is not needed and is false in general.
- `HasCommonBoundaryChart P τ e x` asks for a block chart `c` with `Compat (rawParentChart P τ) c` and `Compat c e`. Choose `c` as an explicit
  LITERAL chart of one fixed shape per case: cone case — the port chart of port `(k, j)` (your `common_from_port_coordinates`); outside case —
  an outside-coordinates chart (`common_from_outside_coordinates`); local case — the plumbing chart of tube `k`.
- `Compat c e` for an arbitrary `A1Shape` chart `e` ALREADY EXISTS as lemma families with arbitrary parameters in the A1 proof scope
  `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_stage_base_blocks/source` (on your path; grep `_compat`):
  `normalChart_compat`, `plumbingChart_compat`, `plumbingChart_same_compat`, `plumbingChart_outside_compat`, `plumbingChart_port_compat`,
  `plumbingChart_port_same_compat`, `plumbingChart_disk_compat`, `portChart_all_compat`, `portChart_normal_compat`, `portChart_outer_compat`,
  `portChart_rim_compat`, `port_outside_compat`, `outside_coordinates_compat` (generic in `{e e' : Chart sign}`), `rootOuterChart_compat`,
  `rootOuterChart_normal_compat`, `rootRimChart_compat`, `rootRimChart_normal_compat`, `rootRimChart_outer_compat`, `blockPatch_compat`,
  `baseChart_compat`. So: `rcases` the five disjuncts of `A1Shape sign e` and apply the matching lemma (read each lemma's hypotheses on the
  parameters; use `Compat` symmetry where the order differs).
## Items
1. `SBA5R4CompatShapes`: three lemmas `port_compat_shape`, `outside_compat_shape`, `plumbing_compat_shape`: the chosen model chart is `Compat`
   with every `A1Shape` chart (five cases each, by the lemmas above). If a case has no lemma, list it exactly (shapes, parameters) and prove it
   in a separate small module or report it.
2. `SBA5R4CaseCone`, `SBA5R4CaseOutside`, `SBA5R4CaseLocal`: the three frozen case targets, with `Compat (rawParentChart P τ) c` from your
   accepted neighbourhood formulas/inverses (`SBA5R4BoundaryCone`, `…Outside`, `…Local`, `SBA5R4JunctionInverse`, phase-chart compatibility).
3. `SBA5R4Close`: `smoothStage_of_A2certified : pcollA2CertifiedTargetR2 → smoothStageTarget`. Audit `SBA5AuditR4e`, `REPORT.md`, `HANDOFF.md`.
Final message (≤ 20 lines): status per case, official exit codes, exact hypothesis list of the final theorem, `HANDOFF.md` path.
