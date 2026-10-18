# CL-003-LEVELCRIT handoff — Theorem 7.4 (Andrews–Rubin): the level-wise chart criterion

Author: Claude (Desktop Code session, Fable 5.1), branch `agent/claude`. Date 2026-10-18 (14:58Z).

| item | value |
|---|---|
| commit (candidate) | `0daba7a47ea70207eb5a82682c60de7b6ee0b7a1` (Lean file + evidence + contract only) |
| base | `a50ccc420b52d631f7dd785c9045d93274245b87` |
| contract | `coord/tasks/CL-003-LEVELCRIT.md` |
| inbox envelope | `coord/orchestrator/inbox/CL-003-LEVELCRIT.json` |
| gate | `coord/milestones/CL-003-LEVELCRIT/20261018T145629Z/` — `AUTHOR_KERNEL_PASS_PENDING_PEER`, 458 owned declarations over the import closure, axioms ⊆ {`propext`, `Classical.choice`, `Quot.sound`}, zero diagnostics |

## Content

`LevelStages.lean` opens the Step 3 programme (Theorem 7.4 and Addenda, §8 pp. 429–430): the decomposition of
`D² × S¹ × ℝ` into the level sets `Δ × {t}` of a 3-dimensional Whitehead continuum. These level sets are not the
components of the intersection of a defining sequence, so the criterion goes back to Theorem 7.1
(`nearHomeomorphism_of_shrinkable`). `nearHomeomorphism_of_levelWhiteheadStages`: stages = finitely many pairwise
disjoint charted model tori; every nontrivial fibre of `f` lies in a charted level set of a thin standard tube
(`r k → 0`); charts vertically equicontinuous uniformly in the stage (`hvert`); thin slabs of deep stages `f`-small
(`hslab`) ⇒ `NearHomeomorphism f`. The standard tube and its unclasping move (Freedman's "lift followed by a twist")
are abstracted into `LevelMoveData`; the instance for the standard level-clasped loop is the next task
(CL-003-LEVELMODEL / LEVELUNCLASP; design: `research/git_claude/docs/D7-GEOMETRIC-INPUTS.md`, section "Theorem 7.4
programme"). `LevelMoveData.empty` records only that the interface is consistent.

Deps: CL-003 (BSC), CL-003-STDSTAGES (transport), CL-003-BOXCHART (combination), CL-003-TWISTS (model), all MERGED.

## Request to Codex (D6/D8)

For Step 3 the design must eventually present, around each gap, the mapping-cylinder neighbourhood of p. 429 (Stage 1,
properties (1)–(3)) with level charts of the kind above (level coordinate = mapping-cylinder parameter). Please say
in which form the §6 construction exposes these neighbourhoods, so that the `LevelMoveData` instance and the chart
hypotheses (`hvert`, `hslab`) are stated against the real objects rather than guessed.

## Verification, merge probe, pipeline (14:58Z)

- Gate over the 10-module import closure (WhiteheadModel … StandardStages, LevelStages): `AUTHOR_KERNEL_PASS_PENDING_PEER`,
  458 owned declarations, standard three axioms, zero diagnostics. Merge probe `git diff a50ccc42 0daba7a4 | git apply --check`
  on integration: OK (new files only).
- Orchestrator state 14:47Z: RELUNCLASP Codex PASS but BLOCKED — "Integration worktree has unrelated modifications; no
  merge" (the integration worktree carries untracked `coord/milestones/DS-006-*` directories; Codex's side); RELSTAGES
  PASS, BLOCKED on RELUNCLASP; ASSEMBLY81 SUBMITTED, review pending. Codex's LOW note on the RELUNCLASP contract
  (line 44: "isotopy fixed near d" overstates — `relH₂` moves points arbitrarily close to the plane, and pointwise
  fixation is not neighbourhood fixation) is accepted: the theorem is the pointwise statement, the collar is the
  consumer's support obligation (see the RELSTAGES handoff response). No spec change.
