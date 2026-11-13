# LEAD-CX-ROW2-SEAM (lead: Claude, 2026-11-13): row 2 of Theorem 5.1 — the single-seam rounding statement (phase 1: freeze only)

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox; boundaries binding.
Nobody answers questions; when blocked, write `HANDOFF.md` and stop. Keep messages and tool outputs short.

## Boundaries (no sandbox; binding)
- Write ONLY inside the scope named below. Everything else on this machine is read-only. No Git commands that change
  state (add, commit, push, reset, clean, checkout, switch, stash, rebase, merge, worktree). No installs, no
  toolchain, environment or configuration edits, no sub-agents, no network.
- Lean 4.35.0 only through `python3 environment/build.py <Module>` (official, receipt in `build/`) and
  `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (probe, no receipt; iterate there first). The environment of the
  scope is prepared and tested by the lead: `dev/probe/Imp.lean` passed (run 002, exit 0). Do not edit
  `environment/`. Caps 240 s / 8 GiB per module: split modules, never raise caps.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms. Accepted axioms:
  `propext`, `Classical.choice`, `Quot.sound`. Never change a frozen file of another scope.
- Three strikes: at most three failed OFFICIAL builds and fifteen failed probes per module; then stop that module,
  write the last error and your diagnosis into `HANDOFF.md`, and finish whatever does not depend on it.
- The original theorem `poincare_4d_topological` is INCOMPLETE and stays so. Report exactly what is proved.
- Keep `HANDOFF.md` current after every finished item (status, sha256 of every file you created, official receipts with exit codes).

Scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_row2_seam_rounding`. Environment: the accepted row-2 wrapper scope
(`lead_spines_r3_wrapper`, `spinesR3Target_holds`) plus its objects; `SpinesR3Target`, `SpinesR3Instances`, `PlacementSanityR3`,
`Poincare4D.FiniteOrientationTransitions` import (run 002 exit 0; `ThreeStageSmoothAtlas.*` is reachable through `PlacementSanityR3`).

## Context
Placement contract revision 3 (`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract_r3`): `PlacementGeometryR3.lean`
defines `SmoothStage T m` (a `ChartedSpace (EuclideanHalfSpace 4)` on the corrected `Stage T m`, `IsManifold (𝓡∂ 4) ∞`, model boundary =
`physicalBoundary T m`, and block charts that agree with `blockIn … (ThreeStageSmoothAtlas.blockMap …)` on `ThreeStageSmoothAtlas.blockSrc i`).
Its independent review (`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_review_placement_r3/REVIEW.md`, section 5, row 2):
"YES for a bounded single-seam rounding statement after fixing its relative coordinate convention. Full compatible multistage
smooth/spine realization needs an actual corner/seam model." Size S–M for this bounded statement. Earlier accepted seam work you
should search and reuse by name (in this environment's objects; grep the sources next to them): corrected seam smooth pieces
(19 closed convex pieces, `common_outside`), closed normal seam open embedding, closed seam halfspace charts (`radialWindow`),
closed port transitions (affine `localChange` + port centre), seam corner locus (the original tube meets only its own concave
corner torus), and the smooth compatibility specification (interior affine charts canonical; open gaps = concave corner tori and
Stage seam corners).

## The task: phase 1 = statement only
A SEAM is where one child block is glued to one port of its parent block in the corrected Stage (`explicitAttachMap` /
`correctedMark` of the corrected carrier). Fix ONE seam: level d, parent vertex v, port k, child block.
1. `PLAN.md`: (a) the relative coordinate convention — an explicit model neighbourhood of the seam (a product of standard pieces,
   e.g. a port window times an interval) with explicit formulas for its two inclusions into the parent and child block sources;
   (b) the precise statement `singleSeamRoundingTarget` (name binding): on an explicit open neighbourhood U of the seam in `Stage T m`
   there is a smooth atlas modelled on `EuclideanHalfSpace 4` such that (i) every chart is compatible with the canonical block-interior
   charts of BOTH adjacent blocks on their overlaps (`ContDiffOn ∞` transitions, quote the block chart maps; no new chart notion),
   (ii) the model boundary inside U equals `physicalBoundary T m ∩ U`, (iii) U is described explicitly (no existential U), and
   (iv) nothing is required away from U. State which corners inside U are rounded (concave corner torus of the port, seam corners) and
   in which coordinates. (c) Non-vacuity: show the hypotheses are inhabited for some T with a kink (a compiled example of the inputs).
   (d) Why this is the bounded piece that `SmoothStage` needs: explain how finitely many disjoint seam neighbourhoods plus the
   canonical block-interior charts would give the `SmoothStage` atlas (an ARGUED paragraph; no proof).
2. Freeze `SingleSeamRoundingTarget.lean` (official compile; sha256 in `TARGET_FREEZE.sha256`), with a compiled sanity module
   `SeamSanity.lean` (non-vacuity of inputs; the statement's chart-compatibility clause instantiated at the canonical block charts
   type-checks; a deliberately false variant — e.g. requiring boundary = the whole seam — is refuted or shown ill-typed by a probe that
   is archived with exit 1).
3. Estimate the proof (modules, lines, which existing lemmas close which clause) in `REPORT.md`. Do NOT prove the target in this run:
   frozen targets are reviewed independently before proofs are compiled against them.
Final message: status, official exit codes, `HANDOFF.md` path.
