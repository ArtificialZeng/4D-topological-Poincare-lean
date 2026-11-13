# LEAD-CX-REVIEW-SMOOTH-STAGE (lead: Claude, 2026-11-13): independent review of the frozen SmoothStage reduction targets (size S–M)

You are Codex, an independent REVIEWER under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the
4-dimensional topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`.
Non-interactive run, NO sandbox; boundaries binding. Nobody answers questions; when blocked, write `HANDOFF.md` and stop.
You did not write the reviewed package; judge it, do not repair it.

## Boundaries (no sandbox; binding)
- Write ONLY inside the scope named below. Everything else is read-only. No Git commands that change state, no installs, no
  environment or configuration edits, no sub-agents, no network.
- Lean 4.35.0 only through `python3 dev/probe/run.py dev/probe/X.lean` (scratch; archived) and `python3 environment/build.py <Module>`
  (official, for compiled check modules). Environment prepared and tested: `dev/probe/Imp.lean` imports `SmoothStageTargets`,
  `SmoothStageReduction`, `SmoothStageSanity`, `HalfCollarTarget`, `JunctionTarget`, `SeamTarget` (run 003 exit 0; the last three carry
  `ThreeStageSmoothAtlas.childCoord`, `parentCoord`, `collarReal`, `jParent`). Do not edit `environment/`. Caps 240 s / 8 GiB.
  Prefix your module names with `Rev`.
- HARD OUTPUT CAP: no tool output above 8 KB. Never `cat` a whole Lean or Mathlib file; `grep -n` and `sed -n 'a,bp'` with at most 60
  lines; logs through `tail -20`.
- No `sorry`/`admit`/`sorryAx`/new axioms in compiled check modules. At most fifteen failed probes per check topic.
- Label every claim **COMPILED** (receipt or run id) or **ARGUED**.

Scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_review_smooth_stage`.

## Reviewed package
`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_smooth_stage` (author Claude Fable 5.2; accepted by the lead's gate
`AcceptSmoothStageReduction` for `smoothStage_of_seams : smoothStageOfSeamsTarget`, commit `49a7998c4` on `agent/claude-q`). Read
`REPORT.md`, `PLAN.md`, `PROOF_DAG.md`, `HANDOFF.md`, frozen `source/SmoothStageTargets.lean` (`StageBase`, `SeamIndex`, `SeamCollar`
with explicit `U = Γ '' seamModel δ ε`, `RoundedSeam`, `stageBaseTarget`, `singleSeamRoundingTarget`, `smoothStageOfSeamsTarget`,
`smoothStageTarget`). Context: placement revision 3 `SmoothStage` (`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract_r3/source/PlacementGeometryR3.lean:38`)
and the earlier blocked Codex attempt (`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_row2_seam_rounding/PLAN.md`).

## Questions (verdict PASS / PASS_WITH_SCOPE / MAJOR / BLOCKER each, with evidence)
1. Non-vacuity of `SeamCollar` (the author: "has no instance; before any long proof compile at least the outside-arc part of a
   collar for the unary tree"). Compile in `RevCollarOutside.lean` the outside-arc part for the unary positive-kink tree against the
   frozen fields, or show a frozen field that no honest collar can satisfy (COMPILED derivation of `False`).
2. Correctness of the reduction's meaning: does `stageBaseTarget ∧ singleSeamRoundingTarget → smoothStageTarget` capture what
   rows 3–8 need (the revision-3 `SmoothStage` and `GeometricTower`)? Any field of `StageBase`/`RoundedSeam` that is a disguised
   conclusion, or that is false for the corrected Stage (in particular at the rim and phase junctions)?
3. Satisfiability claim: the author ARGUES `SmoothStage T m` is satisfiable (block sources avoid boundary and corners, compiled).
   Check the compiled part and look for an obstruction like the triad corner obstruction
   (`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_triad_one_pair/REPORT.md`): a literal block map required to be a smooth
   chart at a corner point of `physicalBoundary`.
4. Plan readiness: are PROOF_DAG S1, S2, S6 (tree-free calculus on `seamModel`) precise enough for a weaker prover? List any missing
   statement. Is the proposed parent-collar formula with `D̃` (PLAN 2.2) consistent with the frozen fields (one probe)?
Deliverables: `REVIEW.md` (verdict table first; findings with file:line and labels; required changes), `HANDOFF.md`.
Final message: overall verdict, whether the outside-arc collar compiled, `HANDOFF.md` path.
