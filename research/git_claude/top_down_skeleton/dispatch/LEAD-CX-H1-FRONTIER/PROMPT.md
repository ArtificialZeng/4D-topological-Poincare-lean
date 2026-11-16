# LEAD-CX-H1-FRONTIER (lead: Claude, 2026-11-16): the H1 side condition `stagesMeetFrontier R`

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox;
boundaries binding. Nobody answers questions; when blocked, write `HANDOFF.md` and stop.
Rules: write ONLY inside `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_h1_stages_frontier` (prefix `H1F`); everything else
read-only; Lean only through `python3 environment/build.py <Module>` and `python3 dev/probe/run.py dev/probe/X.lean` (`dev/probe/Imp.lean` imports
`H1HandleReduceR21`, `H1I2Status`); caps 240 s / 8 GiB; PROBE every module until `exit=0` BEFORE its official build; strikes = official builds
(three per module); HARD OUTPUT CAP 8 KB per tool output; no `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`,
`native_decide`, no new axioms; no Git commands that change state, no installs, no environment edits, no sub-agents, no network; `HANDOFF.md`
first and after every module. The original theorem is INCOMPLETE.

## Target
`Poincare4D.H1.Handle.stagesMeetFrontier R` (`claude-q/research/git_claude/lead_h1_handle_leaf/source/H1HandleTargetR21.lean` l. 183):
`∀ (T : ProtectedTails R) (m : ℕ), 0 < m → ComponentsMeetFrontier U (minusSide m) (T.tail m)`, where `ComponentsMeetFrontier U s X` says every
point of `X ∩ sideSet U s` has its connected component in `X ∩ sideSet U s` meeting `frontier X` (l. ~155). It is the last non-geometric
input of `improveTargets_of_geometry` (I2 scope, module `H1I2Status`); the design note says "true e.g. when `V'` and `V` are connected and
not inside a tail".

## Items
1. `PLAN.md`: read `OriginalRealization`, `ProtectedTails` (fields of `T.tail m`: closedness, the level inequalities, neat frontier), the
   side sets `sideSet U s`, and find which facts about the two sides the project already has: connectedness of `P` and of `U`
   (`PreconnectedSpace`/`ConnectedSpace` instances or fields of `R.inputs`), that a positive tail does not contain a whole side (the tail lies
   above a level while the function is small somewhere on each side: which field?). Write the argument: if a component `C` of
   `X ∩ sideSet U s` misses `frontier X`, then `C` is relatively open and closed in the connected side (near a point of `C` not on the
   frontier, the side is locally inside `X` or `C` would reach the frontier — make this precise with `interior`/`frontier` of `X` and local
   connectedness of the side, a 4-manifold), hence `C` is the whole side, contradicting "not inside a tail".
2. Prove `stagesMeetFrontier_holds (R) : stagesMeetFrontier R` if every needed fact is available from `R` and `T`. If connectedness of a side
   (or non-containment) is NOT derivable from the frozen structures, prove instead `stagesMeetFrontier_of_sides` with exactly those facts
   as named hypotheses, and say precisely where in the project they would come from (which earlier theorem about `P`, `U`).
3. Throwing audit `H1FAudit`, `REPORT.md` (40–70-line Mathlib-level sub-lemmas for a weaker prover: exact statements and hints),
   `HANDOFF.md`. Final message (≤ 15 lines): the exact theorem proved with its hypothesis list, official exit codes, `HANDOFF.md` path.
