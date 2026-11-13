# LEAD-CX-UNIFY-ENV, follow-up 2 (lead: Claude, 2026-11-13): integrity sweep of every accepted theorem

Your repair is accepted and committed (`agent/codex-4 c4188ed83`). Your finding changes the project's acceptance rule:
`collectAxioms` alone is not evidence, an explicit constant-closure walk is. The lead's gates so far used only
`collectAxioms`. This task re-checks everything accepted so far with your walk (`dev/probe/HornIntegrity.lean`).

Same boundaries as before (only your scope `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_unified_environment`; everything else
read-only; no Git state changes; caps through `capped_lean.py`; at most about 40 rebuilt modules, only from byte-identical
copies of committed sources, before stopping with a list).

## Roots to check
1. Every theorem named in an `ACCEPT` line of the lead's gate logs: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/lead_accept/*/build/*.log`
   (and the gate sources `…/source/*.lean` for the names), plus `Poincare4D.BlockSpineInstances.blockSpine`.
2. The lead's own proved theorems of the ideal design: every `*_holds` in the source directories of
   `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_*/source/` and `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_chain_terminal/source/`.
3. The audited packets of the original-disk lane on `codex-desk` that the cap finger step consumes:
   `originalAccumulatedSphereQtMatchedWindowTarget_holds`, `originalAccumulatedCapFingerStepTarget_holds`,
   `originalAccumulatedCapFingerIterationTarget_holds` and the four theorems of `actual_original_cap_finger_initial_state`.
Check each root in ITS OWN accepted environment (the `environment/environment.json` of the scope that proved it, or of the
lead's gate scope), and those that also import in `repaired.json` there as well.

## Deliverables
1. `walk.lean` generator / runner `sweep.py` (watchdog through `capped_lean.py`; split roots into batches that fit the caps).
2. `SWEEP.md`: one row per root: environment, constants visited, unknown names, `collectAxioms` result, PASS/FAIL. Summary:
   the list of FAILING roots and, for each, the module that must be rebuilt and the committed source to rebuild it from.
3. For failing roots: the repair (≤ 40 rebuilt modules overall) into your scope, a repaired environment per family, and the
   re-run there. Above 40, stop with the list.
4. `closure_walk_gate.lean.txt`: a reusable `run_cmd` snippet (text) that throws on any unknown constant in the closure of a
   given list of roots, for the lead to add to every future gate.
5. `HANDOFF.md` updated. Final message: number of roots checked, failing roots, rebuild count, path of `SWEEP.md`.
