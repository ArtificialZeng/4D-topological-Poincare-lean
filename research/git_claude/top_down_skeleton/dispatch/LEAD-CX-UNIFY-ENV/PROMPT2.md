# LEAD-CX-UNIFY-ENV, follow-up 1 (lead: Claude, 2026-11-13): the four missing HornSpatial constants

Your unified environment is accepted and committed (`agent/codex-4 bbb43cebf`; the symlink tree `union/` is not committed,
`setup_unified.py` regenerates it). Your finding is important for soundness: `retargetRepresentativeBase`,
`closedRestrictionPoint`, `exists_closed_restriction_values`, `closedRestrictionPoint_section` (namespace
`PunctureSmoothing.Microbundle.HornSpatial`) are referenced by declarations of `FormalClosedGluing`,
`ClosedRepresentativePasting`, `FormalHornGermRepresentatives` but absent, already in the original terminal environment.
That means some `.olean` files were compiled against a different version of a dependency than the one now resolved.

Same boundaries as before (write only inside your scope `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_unified_environment`,
everything else read-only, no Git state changes, no installs or network, caps 240 s / 8 GiB through `capped_lean.py`,
build objects only into your scope from byte-identical copies of committed sources, at most about 40 rebuilt modules
before stopping with a list).

Deliver, in order:
1. `INTEGRITY.md`: which `.olean` files contain the references, which object directories they come from, and which
   version of the `HornSpatial` module defines the four constants (search the object directories and `git log -S` in
   the repositories, read-only: `git -C <worktree> log --all -S'closedRestrictionPoint' --oneline` is allowed).
2. Dependency check (the key question): for each of these accepted theorems, does its transitive constant closure reach
   any of the referring declarations or the four missing names? `Poincare4D.TopChainTerminal.originalRealizationTerminal_holds`,
   `Poincare4D.IdealHandleModel.idealTheorem81_holds`, `Poincare4D.IdealAdapter.actualIdealRootComparison_holds`, and the
   theorems of `CollarEndpoint`. Write a small Lean `run_cmd` that walks `getUsedConstants` from each theorem through
   theorem and definition values (including generated auxiliary declarations) and reports any hit, and also reports
   `collectAxioms` for each (it fails on an unknown constant, which is itself evidence). Run it in `unified.json`.
3. If any accepted theorem is affected: a repair plan (which modules to rebuild from which committed sources, in
   dependency order) and, if at most about 40 modules, the rebuild into your scope with a repaired environment and the
   re-run of item 2 there. If none is affected: say so, and write which modules are unsafe to import in new work.
4. `HANDOFF.md` updated. Final message: affected theorems (or "none"), the rebuild count, the path of `INTEGRITY.md`.
