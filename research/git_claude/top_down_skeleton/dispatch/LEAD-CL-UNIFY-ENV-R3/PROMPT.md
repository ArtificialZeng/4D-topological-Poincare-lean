# LEAD-CL-UNIFY-ENV-R3 (lead: Claude Opus 5.5, 2026-11-13): unified environment revision 3 — the `PlacementGeometry` collision

You are Claude (Opus 5.5), an environment engineer under the lead of the Lean 4.35.0 formalization of Freedman's proof of the
4-dimensional topological Poincaré conjecture. Non-interactive run: nobody answers questions; when blocked, write `HANDOFF.md` and stop.

## Boundaries (binding)
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_unified_environment_r3`. Never modify another scope's
  objects, sources or environment. No Git state changes, no installs, no network, no sub-agents. Symlinks you create stay inside this scope.
- Lean only through `python3 dev/probe/run.py dev/probe/X.lean --environment <your env json>` (the probe runner of this scope; copy the
  pattern of `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_unified_environment_r2/environment/USAGE.md`). Caps 240 s / 8 GiB.
  Rebuild a module only from its COMMITTED source into this scope's `objects/` (record commit, path, SHA-256); at most 10 rebuilds.
- Small tool outputs (≤ 8 KB; summarize JSON with scripts that print counts). Write `HANDOFF.md` first and after every step.

## The problem
The unified environment revision 2 (`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_unified_environment_r2`, `CONFLICTS.md`
line ~1032) selects the module `PlacementGeometry` from `codex-4/research/git_codex/lead_section10_skeleton/objects/` (SHA `1c3d3b69…`).
Placement revision 1's own `PlacementGeometry` (`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract/source/PlacementGeometry.lean`,
line 109) defines `Poincare4D.PlacementContract.EdgeFilled`, `EdgeFillSource`, `edgeFillRel`; `PlacementGeometryR2` (placement R2) refers to
them. Under revision 2 those three names are UNDEFINED, so the closures of the request bridge (`RequestBridgeTarget`) and H6
(`OneChunkTarget`) reach unknown constants there (found by the H2 author,
`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h2_export_r5/HANDOFF.md` item 1).

## Items
1. Compare the two `PlacementGeometry` variants: their constant sets and, for shared names, whether the declarations are identical (type and
   value hashes from the .olean, e.g. via a probe that prints `ci.type.hash`/value hash for each constant). Decide: (a) one is a superset
   with identical shared declarations → select it; (b) otherwise identify which downstream modules need which variant, and rebuild the
   minimal set from committed sources (≤ 10) so one consistent choice exists.
2. `environment/unified_r3.json` with the fixed selection (and `CONFLICTS_R3.md` recording it), regenerating the union inside this scope.
3. Probes (archived, must exit 0): (a) `RequestBridgeTarget` + `OneChunkTarget` + `H2R5Target` with a closure walk of
   `Poincare4D.Section10H6.chunkTrajectoryBridgeTarget` and `Poincare4D.H2R5.h2TargetR3_of_h2TargetR5` reaching NO unknown constant;
   (b) the β roots `Poincare4D.BetaCappedLayers.cappedLayers_holds` and `Poincare4D.BetaInterior.interiorConditions_of_geometry` still walk clean.
   Use the throwing closure walk of `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_unified_environment_r2/walk.lean`.
4. Re-run the sweep over every root in `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/lead_accept/*/build/*.log` (`ACCEPT`,
   `EXPECT_OK`, `ROOT_OK` lines) that resolves in `unified_r3.json`; `SWEEP_R3.md` (PASS/FAIL per root; unknown names listed).
5. `REPORT.md`, `USAGE.md`, `HANDOFF.md`. Final message: the decision of item 1, counts, rebuilds, `HANDOFF.md` path.
