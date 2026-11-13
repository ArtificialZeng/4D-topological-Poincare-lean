# LEAD-CX-UNIFY-ENV (lead: Claude, 2026-11-13): one Lean environment for both sides of the project

You are Codex, an engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the
4-dimensional topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run,
NO sandbox; the boundaries are binding. Nobody answers questions; when blocked, write `HANDOFF.md` and stop.
This is an ENVIRONMENT task, not a proof task.

## The problem
The project's accepted modules come in two families whose `LEAN_PATH`s resolve Mathlib / `DifferentialGeometry` (DG)
modules to DIFFERENT object directories, so they cannot be imported in one file:
- ideal side: e.g. `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_theorem81_final/environment/environment.json` (module
  `IdealTheorem81`, proving `Poincare4D.IdealHandleModel.idealTheorem81_holds`), and `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_ideal_adapter`
  (`ActualIdealRootComparison`). Its first Mathlib-like directories:
  `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_type_ii_second_port_components/mathlib-overlay`,
  `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/multichild_framed/mathlib-objects`, `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/shrinking/actual-signed-coface-build/dg-overlay`.
- actual/terminal side: e.g. `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_collar_endpoint/environment/environment.json` (modules
  `CollarEndpoint`, `CommonQuotientTarget`, `ThreadingChartTarget`) and `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_chain_terminal/environment/environment.json`
  (`OriginalRealizationTerminal`). Its first Mathlib-like directories: `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_immersion_cap_pair/environment/overlay`,
  `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_opposing_boundary_avoiding_cap/environment/overlay`, `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_signed_corner_coordinates/supplier_overlay`.
A naive concatenation fails, e.g. with "object file …/shrinking/actual-signed-coface-build/dg-overlay/DifferentialGeometry/Topology/Morse/SmoothMorseChart.olean of module DifferentialGeometry.Topology.Morse.SmoothMorseChart does not exist".
The final theorem must eventually be stated and proved in ONE environment, so this must be solved.

## Boundaries
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_unified_environment`. Everything else is read-only: never modify, move or delete any file of another scope,
  overlay or object directory. Symlinks you create must live inside `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_unified_environment`. No Git commands that change state. No
  installs, no network, no sub-agents, no toolchain changes (use the `lean` binary named in the environment files).
- You may build `.olean` files ONLY into `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_unified_environment/objects` (or subdirectories of `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_unified_environment`), and only from source files that
  you copy byte-identically into `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_unified_environment` (record the original path and sha256 of every copied source). Never rebuild into
  another scope.
- Lean caps per invocation: 240 s and 8 GiB; use `dev/probe/run.py` (it enforces them) or the same watchdog for any
  compile you run. Never rerun a killed job unchanged.

## Deliverables (in order)
1. `DIAGNOSIS.md`: for the two families, which Mathlib and DG modules each resolves where; whether the underlying
   Mathlib is the same commit (compare the `.olean` bytes or headers of a few core modules, e.g. `Mathlib.Topology.Basic`,
   `Mathlib.Geometry.Manifold.IsManifold.Basic`) and which DG/overlay modules differ or are missing on one side. List
   the exact conflicting modules.
2. `environment/unified.json`: a `LEAN_PATH` (directories, possibly a union overlay of symlinks inside `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_unified_environment`) under which
   ONE file importing `IdealTheorem81`, `ActualIdealRootComparison`, `CollarEndpoint`, `CommonQuotientTarget`,
   `OriginalRealizationTerminal` elaborates (`dev/probe/Joint.lean` with these imports and `#check` of
   `Poincare4D.IdealHandleModel.idealTheorem81_holds` and `Poincare4D.TopChainTerminal.originalRealizationTerminal_holds`,
   exit 0). Lean rejects an import whose dependency objects are inconsistent, so exit 0 is real evidence.
3. If step 2 needs rebuilt objects: the MINIMAL list of rebuilt modules (copied sources, new objects in `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_unified_environment`), and for each
   rebuilt module a check that its source is byte-identical to the accepted one. If more than about 40 modules would
   need a rebuild, STOP after the list and the estimate; do not start a mass rebuild.
4. A check script `check_unified.py` that, for every module reachable from `Joint.lean`, prints which `.olean` it resolves to
   under `unified.json` and flags any module that resolves to a different file than under its own family environment
   (expected only for the conflicting ones of item 1).
5. `HANDOFF.md`: status (DONE / PARTIAL / BLOCKED), what works, what does not, sha256 of everything you created.
Final message: status, the exit code of `Joint.lean`, the `HANDOFF.md` path.
