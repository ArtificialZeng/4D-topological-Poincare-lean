# Task W2-F1 — final wiring: make the master reduction compile against Layer A

Read `coord_lead/RULES.md` first and follow it exactly. This task is engineering, not new mathematics.

## Target (exact)
The frozen file `Poincare4DModern/Final/MasterReduction.lean` (do not edit it) must compile, giving

```
Poincare4DModern.Final.poincare_4d_topological_of_active_BKKPR20_pipeline
```

with `#print axioms` listing only `propext`, `Classical.choice`, `Quot.sound`. It imports two modules of the OLD project
tree that are not on this library's search path:
`UniverseActualPunctureSmoothing` and `Poincare4D.Freedman.Proper.ActualBareProductConsumer`
(the accepted base: the punctured manifold, its smoothing `LashofActualStageHoleGlobalization.exists_actual_puncture_smoothing`,
the capped proper h-cobordism `exists_actual_W_package`, the recognition of the one-point compactification).

## Where the old sources are (read-only; never edit anything there)
- `/Users/zeng/Lean4D-worktrees/codex-desk/stable435/formal/Poincare4D/Freedman/Proper/ActualBareProductConsumer.lean`
  (Lake project `…/codex-desk/stable435/formal`, same Lean 4.35.0 and the same Mathlib as this library).
- `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/universe_actual_puncture_smoothing/UniverseActualPunctureSmoothing.lean`
  and its imports (follow the `import` lines; other copies exist under `/Users/zeng/Lean4D-worktrees/codex*`; when two
  copies of a module differ, use the one that the newest `UniverseActualPunctureSmoothing.lean` actually imports and
  record which).

## What to do
1. Compute the full import closure of the two modules outside Mathlib (list of files with their source paths).
2. Copy that closure (sources only) into a NEW self-contained Lake project `vendor/layer_a/` with its own
   `lakefile.toml` (model it on `vendor/oai_smooth_sphere/lakefile.toml`; Mathlib at
   `../../../stable435/formal/.lake/packages/mathlib`, `packagesDir` likewise), keeping module names unchanged.
   Write `vendor/layer_a/SOURCES.md`: for each file the path it was copied from and its SHA-256.
   No edits of the copied files except what is strictly needed to compile; list every such edit as a diff in
   `vendor/layer_a/PORT_PATCHES.diff`.
3. Build it there (`cd vendor/layer_a && PATH=…toolchain… lake build`), one build at a time. If existing compiled
   objects of exactly the same sources can be reused, you may instead point `LEAN_PATH` at them — but then prove in the
   REPORT that the objects are fresh for the sources you list.
4. Compile `Final/MasterReduction.lean` with a direct command (the main `lakefile.toml` is frozen during the wave):
   `LEAN_PATH=<main .lake/build/lib/lean>:<vendor/layer_a lib dir>:<stable435 packages' lib dirs> lean -o
   vendor/layer_a/.accept/MasterReduction.olean -i vendor/layer_a/.accept/MasterReduction.ilean
   Poincare4DModern/Final/MasterReduction.lean`, and record the command and its full output (the `#print axioms` line)
   in `coord_lead/W2/F1/REPORT.md`.
5. If it fails to compile because names or statements on either side changed, do NOT edit the frozen file: write a new
   file `Poincare4DModern/Final/MasterReductionV2.lean` with the same four hypotheses and the same conclusion
   (the exact statement of `poincare_4d_topological` from `../analysis/official-benchmark-3f3786f/` /`problem.md`),
   compile it the same way, and say exactly what differed.
6. Also report: the number of files and lines of the closure, and whether every declaration the reduction uses from
   Layer A is free of `sorryAx` and extra axioms (the `#print axioms` output answers this).

## Write domain
`vendor/layer_a/` (new), `Poincare4DModern/Final/MasterReductionV2.lean` (only if step 5 applies), `coord_lead/W2/F1/`.

## Acceptance
CLOSED when the reduction theorem compiles by the recorded command with only the three standard axioms and
`vendor/layer_a/SOURCES.md` is complete. The lead re-runs the command.
