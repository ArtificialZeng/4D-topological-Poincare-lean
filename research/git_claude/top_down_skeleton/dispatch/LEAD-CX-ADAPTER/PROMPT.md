# LEAD-CX-ADAPTER, phase 1 (2026-11-11): the adapter between the ideal design and the actual tubes (leaf I2)

You are Codex, a proof engineer under the lead (Claude). Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`.
Non-interactive run, NO sandbox; the boundaries are binding. When blocked, write `HANDOFF.md` and stop.

## Boundaries
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_ideal_adapter`. Everything else is
  read-only. No Git state changes, no installs, no config changes, no sub-agents.
- Lean 4.35.0: `python3 environment/build.py <Module>` (official) and `python3 dev/probe/run.py dev/probe/X.lean [X.olean]`
  (probe). The environment is prepared and tested (`dev/probe/Imp.lean`, run 001, exit 0). Do not edit `environment/`.
  Caps 240 s / 8 GiB. No `sorry`/`admit`/new axioms. Three strikes per module (three failed official builds or
  fifteen failed probes → stop, record).
- The original theorem stays INCOMPLETE. This phase proves nothing: it fixes statements.

## Background (read these, not the whole repository; all under `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/`)
- `/Users/zeng/Lean4D-worktrees/integration/coord/lead/LEAD_PLAN-20261110.md` §3 (why the α side uses an IDEAL
  one-step chart `idealStep` with a constant rotation instead of the actual `stepChart` with the phase
  `childPhase`; leaf table §3.3, row I2).
- `actual_design_decomposition/source/DesignDecompositionTarget.lean` (`SupportedFamily`, `IsTubeData`, `endRel`,
  the proved generic `decompositionHomeomorph_holds` (S3) and `rootDecomposition_holds`, the instance for the
  original tubes against the standard tubes) and `DesignDecompositionRoot.lean` (how an instance is proved).
- `actual_design_open_charts/source/DesignOpenCharts.lean` (`stepChart`, `gaugeH`, `twistH`, `childA`, `childC`,
  `childPhase`), `ideal_clean_trace/source/IdealCleanTraceTarget.lean` (`idealStep`), `ideal_disk_heights/source/`
  (`Step`, `stepMap`, `pathMap`, `IsPathDesign`, `idealPathDesign_holds` with its uniform instance).
- `ideal_step_two/`, `ideal_step_three/REPORT.md`: what is proved for the ideal design (Freedman §8 Steps 1–2 on a
  compact core; Step 3 in progress).

## Task (phase 1: design and freeze; NO proofs of the frozen statements)
The decomposition results of the α side are being proved for tubes built from `idealStep` (path designs). The rest
of the project (the tower, `rootDecomposition_holds`, the β side) speaks about the standard tubes built from
`stepChart`. Leaf I2 must connect them: the lead's sketch is a shear `Ψ(θ, Z) = (θ + ℓ(Z), Z)` of the solid torus with
`stepChart = idealStep ≫ Ψ` on every child tube and `Ψ = id` near the boundary, composed along the tree to
finite-stage homeomorphisms `Ξ_D` carrying the ideal tubes of depth `≤ D` to the standard tubes, hence `IsTubeData`
for the pair (standard tubes, ideal tubes), hence by S3 a homeomorphism of the two decomposition spaces that is the
identity outside the first stage.

1. `SPEC.md`: check the sketch against the actual definitions (is `stepChart` really `idealStep` followed by a map
   that is a rotation in the angle depending only on the cross-section point? where is it the identity? what
   exactly are "the standard tubes" in `rootDecomposition_holds`, and which ideal path design corresponds to a
   `LevelTree`?). State precisely the theorem I2 should be, its hypotheses, its consumers, and what it does NOT give.
   If the sketch is wrong, say exactly where and propose the corrected statement.
2. Frozen targets (modules `…Target.lean`, officially compiled, sha256 in `TARGET_FREEZE.sha256`): (a) the one-step
   adapter (the shear and its properties); (b) the `IsTubeData` instance for (standard tubes, ideal tubes) of a
   `LevelTree`, in the exact shape that `decompositionHomeomorph_holds` consumes; (c) the resulting homeomorphism of
   decomposition spaces as a corollary statement.
3. A proof plan (DAG) for (a)–(c) with the existing lemmas to consume, and `HANDOFF.md` with status, hashes and
   the three points an independent reviewer should check first.
STOP after item 3. An independent reviewer session checks the frozen targets before any proof (project rule).
Final message: status, scope path, official exit codes.
