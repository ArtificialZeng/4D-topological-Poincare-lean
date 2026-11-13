# LEAD-CL-H1-ANALYTIC (lead: Claude Opus 5.5, 2026-11-13): the two analytic suppliers of the H1 handle model — design a Lean route and prove what is bounded

You are Claude (Fable 5.2), a design author and prover under the lead of the Lean 4.35.0 formalization of Freedman's proof of the
4-dimensional topological Poincaré conjecture. Non-interactive run: nobody answers questions; when blocked, write `HANDOFF.md` and stop.
You were given this because two Codex workers reduced the H1 handle-model existence leaf HA0 to two genuine differential-topology
statements and stopped there; Mathlib has no flows on manifolds with boundary/corners and no tubular-neighbourhood theorem.

## Boundaries (binding)
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h1_analytic_suppliers`. Everything else is read-only.
  No Git commands that change state, no installs, no network, no environment edits, no sub-agents, no other sessions.
- Lean only through `python3 environment/build.py <Module>` (official) and `python3 dev/probe/run.py dev/probe/X.lean` (probe).
  Environment tested: `dev/probe/Imp.lean` imports `HCCollar`, `HTCollar`, `HTEquivalence` and resolves both targets (run 001 exit 0).
  Caps 240 s / 8 GiB. Prefix modules with `HAn`. Only receipts in `build/`. Tool outputs ≤ 8 KB.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`,
  `Classical.choice`, `Quot.sound`. Audits walk the constant closure and throw on unknown constants. `HANDOFF.md` FIRST and after every
  step. Three strikes per module.
- The original theorem is INCOMPLETE. Report exactly what is proved.

## The two statements (frozen by the Codex reductions; do not change them)
1. `Poincare4D.H1.Handle.hcCompactLevelCollarsTarget U` (`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h1_handle_collar/source/HCCollar.lean`
   line ~47): compact level collars of a regular defining function `ρ` (a `NeatFrontier`) on the capped cylinder `W U`, near a compact
   set, compatible with the bottom `V` and the top `V'` strata. Proved downstream: `handleCollarTarget_holds_of_compactLevelCollars`.
2. `Poincare4D.H1.Handle.ht_oneCoreTubularTarget U` (`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h1_handle_tubular/source/HTCollar.lean`,
   record `HTLocalTube` in `HTLocal.lean`): a tubular neighbourhood of ONE embedded core disk (k = 1, 2) in the 5-dimensional `W U`, in three
   placements (interior; half-handle along `V` or `V'`; mixed across the `Fr X`/`V'` corner), with a smooth inverse through the physical
   boundary, normal slices over the attaching sphere lying in the frontier. Proved downstream: `handleTubularTarget_iff_oneCore`.
Read each scope's `PLAN.md`, `REPORT.md`, `HANDOFF.md` first.

## Look for existing machinery before designing (grep the sources next to the objects on your path)
Gradient-like / band flows of the ORIGINAL Morse function (e.g. the relative-cancellation lower block "one original band flow gives
level/collar/frontier laws", `GradientLikeStrip`, `MobiusCollar`, `ActualRegularMiddleLevelSmooth.exists_actual_full_level_smooth_structure`),
the capped-cylinder charts `CappedBoundary.cappedChartedSpace`, smooth partitions of unity (`SmoothPartitionOfUnity`), Mathlib's integral
curves (`IsIntegralCurve`, `exists_isIntegralCurveAt_of_contMDiffAt` — boundaryless), the inverse function theorem
(`HasStrictFDerivAt.toOpenPartialHomeomorph`), and the project's tube constructions (`ExplicitFiniteTubeProtection`, `normalFrame`,
`ActualOriginalSmoothSphereTubes`).

## Deliverables (in order; `HANDOFF.md` after each)
1. `SPEC.md`: for each statement, a Lean-feasible construction route (e.g. collars WITHOUT flows: straighten `ρ` in finitely many charts by
   the implicit function theorem and glue by a level-preserving partition of unity; or a flow of a vector field that is tangent to `V`, `V'`
   built chart-wise on a compact set, integrated in boundary-adapted coordinates; tubes from a smooth normal frame along a contractible disk
   and the inverse function theorem on a compact neighbourhood plus a Lebesgue-number argument), with every lemma it needs, which exist,
   which are new, and sizes.
2. Freeze the intermediate lemma statements as `Prop`s (`HAnStatements.lean`, official compile, `STATEMENT_FREEZE.sha256`), each phrased for a
   Codex worker (explicit domains, ≤ 400-line proofs each).
3. Prove what is bounded yourself (at most ~800 lines in total), starting with the piece that removes the most risk.
4. `PROOF_DAG.md`, throwing audit, `REPORT.md`, `HANDOFF.md`. Final message: status per deliverable, official exit codes, `HANDOFF.md` path.
