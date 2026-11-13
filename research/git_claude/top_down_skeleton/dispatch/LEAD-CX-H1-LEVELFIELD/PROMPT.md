# LEAD-CX-H1-LEVELFIELD (lead: Claude, 2026-11-13): H1 analytic supplier S1 — the level vector field (`ha_localLevelFieldTarget`, `ha_glueLevelFieldTarget`) (L)

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox; boundaries binding.
Nobody answers questions; when blocked, write `HANDOFF.md` and stop.

## Boundaries (no sandbox; binding)
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h1_level_field`. Everything else is read-only. No Git commands
  that change state, no installs, no toolchain, environment or configuration edits, no sub-agents, no network.
- Lean 4.35.0 only through `python3 environment/build.py <Module>` (official) and `python3 dev/probe/run.py dev/probe/X.lean` (probe).
  Environment tested: `dev/probe/Imp.lean` imports `HA2Statements`, `HA3Collar`, `HA4Tube` (run 001 exit 0). Do not edit `environment/`.
  Caps 240 s / 8 GiB. Prefix modules with `HLF`. Only official receipts in `build/`.
- HARD OUTPUT CAP: no tool output above 8 KB; `grep -n`/`sed -n` ranges ≤ 60 lines; logs through `tail -20`.
- PROBE every module until it compiles before its official build (failed probes do not count against the three official strikes).
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`,
  `Classical.choice`, `Quot.sound`. Never change a frozen file of another scope.
- Three official strikes per module. An unresolved step is a reason to TRY, not to end the run.
- The original theorem `poincare_4d_topological` is INCOMPLETE. Report exactly what is proved.

## The targets (frozen in `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h1_analytic_suppliers/source/HA2Statements.lean`)
`ha_localLevelFieldTarget U` (line ~78, S1-L) and `ha_glueLevelFieldTarget U := ha_localLevelFieldTarget U → ha_levelFieldTarget U` (line ~95,
S1-G); `HALevelFieldData` (line ~48): one smooth vector field with `dρ(V) = 1` near a compact set, tangent to the bottom `V` and top `V'`
strata. Proved downstream: `hcCompactLevelCollarsTarget_of_levelField` (`HA3Collar`). Read `SPEC.md` (supplier 1 route) and `PROOF_DAG.md` of
that scope first.

## Plan (from the SPEC; follow it)
S1-L: near each point of the compact set, a chart of the capped cylinder (`CappedBoundary.cappedChartedSpace`) in which `ρ` has nonzero
derivative in a direction tangent to the stratum (regularity of `NeatFrontier` on each stratum); define the local field as
`grad-direction / dρ(direction)` in that chart. S1-G: glue finitely many local fields over a compact set with a smooth partition of unity
(`SmoothPartitionOfUnity` / `BumpCovering` on the manifold); `dρ(V) = Σ φᵢ dρ(Vᵢ) = Σ φᵢ = 1`; tangency to `V`, `V'` is preserved by convex
combinations. Then `ha_levelFieldTarget_holds`.

## Items
1. `PLAN.md`; 2. `HLFLocal*.lean` (S1-L), `HLFGlue*.lean` (S1-G), `HLFMain.lean` (`ha_levelFieldTarget_holds : ha_levelFieldTarget U` and, by
`hcCompactLevelCollarsTarget_of_levelField`, `hcCompactLevelCollarsTarget_holds`); 3. throwing audit `HLFAudit`, `REPORT.md`, `HANDOFF.md`.
Final message: status, official exit codes, `HANDOFF.md` path.
