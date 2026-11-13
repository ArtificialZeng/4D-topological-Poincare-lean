# LEAD-CX-ROW3-R2 (lead: Claude, 2026-11-13): Theorem 5.1 row 3 on revision 2 — four transfers, then `torusTransverseOnceTarget` (S then M–L)

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox; boundaries binding.
Nobody answers questions; when blocked, write `HANDOFF.md` and stop.

## Boundaries (no sandbox; binding)
- Write ONLY inside the scope named below. Everything else on this machine is read-only. No Git commands that change
  state, no installs, no toolchain, environment or configuration edits, no sub-agents, no network.
- Lean 4.35.0 only through `python3 environment/build.py <Module>` (official, receipt in `build/`) and
  `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (probe; iterate there first). Environment prepared and tested by the lead:
  `dev/probe/Imp.lean` imports `R34Row3R2`, `R34IntersectionDefs`, `Row3Output`, `Row3LowNonterminal`, `TorusOff`, `SpinesR3Instances`
  (run 001 exit 0). Do not edit `environment/`. Caps 240 s / 8 GiB per module. Prefix modules with `R3v2`. Only official receipts in `build/`.
- HARD OUTPUT CAP: no tool output above 8 KB. Never `cat` a whole Lean or Mathlib file; `grep -n` and `sed -n 'a,bp'` with at most 60
  lines; logs through `tail -20`.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`,
  `Classical.choice`, `Quot.sound`. Never change a frozen file of another scope.
- Three strikes per module: three failed OFFICIAL builds or fifteen failed probes; then stop that module, record the last error and
  your diagnosis in `HANDOFF.md`, and go on with what does not depend on it.
- The original theorem `poincare_4d_topological` is INCOMPLETE. Report exactly what is proved.

Scope: `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_rows34_row3_r2`.

## Inputs
- Revision 2 (frozen, reviewed PASS_WITH_SCOPE): `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_thm51_rows34_r2`
  (`source/R34Row3R2.lean`: `secondMeridianNullTarget`, `lowSpinePi1Target`, `torusOffTarget`, `row3OutputTarget` restated on
  `SpinesR3Assembly.finiteSpines`; `Row3Geometry`, `torusTransverseOnceTarget`; `source/R34IntersectionDefs.lean`: `OrientedCharts`,
  `ImmersedSurface`, `TransverseSingle`, `BasedSurface`, `FiniteIntersections`, `groupRingPairing`). Namespace: check with `grep -n namespace`.
- Its review: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_review_rows34_r2/REVIEW.md` and `source/RevR2Checks.lean`
  (compiled positive examples of the intersection notions; the official-spine equality reconstruction at lines 13–39).
- Accepted revision-1 proofs on `carriedSpines` (your own previous scope `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_rows34_row3`:
  `row3OutputTarget_holds`, `row3SecondMeridianNullTarget_holds`, `row3LowSpinePi1Target_holds`; and `torusOffTarget_holds` in `TorusOff`).
  The revision-1 review (`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_review_rows34/REVIEW.md` §3) checked that
  `carriedSpines` and `SpinesR3Assembly.finiteSpines` have the same defining body (`wrapper_body_eq`, rfl up to a proof argument).

## Items
1. `R3v2Transfer.lean` (S): prove the four revision-2 restatements `secondMeridianNullTarget`, `lowSpinePi1Target`, `torusOffTarget`,
   `row3OutputTarget` (names `r2_<target>_holds`, exact frozen types) from the accepted revision-1 proofs via the spine equality.
2. `R3v2Geometry*.lean` (M–L): `r2_torusTransverseOnceTarget_holds : torusTransverseOnceTarget`. First write `PLAN.md`: the oriented
   charts on `Handle T` you will use (root-handle charts, as in `R34IntersectionDefs`), the parametrization of each extended core
   (`extendedCoreSet T a`: third-stage core plus its connecting cylinder through the preceding block, minus the lower spine) as a PROPER
   immersed open disk with exact image, the torus immersion, the single transverse intersection (PROOF_DAG A5 in
   `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_thm51_rows34/PROOF_DAG.md`: the crossing computation inside the earlier
   `TorusCommutator` proofs, `TorusCommutatorTarget.facePuncture`, `faceBPoint`, `connecting_track`), and `other_core`. If a field of
   `Row3Geometry` cannot hold for the actual objects (for example properness of a core whose closure meets the deleted spine), STOP that
   item, compile the obstruction as a probe or theorem, and report the exact field.
3. Throwing audit `R3v2Audit` (exact frozen types; owned constants safe and std3; explicit constant-closure walk throwing on unknown
   constants), `REPORT.md`, `HANDOFF.md` after every module.
Do NOT attempt `torusCompressionBridgeTarget` or `row3AlgebraicDualTarget` in this run (smoothing at the surgery seams is a separate task).
Final message: status per item, official exit codes, `HANDOFF.md` path.
