# LEAD-CX-PCOLL-A2-TS (lead: Claude, 2026-11-14): parent collar A2 — off-tubes on the annulus and negative-depth smoothness

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox;
boundaries binding. Nobody answers questions; when blocked, write `HANDOFF.md` and stop.

## Boundaries (no sandbox; binding)
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_parent_collar_a2_tubes_smooth` (your scope). Everything else
  is read-only — in particular the A2 scope `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_parent_collar_a2`, where ANOTHER Codex
  worker is active right now (it proves injectivity and embedding; do not duplicate that). No Git commands that change state, no installs,
  no environment edits, no sub-agents, no network.
- Lean only through `python3 environment/build.py <Module>` (official) and `python3 dev/probe/run.py dev/probe/X.lean` (probe). Your `LEAN_PATH`
  has the A2 scope's objects; `dev/probe/Imp.lean` imports `PCA2MainS` and resolves both targets (run 001 exit 0). Caps 240 s / 8 GiB. PROBE
  every module until `exit=0`, THEN one official build. Prefix `PCTS`. Only official receipts in `build/`.
- HARD OUTPUT CAP: no tool output above 8 KB; `grep -n`/`sed -n` ranges ≤ 60 lines; logs through `tail -20`.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`, `Classical.choice`,
  `Quot.sound`. Three strikes per module (official builds; failed probes are not strikes). An unresolved step is a reason to TRY.
- The original theorem `poincare_4d_topological` is INCOMPLETE. Report exactly what is proved; a conditional result with its hypotheses.

## Targets (definitions in the A2 scope; do not restate them)
- `theorem offTubesAnnulusProduced_holds (hJ : junctionSmallTarget) : PCA2.OffTubesAnnulusProduced hJ` (`PCA2OffTubes.lean` l. 25: at depth
  `q.1.im = 0` with `radius < ‖q.2‖`, `producedMap … q` is not `explicitAttachMap sign count k' a` for any `count`, `k'`, `a`).
- `theorem smoothNegProduced_holds (hJ : junctionSmallTarget) : PCA2.SmoothNegProduced hJ` (`PCA2SmoothNeg.lean` l. 13: `compatOn` in both
  directions between `producedMap` on `negWindow` and every block chart `blockMap sign i`).
Namespace `Poincare4D.ParentCollarLead` (the predicates live in `…PCA2`).

## Read first
The A2 scope's `HANDOFF.md` (§ "Remaining mathematics, in usable form", l. ~44–50), `PLAN4.md`, `REPORT.md`, and the sources
`PCA2OffTubes.lean`, `PCA2SmoothNeg.lean`, `PCA2Smooth.lean`, `PCA2Separation.lean` (the piece map), `PCA2ConeMem*.lean`.

## Routes
1. Off-tubes (`PCTSOffTubes*`, ≤ 300 lines each). The A2 worker's route: lift the raw pieces into the own-label component of the actual map,
   then use the fixed core trace and injection. Concretely: at depth 0 with `‖q.2‖ > radius`, `producedMap q` lies in tube `k`'s block at normal
   radius in `(radius, radius + ε]`; every `explicitAttachMap sign count k' a` lies in the core region of tube `k'` (normal radius ≤ its radius,
   in its own block). Different tubes: disjoint blocks. Same tube: compare the normal radius through the block chart (injective). Find the
   region/label lemmas next to `CoreFramedTubeBridge.explicitAttachMap`, `FiniteKinkPlumbing`, `cdisk`, `cReg`.
2. Smoothness (`PCTSSmooth*`, ≤ 300 lines each). First read the definition of `compatOn` and record in `PLAN.md` whether it is pointwise-local
   (each pair of points with equal images has a smooth local transition) or needs the global inverse on the window.
   Forward: each piece formula is smooth (`prepared_local_smooth`, `PCA2Smooth`, the certificate's `ContDiffOn` for the cones, the explicit
   outside formula), composed with the smooth inverse of the canonical block chart. Backward: invertible derivative → Mathlib inverse function
   theorem (`HasStrictFDerivAt.toOpenPartialHomeomorph`, `OpenPartialHomeomorph.contDiffAt_symm`). If `compatOn` needs global injectivity
   on the window, prove `smoothNegProduced_of_inj : PCA2.FundamentalInjectivityProduced hJ → PCA2.SmoothNegProduced hJ` instead (the other
   worker proves injectivity) and say so.
3. Throwing audit `PCTSAudit`, `REPORT.md`, `HANDOFF.md` after every module. Final message (≤ 20 lines): status per target, official exit codes,
   exact hypothesis lists, `HANDOFF.md` path.
