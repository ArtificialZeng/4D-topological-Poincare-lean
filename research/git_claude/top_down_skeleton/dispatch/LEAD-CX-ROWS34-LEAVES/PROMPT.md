# LEAD-CX-ROWS34-LEAVES (lead: Claude, 2026-11-13): Theorem 5.1 rows 3–4, plan-ready leaves A1, A2, A8, B1 (each S–M)

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox; boundaries binding.
Nobody answers questions; when blocked, write `HANDOFF.md` and stop. Keep messages and tool outputs short.

## Boundaries (no sandbox; binding)
- Write ONLY inside the scope named below. Everything else on this machine is read-only. No Git commands that change
  state, no installs, no toolchain, environment or configuration edits, no sub-agents, no network.
- Lean 4.35.0 only through `python3 environment/build.py <Module>` (official, receipt in `build/`) and
  `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (probe; iterate there first). Environment prepared and tested by the lead:
  `dev/probe/Imp.lean` imports `R34Row3`, `R34Row4`, `R34Instances`, `R34Transfer`, `LowSpinePi1` (run 003 exit 0); the module
  `CollarInj` (with `Poincare4D.ActualLowSpinePi1Proof.lowSpineComplementPi1Target_holds`) is also importable. Do not edit `environment/`.
  Caps 240 s / 8 GiB per module: split modules, never raise caps.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`,
  `Classical.choice`, `Quot.sound`. Never change a frozen file of another scope.
- Three strikes PER LEAF: three failed OFFICIAL builds or fifteen failed probes; then stop that leaf, record the last error and your
  diagnosis in `HANDOFF.md`, and go on with the next leaf. The four leaves are independent (A2 uses A1).
- The original theorem `poincare_4d_topological` is INCOMPLETE. Report exactly what is proved.
- Keep `HANDOFF.md` current after every finished leaf.

Scope: `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_rows34_leaves`.

## Inputs
Package `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_thm51_rows34` (`PROOF_DAG.md` rows A1, A2, A8, B1 give the plan and
suppliers; `source/*.lean`, namespace `Poincare4D.Thm51Rows34`). Its review
`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_review_rows34/REVIEW.md` §4 last paragraph corrects the B1 plan: at a base
point with `‖z‖ = outerRadius 0`, `scale z = 1`, so the whole normal fibre lies in the internal image and a common radial retract to the
rim does not work there; use a compatible inward base deformation or another homotopy-equivalence argument.

## Leaves (in this order; one module each, officially compiled; names binding)
1. A1 `R34SpineConverse.lean`: `spine_pushforward` — the converse of `spine_pullback`: `compare T '' lowSpine T = val '' lowerSpine
   (carriedSpines T 2) 1`, and the same for `C₁` (state the exact form in `PLAN.md` from `spine_pullback`'s statement first).
   Plan: mirror the two cases of `spine_pullback`; the cylinder case uses `attach_congr` with the equality reversed.
2. A2 `R34LowSpinePi1.lean`: `lowSpinePi1_of_noTerminal : ∀ T, CoreCassonTarget.NoTerminalVertices T → <the body of lowSpinePi1Target
   at T>` from `lowSpineComplementPi1Target_holds` (module `CollarInj`), A1 and `FundamentalGroup.map` functoriality. Do NOT claim the
   frozen `lowSpinePi1Target` itself (its hypothesis is `LowNonterminal T 2`, weaker); state the gap in `REPORT.md`.
3. A8 `R34CylinderSphere.lean`: `cylinderSphereHomeomorph : CylinderSphere ≃ₜ GeometricDualMeridian.Sphere` (Mathlib-level: radial
   projection of the boundary of a compact convex body with the origin in its interior).
4. B1 `R34ZeroNegligible.lean`: `zeroInternal_negligible : (zeroInternal m n).Negligible D` for the zero tower, with the corrected plan.
5. Throwing audit module (exact types of the four results; owned constants safe and std3; explicit constant-closure walk of every root
   that throws on unknown constants), `REPORT.md`, `HANDOFF.md`.
Final message: status per leaf, official exit codes, `HANDOFF.md` path.
