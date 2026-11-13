# LEAD-CX-PCOLL-SMOOTH (lead: Claude, 2026-11-13): parent collar — local-arc smoothness and smooth inverse, outside-arc A3, then the R2 plug (L)

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox; boundaries binding.
Nobody answers questions; when blocked, write `HANDOFF.md` and stop.

## Boundaries (no sandbox; binding)
- Write ONLY inside the scope named below. Everything else on this machine is read-only. No Git commands that change
  state, no installs, no toolchain, environment or configuration edits, no sub-agents, no network.
- Lean 4.35.0 only through `python3 environment/build.py <Module>` (official) and `python3 dev/probe/run.py dev/probe/X.lean` (probe).
  Environment prepared and tested by the lead: `dev/probe/Imp.lean` imports `PCollStatements`, `PCollStatementsR2`, `PCollHomeo`,
  `PCollConeModel`, `RevPCPlugR2`, `SBaseStatements` and resolves `pcollCornerSmoothTarget`, `pcollA3OutsideTarget` (run 001 exit 0).
  Do not edit `environment/`. Caps 240 s / 8 GiB. Prefix modules with `PCS`. Only official receipts in `build/`.
- HARD OUTPUT CAP: no tool output above 8 KB; `grep -n`/`sed -n` ranges ≤ 60 lines; logs through `tail -20`.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`,
  `Classical.choice`, `Quot.sound`. Never change a frozen file of another scope.
- Three strikes per module. An unresolved step is a reason to TRY, not to end the run; stop a module only at its strike limit.
- The original theorem `poincare_4d_topological` is INCOMPLETE. Report exactly what is proved.

Scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_parent_collar_smooth`.

## Inputs
`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_parent_collar` (accepted: `pcollEstimate_holds`, `pcollInj_holds`,
`pcollCornerHomeo_holds` — the local-arc coordinate map is a homeomorphism onto an open set with a continuous inverse built from a fixed point;
revision 2 cone model lemmas). Frozen statements: `source/PCollStatements.lean` (`pcollCornerSmoothTarget`, `pcollA3OutsideTarget`, still
valid in revision 2 per `PLAN_R2.md` line ~22) and `source/PCollStatementsR2.lean` (`ParentCollarR2`, `pcollA2TargetR2`,
`pcollA3JunctionTargetR2` — being proved by another worker now, `pcollParentHalfTargetR2`). Reviews:
`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_review_parent_collar/REVIEW.md`, `REVIEW_R2.md` (the plug
`seamCollar_of_plugR2`, `ParentCollarR2.restrict`, the admissible profile `exists_profile`, the trace lemma in `RevPCCore`).

## Items (one module each, officially compiled; statements exact)
1. `PCSSmooth*.lean` — `pcollCornerSmoothTarget_holds : pcollCornerSmoothTarget`: smoothness of the local-arc coordinate map and of its
   inverse, via Mathlib's inverse function theorem (`HasStrictFDerivAt.toOpenPartialHomeomorph`, `ContDiffAt.to_localInverse` or the
   project's `contDiffAt_symm` pattern) and the accepted injectivity/homeomorphism (the inverse is global by `pcollCornerHomeo_holds`, so
   only local smoothness is needed).
2. `PCSOutside*.lean` — `pcollA3OutsideTarget_holds : pcollA3OutsideTarget` (the parent collar smooth with boundary against the A1 charts
   on the outside arc; the A1 charts are now proved: `SBase.a1_holds`, scope
   `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_stage_base_blocks`, objects on your path — import `SBaseBlockChartsFamily`).
3. `PCSPlug.lean` — `pcollParentHalfTargetR2_holds : pcollParentHalfTargetR2` if items 1–2 suffice (plus the junction target as a hypothesis
   if needed — then state the conditional theorem exactly).
4. Throwing audit `PCSAudit`, `REPORT.md`, `HANDOFF.md` after every module.
Final message: status per item, official exit codes, `HANDOFF.md` path.
