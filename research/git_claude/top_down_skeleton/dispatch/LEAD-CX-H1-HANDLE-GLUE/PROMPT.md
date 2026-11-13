# LEAD-CX-H1-HANDLE-GLUE (lead: Claude, 2026-11-13): H1 handle leaf HA2b `handleGlueTarget` (gluing the model retractions) (L)

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox; boundaries binding.
Nobody answers questions; when blocked, write `HANDOFF.md` and stop.

## Boundaries (no sandbox; binding)
- Write ONLY inside the scope named below. Everything else on this machine is read-only. No Git commands that change
  state, no installs, no toolchain, environment or configuration edits, no sub-agents, no network.
- Lean 4.35.0 only through `python3 environment/build.py <Module>` (official) and `python3 dev/probe/run.py dev/probe/X.lean` (probe).
  Environment prepared and tested by the lead: `dev/probe/Imp.lean` imports `H1HandleTargetR21`, `H1HandleReduceR21`, `RevHHR2Checks`
  (run 001 exit 0). Do not edit `environment/`. Caps 240 s / 8 GiB. Prefix modules with `HG`. Only official receipts in `build/`.
- HARD OUTPUT CAP: no tool output above 8 KB; `grep -n`/`sed -n` ranges ≤ 60 lines; logs through `tail -20`.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`,
  `Classical.choice`, `Quot.sound`. Never change a frozen file of another scope.
- Three strikes per module. An unresolved step is a reason to TRY, not to end the run; stop a module only at its strike limit.
- The original theorem `poincare_4d_topological` is INCOMPLETE. Report exactly what is proved.

Scope: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h1_handle_glue`.

## The target (frozen, reviewed PASS_WITH_SCOPE)
`Poincare4D.H1.Handle.handleGlueTarget` in `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h1_handle_leaf/source/H1HandleTargetR2.lean`
(line ~327; read lines ~280–340 for `HandleModel`, `modelRetractTarget` HA2a, `handleNeatModelTarget` HA1 and the retraction structures).
HA2b: given the model retractions (HA2a, as a HYPOTHESIS — another worker proves it now) and the handle models, glue them back through the
charts into the strata-preserving deformation retractions of the region between the old and new frontiers, with continuity where the
handle trace thins to zero. The re-review (`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_review_h1_handle/REVIEW_R2.md`
item 3) says HA2b is precise and true; `SPEC_R2.md` and `REPORT.md` of the handle scope give the plan and size (L).
Revision 2.1 (`H1HandleTargetR21.lean`) adds smooth chart inverses to `HandleModelR21`; you may use the R2.1 models if the R2 statement
admits it (check), otherwise prove the R2 statement.

## Items
1. `PLAN.md`: the gluing construction (piecewise by chart, identity off the support, the pasting lemma on the closed pieces) and the
   continuity argument at the thin end of the trace, with the exact field names you use.
2. `HG*.lean`: `handleGlueTarget_holds : handleGlueTarget` (exact frozen type). Modules of ≤ 400 lines.
3. Throwing audit `HGAudit`, `REPORT.md`, `HANDOFF.md` after every module.
Final message: status, official exit codes, `HANDOFF.md` path.
