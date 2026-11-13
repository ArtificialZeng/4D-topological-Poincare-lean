# LEAD-CX-H1-HA0A (lead: Claude, 2026-11-13): H1 handle leaf `handleCollarTarget`

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox; boundaries binding.
Nobody answers questions; when blocked, write `HANDOFF.md` and stop.

## Boundaries (no sandbox; binding)
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h1_handle_collar`. Everything else is read-only. No Git commands that change state,
  no installs, no toolchain, environment or configuration edits, no sub-agents, no network.
- Lean 4.35.0 only through `python3 environment/build.py <Module>` (official) and `python3 dev/probe/run.py dev/probe/X.lean` (probe).
  Environment prepared and tested by the lead: `dev/probe/Imp.lean` imports `H1HandleTargetR21`, `H1HandleReduceR21` (run 001 exit 0).
  Do not edit `environment/`. Caps 240 s / 8 GiB. Prefix modules with `HC`. Only official receipts in `build/`.
- HARD OUTPUT CAP: no tool output above 8 KB; `grep -n`/`sed -n` ranges ≤ 60 lines; logs through `tail -20`.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`,
  `Classical.choice`, `Quot.sound`. Never change a frozen file of another scope.
- Three strikes per module. An unresolved step is a reason to TRY, not to end the run; stop a module only at its strike limit.
- The original theorem `poincare_4d_topological` is INCOMPLETE. Report exactly what is proved; a conditional theorem is reported as such.

## The target (frozen, reviewed PASS_WITH_SCOPE)
`Poincare4D.H1.Handle.handleCollarTarget` in `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h1_handle_leaf/source/H1HandleTargetR21.lean`
(lines ~120–160; read `CollarData`, `TubeData`, `HandleModelR21` and the R2 definitions they use in `H1HandleTargetR2.lean`). Design notes:
`SPEC_R2.md`, `REPORT.md` (revision 2.1 section) of that scope; the re-review `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_review_h1_handle/REVIEW_R2.md`
item 3. Accepted neighbours: HA1 `handleNeatModelTargetR21_holds` (`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h1_handle_model`),
HA2a `modelRetractTarget_holds`, HA2b `handleGlueTarget_holds` (`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h1_handle_glue`),
`neatLevelTarget_holds`.

## The task
HA0a: collars of the frontier, of V and V' near the cores (a relatively compact open G ⊆ O around the cores; a frontier collar flow raising ρ by exactly s and keeping V, V'; collars of V, V' near the frontier keeping ρ fixed). Mathlib flows are boundaryless: build the flow of a gradient-like field on the capped cylinder by hand (time-dependent ODE on the interior, extension to the faces by the boundary regularity of NeatFrontier), or construct the collars directly from the defining function and the existing collar library (grep , , ). L–XL

1. `PLAN.md` first (construction, field-by-field supplier, module split).
2. `HC*.lean`: `handleCollarTarget_holds` (exact frozen type), or the precise conditional theorem if a sub-step stays open (state it).
3. Throwing audit `HCAudit`, `REPORT.md`, `HANDOFF.md` after every module.
Final message: status, official exit codes, `HANDOFF.md` path.
