# LEAD-CL-H1-HANDLE (lead: Claude Opus 5.5, 2026-11-13): §10 H1 — the one-handle neat-frontier sub-leaf and the improvement 2–5 sub-statements (design, freeze)

You are Claude (Opus 5.5), a design author under the lead of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture (Freedman 1982, §10, F:3462–3536 for the five improvements of ends). Non-interactive run: nobody answers
questions; when blocked, write `HANDOFF.md` and stop.

## Boundaries (binding)
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h1_handle_leaf`. Everything else is read-only. No Git
  commands that change state, no installs, no network, no environment edits, no sub-agents, no other sessions.
- Lean 4.35.0 only through `python3 environment/build.py <Module>` (official) and `python3 dev/probe/run.py dev/probe/X.lean` (probe).
  Environment tested (unified environment revision 2 underneath): `dev/probe/Imp.lean` imports `H1Target`, `H1NeatLevel`, `H1I1Target`,
  `RevH1Checks` (run 001 exit 0). Caps 240 s / 8 GiB. Prefix modules with `H1H`. Only receipts in `build/`. Small tool outputs (≤ 8 KB).
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`,
  `Classical.choice`, `Quot.sound`. Audits walk the constant closure and throw on unknown constants. Write `HANDOFF.md` FIRST and after
  every step. Three strikes per module.
- The original theorem is INCOMPLETE. Report exactly what is proved.

## State (accepted by the lead's gates)
- H1 frozen: `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h1_exchanges` (`SPEC.md`, `PROOF_DAG.md` rows I2–I5,
  `source/H1Target.lean`: `ProtectedTails`, `Cumulative`, `InvUpTo`, `LocalImprovement`, `improveTarget R k`, `NeatFrontier`, `band`).
  Proved: the assembly `h1Target_of_leaves`, `neatLevelTarget_holds` (`/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_h1_neat_level`),
  `improveTarget_zero_holds` (I1, `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_h1_improvement1`, a method to reuse: a new
  defining function `ρ − M·χ` with a cut-off keeps `NeatFrontier`).
- Independent review `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_review_h1/REVIEW.md` and `source/RevH1Checks.lean`
  (`ofSandwich`, `improveTarget_of_stageFree`: a leaf can be met by any closed, neat, deep tails with the invariants, `sel = id`). Its
  required change R2 — "freeze the handle sub-leaf before I2–I5 are assigned; the most important change" — is THIS task.

## Deliverables (in order; `HANDOFF.md` after each)
1. `SPEC.md`: for each of I2–I5, the handle operation Freedman uses (1-handle pairs joining components in I2; 2-handle exchanges along
   sub-disks of a homotopy in I3; 2-handle subtraction for H2 generators in I4; back-and-forth 2-handle trades for π1 in I5), page/line,
   and the ONE common sub-statement each needs: attaching (or subtracting) a k-handle (k = 1, 2) to a tail along an embedded attaching
   region in its frontier, inside a prescribed band, gives a new closed tail with a `NeatFrontier` (a new defining function), equal to the
   old tail outside the handle's support.
2. Freeze `H1HandleTarget.lean`: `handleNeatTarget` (k = 1, 2; attaching AND subtracting), with explicit hypotheses (smooth embedded
   attaching data in the interior of `W U` away from the cap, framing, support inside `band R a b`), and the sub-statements of I2–I5
   (`i2*`, `i3*`, `i4*`, `i5*`) phrased so each improvement reduces to `handleNeatTarget` plus its own Freedman-specific geometry; state
   which sub-statements are DESIGN-OPEN (e.g. transversality in dimension 5 for I3, `H₂` finite generation for I4).
3. Prove the reductions you can at most ~500 lines (e.g. `improveTarget R 1` from `handleNeatTarget` and the I2 geometry statements);
   a sanity module (a trivial handle-free instance; one false variant rejected).
4. Throwing audit, `REPORT.md` (sizes per leaf for Codex workers), `HANDOFF.md`.
Final message: status per deliverable, official exit codes, `HANDOFF.md` path.
