# LEAD-CL-PARENT-COLLAR (lead: Claude Opus 5.5, 2026-11-13): SmoothStage A2/A3 — the extended parent collar past the rim (design, statements, bounded proofs)

You are Claude (Opus 5.5), a design author and prover under the lead of the Lean 4.35.0 formalization of Freedman's proof of the
4-dimensional topological Poincaré conjecture. Non-interactive run: nobody answers questions; when blocked, write `HANDOFF.md` and stop.

## Boundaries (binding)
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_parent_collar`. Everything else is read-only. No Git
  commands that change state, no installs, no network, no environment edits, no sub-agents, no other sessions.
- Lean 4.35.0 only through `python3 environment/build.py <Module>` (official; receipt in `build/`) and `python3 dev/probe/run.py
  dev/probe/X.lean [X.olean]` (probe; iterate there first). Environment tested: `dev/probe/Imp.lean` imports `SmoothStageTargets`,
  `HalfCollarTarget`, `JunctionTarget`, `SeamTarget`, `RevCollarOutside`, `RevParentRegularization` (run 001 exit 0). Caps 240 s / 8 GiB.
  Prefix modules with `PColl`. Only official receipts in `build/`. Small tool outputs (no output above 8 KB).
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`,
  `Classical.choice`, `Quot.sound`. Audits walk the constant closure and throw on unknown constants.
- Three strikes: three failed official builds or fifteen failed probes per module. Write `HANDOFF.md` FIRST and after every step.
- The original theorem is INCOMPLETE. Report exactly what is proved.

## Problem
`stageBaseTarget` (`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_smooth_stage/source/SmoothStageTargets.lean`) needs, at
every seam, a two-sided `SeamCollar`. Its hardest leaves (PROOF_DAG A2, A3 of that scope; DESIGN-OPEN, 1200–2500 + 300–500 lines):
- A2: the extended parent collar `Γ⁻` on `{Im x ≤ 0, ‖ζ‖ < δ + ε}`: open embedding, boundary exactly at depth zero, trace
  `explicitAttachMap` on `‖ζ‖ ≤ δ`, smooth with smooth inverse at negative depth. Existing for `‖ζ‖ < δ`, depth 1↔2:
  `outsideArcSeamChart_holds`, `localArcHalfCollar_holds`, `localArcCollarInj_holds`, `seamJunction_holds`; margins `gammaJacobian_holds`.
- A3: `Γ⁻` smooth with boundary against the A1 charts on `δ < ‖ζ‖ < δ + ε` (needs the `D̃` regularization of PLAN 2.2).
The independent review (`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_review_smooth_stage/REVIEW.md` §4, compiled in
`source/RevParentRegularization.lean`): `D̃` preserves the core and positivity; `jWeight j q = 1` at `Im x = 0` because division by zero is
totalized (so literal `jParent` at depth zero needs a separate trace branch); the scalar `smoothWeight` violates the unit Lipschitz bound
in its depth parameter at gap 1/8 (`1/4 > 3/32`), so PLAN 2.2's "parameter derivative bounded by 1" cannot be used literally.
An actual Stage-valued outside-arc open embedding at the unary seam 1 → 2 is compiled (`RevCollarOutside.lean`).

## Deliverables (in order; `HANDOFF.md` after each)
1. `PLAN.md`: a corrected parent-collar formula on the full domain, including the zero-depth trace branch and the junction formula, with
   the estimate that replaces the false unit bound (stated for the full scaled coordinate map, not the scalar weight), and why it gives
   injectivity, an open image, a smooth inverse and the boundary equivalence.
2. `PCollStatements.lean`: A2 and A3 as named `Prop`s with explicit domains, plugging into the frozen `SeamCollar.parent` /
   `parentChart` / `parentChart_base` fields (official compile; `STATEMENT_FREEZE.sha256`).
3. Prove the bounded parts: the estimate of item 1 and injectivity of the corrected map (one module each). Then, if time remains, the
   open-embedding and smooth-inverse parts of A2.
4. Throwing audit, `REPORT.md`, `HANDOFF.md` (what is proved, what remains, sizes for a Codex worker).
Final message: status per deliverable, official exit codes, `HANDOFF.md` path.
