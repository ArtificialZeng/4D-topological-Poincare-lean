# LEAD-CX-REVIEW-ROWS34 (lead: Claude, 2026-11-13): independent review of the frozen Theorem 5.1 rows 3–4 targets (size S–M)

You are Codex, an independent REVIEWER under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the
4-dimensional topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`.
Non-interactive run, NO sandbox; boundaries binding. Nobody answers questions; when blocked, write `HANDOFF.md` and stop.
Keep messages and tool outputs short. You did not write the reviewed package; judge it, do not repair it.

## Boundaries (no sandbox; binding)
- Write ONLY inside the scope named below. Everything else is read-only. No Git commands that change state, no installs, no
  environment or configuration edits, no sub-agents, no network.
- Lean 4.35.0 only through `python3 dev/probe/run.py dev/probe/X.lean` (scratch; archived) and `python3 environment/build.py <Module>`
  (official, for compiled check modules). Do not edit `environment/`. Caps 240 s / 8 GiB.
- No `sorry`/`admit`/`sorryAx`/`unsafe`/`partial`/`implemented_by`/`native_decide`/new axioms in compiled modules. At most three failed
  official builds and fifteen failed probes per module.
- Label every claim **COMPILED** (with receipt or run id) or **ARGUED**. Never call a conditional statement unconditional.

Scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_review_rows34` (environment = the reviewed scope's environment plus its
objects; `R34Row3`, `R34Row4`, `R34Instances`, `R34Transfer` import, run 001 exit 0).

## Reviewed package
`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_thm51_rows34` (author: Claude Fable 5.2; accepted by the lead's gate
`AcceptThm51Rows34` only for `secondMeridianFilling`; commit `4cc70d450` on `agent/claude-q`): `SPEC.md`, `PROOF_DAG.md`, `REPORT.md`,
frozen `R34Carrier.lean`, `R34Row3.lean`, `R34Row4.lean` (`TARGET_FREEZE.sha256`), `R34Instances.lean`, `R34Transfer.lean`.
Context: placement contract revision 3 and its review (`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract_r3`,
`…/lead_review_placement_r3/REVIEW.md`); Freedman 1982 pp. 384–392 (Lemmas 4.1–4.2, Theorems 4.1–4.4) via the project sources cited in SPEC.md.

## Questions (verdict PASS / PASS_WITH_SCOPE / MAJOR / BLOCKER for each, with evidence)
1. Satisfiability of `torusOffTarget` (PROOF_DAG node A4; the author says "do this FIRST", inputs `ThreeStageMeridian.local_not_core`,
   `FiniteKinkBoundary.localInclusion_mem_iff`, `InfiniteCorrected.adjacent_block_equal_iff`, `cp1` clause 4). Try to PROVE it in a
   check module `TorusOff.lean` (officially compiled, theorem `torusOffTarget_holds : torusOffTarget`); if it is false, compile a
   counterexample instead. This decides whether `row3OutputTarget` can be satisfiable.
2. Faithfulness to Freedman of each of the ten frozen targets (hypotheses: `LowNonterminal T 2` vs no terminal vertices; the author's
   three own readings — negligibility adds path-connectedness of `T⁰ − T¹`, the pointwise root equation with equal root kink counts,
   the free-homotopy no-linking form). For each: too strong, too weak, or right; ARGUED with page/line.
3. Composability: row-3 targets use `carriedSpines` (pinned to the accepted cylinders, a local copy of the row-2 wrapper), row-4
   targets take arbitrary `G.spines` of a `GeometricTower`. Is the author's recommendation (pin spines upstream) sound, and what exact
   change would make row 3's output feed row 4? Is `carriedSpines` definitionally or provably the official `spinesR3Target_holds` field?
4. Non-vacuity: are the honest instances honest, and are the degenerate ones (row-3 output, clean collar on the zero tower) clearly
   labeled? Any frozen target that is trivially true or trivially false?
Deliverables: `REVIEW.md` (verdict table first; findings with file:line and labels; required changes), `HANDOFF.md`.
Final message: overall verdict, whether `torusOffTarget_holds` compiled, `HANDOFF.md` path.
