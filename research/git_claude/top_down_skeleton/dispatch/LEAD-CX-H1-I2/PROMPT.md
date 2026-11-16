# LEAD-CX-H1-I2 (lead: Claude, 2026-11-16): §10 H1, improvement 2 — the geometry leaf `i2GeometryW` (and the H1 status theorem)

You are Codex, a design author and proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the
4-dimensional topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run,
NO sandbox; boundaries binding. Nobody answers questions; when blocked, write `HANDOFF.md` and stop.

## Boundaries (binding)
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h1_i2_geometry` (prefix `H1I2`). Everything else is read-only.
  No Git commands that change state, no installs, no environment edits, no sub-agents, no network.
- Lean only through `python3 environment/build.py <Module>` and `python3 dev/probe/run.py dev/probe/X.lean` (`dev/probe/Imp.lean` imports the
  closed handle chain `HNFCFinal`, `H1HandleReduceR21` and the improvement-1 scope; it compiled in the lead's test). Caps 240 s / 8 GiB. PROBE
  first; strikes = official builds (three per module). HARD OUTPUT CAP 8 KB per tool output.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms. `HANDOFF.md` first and after every
  module. Never weaken a frozen statement; if you believe one is false, prove the counterexample or argue it with the exact point.
- The original theorem is INCOMPLETE. An unresolved step is a reason to TRY, split, and try again.

## Where H1 stands
The handle model is closed (gate `AcceptH1HandleChain`): `handleNeatTargetR2_holds : ∀ mode, handleNeatTargetR2 U mode` with no hypotheses.
`improveTargets_of_splitR21` (`claude-q/research/git_claude/lead_h1_handle_leaf/source/H1HandleReduceR21.lean` l. 119) now needs only
`g2 : i2GeometryW R`, `g3 : i3GeometryW R`, `g4 : i4GeometryWR21 R`, `g5 : i5GeometryW R`, `hC : stagesMeetFrontier R`
(`improveTarget R 0` is `improveTarget_zero_holds`). This task: the status theorem and I2.

## Items
1. `H1I2Status`: `improveTargets_of_geometry (R) : i2GeometryW R → i3GeometryW R → i4GeometryWR21 R → i5GeometryW R → stagesMeetFrontier R →
   ∀ k, k < 5 → improveTarget R k` — one composition of ACCEPTED theorems (`handleCollarTarget_holds`, `handleTubularTarget_holds_unconditional`,
   `handleNormalFormTarget_holds`, `handleNeatModelTargetR21_holds`, `modelRetractTarget_holds`, `handleGlueTarget_holds`,
   `improveTarget_zero_holds`; find their modules on your path). If a name is not importable, list it in `HANDOFF.md` and go on.
2. `PLAN.md` for I2 (before Lean). Read `H1HandleTarget.lean` (l. ~150–200: `Program`, `AfterBatch`, `improvementGeometry`, `InvUpTo`,
   `i2Geometry`), `H1HandleTargetR2.lean` (l. ~200–228: the W-forms, `seqProg`, `HandleSiteR2` and its fields), the handle-leaf `SPEC.md` §1, §4
   and Freedman F:3476–3500 (`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`).
   Write: (a) the statement in words with every quantifier; (b) the construction: components of `X`, of `X ∩ V`, `X ∩ V'` (finitely many near
   the compact frontier), the arcs `r₁(γ) ⊂ V_{n−1}` joining them, one 1-handle (half-handle along `V`, or `V'`, or interior) per arc; (c) for
   EACH field of `HandleSiteR2` of a 1-handle (k = 1) its supplier: smooth embedded arc, transversality to `Fr X = {ρ = c}` at its two end
   points, tangency/stratum conditions, disjointness of the batch; (d) why `π0(V_n) → π0(W_n)` and `π0(V'_n) → π0(W_n)` become bijective for
   the new tail (which accepted lemmas give `π0`: `retract_core`, improvement 1's component lemmas `H1I1Components`); (e) the three riskiest
   steps, most risky first.
3. Freeze the intermediate statements (`H1I2Statements.lean`, official compile, `STATEMENT_FREEZE.sha256`), each ≤ 400 lines to prove, and
   prove the compiled reduction `i2GeometryW_of_leaves`.
4. Prove the leaves, the RISKIEST FIRST (expected: producing an actual `HandleSiteR2` from a path between two points — smoothing a path to
   an embedded arc meeting the frontier transversally at its ends). Stop a leaf only at its strike limit, then go on with the next.
5. Throwing audit `H1I2Audit`, `REPORT.md` (include any self-contained 40–70-line Mathlib-level sub-lemma a weaker prover could do, with exact
   statement and hints), `HANDOFF.md`.
Final message (≤ 25 lines): what is proved unconditionally, the exact open leaves, official exit codes, `HANDOFF.md` path.
