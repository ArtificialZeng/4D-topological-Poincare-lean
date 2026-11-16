# LEAD-CX-H2-B2-SPIKE (lead: Claude, 2026-11-16): feasibility spike — "give (Y⁺, ∂⁻Y⁺) a 2- & 3-handle body structure" (H2 leaf B2)

You are Codex, a design author and proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the
4-dimensional topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run,
NO sandbox; boundaries binding. Nobody answers questions; when blocked, write `HANDOFF.md` and stop.
This is a DECISION task: the lead must know whether this leaf (rated XL, "largest leaf", no route yet) can be formalized with what the project
has, and what exactly is missing. A clear, evidenced NO is as valuable as a YES. Do not pad; do not claim routes you did not check.

## Boundaries (binding)
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h2_b2_spike` (prefix `B2S`). Everything else is read-only. No Git
  commands that change state, no installs, no environment edits, no sub-agents, no network.
- Lean only through `python3 environment/build.py <Module>` and `python3 dev/probe/run.py dev/probe/X.lean` (`dev/probe/Imp.lean` imports
  `H2R5TargetR21`, `H1Target`, run 001 exit 0). Caps 240 s / 8 GiB. PROBE first; strikes = official builds (three per module). HARD OUTPUT CAP
  8 KB per tool output. No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms.
- `HANDOFF.md` first and after every deliverable. The original theorem is INCOMPLETE.

## The leaf
`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h2_export_r5/PROOF_DAG.md` row B2 (and B3a, B3b, D1, which reuse it): the compact
chunks `(Y⁺, ∂⁻Y⁺)`, `(Q⁺, ∂⁻Q⁺)` of the 5-dimensional proper h-cobordism have a relative Morse function with critical points of index 2 and 3
only, constant on the faces, a product coordinate on the side (Freedman F:3639–3663, F:3712; frozen consumers `Relative23`, `ChunkMorse`,
`OneTriad51` in `source/H2R5TargetR21.lean` and the triad contract `codex-3/research/git_codex/lead_triad_contract_r51`). Inputs available as
frozen statements: leaf B1 (π₁(Y) = 0, the three maps into `Y⁺` are zero, isomorphisms for `Y⁺`, `Q⁺`) and the H1 improvements.

## The classical route (Milnor, Lectures on the h-cobordism theorem, §§4–8) — check each step against the libraries
1. A Morse function on the compact chunk, constant on the faces, with a gradient-like field tangent to the side.
2. Rearrangement by index (Milnor 4.8): needs lower/upper spheres of different critical points made disjoint in a level (general position).
3. Cancel 0-handles against 1-handles (Milnor 8.1, first part: connectivity) — the first cancellation theorem (one transverse point).
4. Trade 1-handles for 3-handles (Milnor 8.1, second part): insert a trivial cancelling (2,3) pair, isotope the 2-handle's attaching CIRCLE in
   the 4-dimensional level to cross the 1-handle's belt sphere once (homotopic circles in a 4-manifold are isotopic by general position; no
   Whitney trick), cancel (1,2). Uses the π₁ statements of B1.
5. The dual statement for index 4 and 5 (turn the function upside down).
6. Sides: every step relative to the product side.

## Deliverables (in order)
1. `INVENTORY.md`: for each step, what EXISTS in the project with exact Lean names and paths (search at least: `actual_countable_morse_supplier`,
   `actual_global_distinct_morse*`, `actual_locally_finite_morse_perturbation`, `native_relative_critical_swap`, `GradientLikeStrip`,
   `cancellationProductTarget_holds` and the H6 scope `claude-q/research/git_claude/lead_h6_one_chunk`, `lead_h6_cancellation`, the relative
   cancellation assembly (`grep -rl "RelativeCancellation\|CancelPair\|critical_swap"` under `integration/research`), the rearrangement or
   level-exchange lemmas, isotopy extension (`actual_finite_chart_isotopy`, `supported avoiding isotopy`), the general-position lemmas
   (`codex/research/git_codex/lead_row4_general_position`)), in which generality (index-generic or 2/3-specific? compact with side or closed?),
   and what is MISSING, with an honest size (S/M/L/XL and a line range) and the reason.
2. `VERDICT.md`: one of GO (route exists, list of leaves ≤ 400 lines each), GO-WITH-LIBRARY (name each missing library theorem, its statement
   in words, size, and whether a weaker worker could prove it from a frozen statement), or NO-GO (what is fundamentally absent). Include the
   total estimate in lines and the three riskiest items.
3. If not NO-GO: `B2SStatements.lean` freezing the sub-leaves as `Prop`s over the project's actual types (official compile,
   `STATEMENT_FREEZE.sha256`), and an ATTEMPT at the riskiest sub-leaf (probe until it compiles or you hit its real obstacle; record exactly
   where it stops). A compiled reduction of B2 to the frozen sub-leaves if it is ≤ 400 lines.
4. Throwing audit for whatever compiled, `REPORT.md`, `HANDOFF.md`.
Final message (≤ 30 lines): the verdict, the missing list with sizes, official exit codes, `HANDOFF.md` path.
