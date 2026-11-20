# LEAD-R16-AGY-VACUITY (time box: 90 minutes) — vacuity audit of every frozen input structure on the critical path

Read `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R16.md` first; it is binding
(note its last paragraph, the non-vacuity rule).
Additional rules for the Antigravity CLI: do not use web search, URL reading, browser, image, scheduling, marketplace, plugin or
sub-agent tools; only file reading/writing inside the allowed paths and shell commands. Shell commands must be non-interactive.
Scope (write only here): `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_vacuity_audit_r16_agy` (module prefix `VAA`).
Paired run: another model works on this same brief in the sibling scope `lead_vacuity_audit_r16_cx`. Do not read it.

Why. Today four frozen statements turned out refuted or vacuous: `Row4Design.subTowerTarget` (`B7A.not_subTowerTarget`), `Graft` at a
depth-zero seam (`not_nonempty_graft_of_root_seam`), the universally quantified B2 leaves (`exists_not_b2s1`,
`exists_admissible_not_b2s2_R2`, `universal_b2s7_iff_no_crossing`), and now `Row3Geometry Q`, which is EMPTY under
`LowNonterminal Q 2` (`Poincare4D.Row4Design.B4X.row3Geometry_isEmpty_of_lowNonterminal`,
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_row4_b4b_r16_cx/native/source/B4XNative.lean`), so that every Row 4 leaf
over `E : Row3Geometry Q` is vacuously true. The ledger must not count vacuous theorems. The lead needs the full list.
Targets:
T1 (first 30 minutes). `INPUTS.md`: every structure, class or `Prop` that occurs as a HYPOTHESIS (a binder to the left of the
    conclusion) in a frozen target on the path to `poincare_4d_topological` — walk the two critical-path analyses
    (`claude-q/research/git_codex/lead_critical_path_20261121/CRITICAL_PATH.md`, `…_agy/CRITICAL_PATH.md`), the conditional endpoint
    and H7/H6/H5/H4/H3/H2/H1 targets, Theorem 5.1 rows (`lead_thm51_rows34*`, `lead_row4_design`), the placement contracts
    (R3/R4), `JointExportR4`, `OriginalRealization`, `H1Output`, `MovedCores`, `Row3Output`, `InternalTower`, `Reembedding`, the
    Casson standardness and β/α association inputs, the shrinking tool's input. For each: file:line, who is supposed to PRODUCE
    an inhabitant (theorem name) or NO PRODUCER, and a status: INHABITED (compiled theorem, name it) / EMPTY (compiled theorem,
    name it) / CONDITIONALLY INHABITED (on what) / UNKNOWN.
T2. For the UNKNOWN ones, riskiest first (a structure with an equality or an exact-image field, a smoothness field at a
    corner/rim, a universally quantified field): try to prove `IsEmpty` (with the low/non-terminal hypotheses the consumer has) or
    `Nonempty` for the actual object. Each result is a compiled theorem in a module `VAA<Name>`; stop one at its strike limit.
T3. `VACUOUS_THEOREMS.md`: every accepted theorem whose statement is vacuous because an input is empty (name, file, the empty
    input), and for the register the ledger rows that lose credit; `REPAIRS.md` (≤ 60 lines): for each EMPTY input ONE smallest
    repair that keeps the consumer's proof valid and is inhabited by the actual object.
Done = T1 complete, at least five UNKNOWN inputs settled by compiled theorems in T2 (either way), T3, and the audit `VAAAudit`.
