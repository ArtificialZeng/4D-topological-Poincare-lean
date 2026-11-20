# LEAD-R16-AGY-H1-I5 (time box: 100 minutes) — H1 improvement 5: the chain to `i5GeometryW R`

Read `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R16.md` first; it is binding.
Additional rules for the Antigravity CLI: do not use web search, URL reading, browser, image, scheduling, marketplace, plugin or
sub-agent tools; only file reading/writing inside the allowed paths and shell commands. Shell commands must be non-interactive.
Scope (write only here): `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_h1_i5_chain_r16` (module prefix `I5C`).

Frozen target: `i5GeometryW (R : OriginalRealization U) : Prop := improvementGeometry R 4 (seqProg (stepW i5Allowed))`, with
`i5Allowed := fun _ p k => p = .interior ∧ k = 2` (interior 2-handles attached in the frontier, both modes: "trading"), in
`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h1_handle_leaf/source/H1HandleTargetR2.lean`. Consumer:
`improveTargets_of_geometry` in `/Users/zeng/Lean4D-worktrees/integration/research/git_codex/lead_h1_i2_geometry`. Design notes:
`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h1_exchanges/PROOF_DAG.md` (row I5: I5a π1 of the compact frontier
finitely generated; I5b each generator bounds an embedded disk on one side — uses `R.simply_connected_at_infinity`; I5c back-and-
forth 2-handle trade inside the interior of W; I5d `Inv1–4` kept; Freedman F:3530–3536 asserts this without proof), Freedman's text
`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`.
Proved inputs you can use: the handle model `handleNeatTargetR2_holds` (closed), the I2/I3 packets in
`integration/research/git_codex/lead_h1_*` (embedded arcs, finite side homotopies and disks in a band, marked normal fields),
the chart-level general-position theorems in `integration/research/git_codex/lead_row4_general_position`.
Targets:
T1 (first 20 minutes). `LANE_STATUS.md` and `CHAIN.md`: every statement needed between what is proved and `i5GeometryW R` — exact
    proposed Lean statement, which clause of the target (`InvUpTo 5`, `HandleSiteR2` fields) it feeds, size class, and for each
    fundamental-group fact (finite generation for a compact manifold, the effect of attaching or removing a 2-handle, van Kampen)
    the library theorem that gives it (file and name in the tree or Mathlib) or NONE.
T2. Freeze the missing statements in `I5CStatements.lean` (official compile) and prove the compiled reduction
    `i5GeometryW_of_leaves`.
T3. Prove leaves, RISKIEST FIRST. Every leaf proved with no hypotheses counts; stop a leaf only at its strike limit.
Done = T1, T2 and at least one leaf proved or reduced by a compiled theorem to a smaller frozen statement, plus the audit module
`I5CAudit` (exact types, closure axioms).
