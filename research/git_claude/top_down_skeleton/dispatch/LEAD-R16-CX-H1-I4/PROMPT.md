# LEAD-R16-CX-H1-I4 (time box: 100 minutes) — H1 improvement 4: the chain to `i4GeometryWR21 R`

Read `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R16.md` first; it is binding.
Scope (write only here): `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h1_i4_chain_r16_cx` (module prefix `I4X`).

Frozen target: `i4GeometryWR21 (R : OriginalRealization U)` — find its definition with
`grep -rn "def i4GeometryWR21" /Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h1_handle_leaf/source`; it is
`improvementGeometry R 3 (…)` with subtracted 2-handles (`i4Allowed`: mode `.subtract`, k = 2). Consumer: `improveTargets_of_geometry`
in `/Users/zeng/Lean4D-worktrees/integration/research/git_codex/lead_h1_i2_geometry` (H1 needs I2, I3, I4, I5 and the frontier
condition). Design notes: `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h1_exchanges/PROOF_DAG.md` (row I4:
I4a `H2(tail, ∂⁻)` finitely generated — compact commensurability with (W,V), Freedman p. 442; I4b generators represented by embedded
2-handles — needs `Inv3` and Hurewicz; I4c subtraction and the new defining function; I4d `Inv1–3` kept; parity of `sel`), Freedman's
text `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt` (F:3510–3529).
Proved inputs you can use: the handle model `handleNeatTargetR2_holds` (closed), the I2/I3 packets in
`integration/research/git_codex/lead_h1_*`. The previous lead's note: the first I4 leaf should be the concrete collar/excision
equivalence for the actual minus side and the neat tail, respecting the collar buffer at the frontier.
Targets:
T1 (first 20 minutes). `LANE_STATUS.md` and `CHAIN.md`: every statement needed between what is proved and `i4GeometryWR21 R` — exact
    proposed Lean statement, which clause of the target it feeds, size class, and for each homological fact (excision, long exact
    sequence, Hurewicz, finite generation) the library theorem that gives it (file and name in the tree or Mathlib) or NONE.
T2. Freeze the missing statements in `I4XStatements.lean` (official compile) and prove the compiled reduction
    `i4GeometryWR21_of_leaves`.
T3. Prove leaves, RISKIEST FIRST. Every leaf proved with no hypotheses counts; stop a leaf only at its strike limit.
Done = T1, T2 and at least one leaf proved or reduced by a compiled theorem to a smaller frozen statement, plus the audit module
`I4XAudit` (exact types, closure axioms).

Paired run: another model works on this same brief in the sibling scope `lead_h1_i4_chain_r16`. Do not read that scope; the lead compares the two results.
