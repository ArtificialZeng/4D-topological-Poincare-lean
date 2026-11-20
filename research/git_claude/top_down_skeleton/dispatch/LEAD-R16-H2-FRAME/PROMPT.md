# LEAD-R16-H2-FRAME (time box: 90 minutes) — H2: one compiled frame from the frozen `H2TargetR21` down to named leaves

Read `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R16.md` first; it is binding.
Scope (write only here): `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h2_frame_r16` (module prefix `H2F`).

Why: H1 is now assembled modulo three leaves (`h1Target_of_i3_i4_i5`, gate AcceptH1ModuloI345; the anchored realization is chosen
once at the entry of the H1–H6 chain — lead decision). H2 has no such frame: the register of 2026-11-16 lists 38 open H2 entries, of
which 9 are NOT STATED in Lean and 7 UNKNOWN (`claude-q/research/git_codex/lead_obligation_register/OBLIGATIONS.md`, rows `R15.H2.*`),
and the continuation of 2026-11-18 added many `lead_h2_*` packets. The lead needs ONE theorem that says exactly what is left.
Design sources: `claude-q/research/git_claude/lead_h2_export_r5/PROOF_DAG.md` (leaves A1–A4, B1–B4, C1–C3, D1–D2, E1–E3, MIDDLE,
JOINT, FLOW, INIT, SUPPORT, PAIRS, ORBITS, IDENT, COMPARE), the H3 design's use of the H2 export
(`claude-q/research/git_claude/lead_h3_design/PROOF_DAG.md`, `JointExportR4`), `H2TargetR21` and its reductions
(`grep -rn "H2TargetR21" /Users/zeng/Lean4D-worktrees/integration/research --include=*.lean -l | head`).
Targets:
T1 (first 25 minutes). `LANE_STATUS.md`: one row per H2 leaf of the design: its exact Lean statement (name, file) or NOT STATED;
    PROVED (theorem, file, commit) / REDUCED (to what) / OPEN; the packets of 2026-11-18 that feed it; a size class for the
    residual. Mark every leaf whose frozen statement is known false or too general (B2S1, B2S7: see
    `codex-3/research/git_codex/lead_h2_b2_chain_r16/HANDOFF.md`; a repair `B2R2` is in progress there — refer to it, do not redo it).
T2. `H2FStatements.lean` (frozen, official compile, `STATEMENT_FREEZE.sha256`): a Lean statement for EVERY leaf that is NOT STATED,
    following the design documents literally, each with a doc-comment citing the design line and Freedman's text line. State them
    for the anchored realization and the H1 output actually produced (`H1Output R`), never for arbitrary data (the B2 lesson: a
    universally quantified leaf over degenerate inputs is false). Where the design is not precise enough to state a leaf, write
    the most specific statement you can defend and list the open choice in `DESIGN_QUESTIONS.md` (≤ 40 lines) for the lead.
T3. `h2Target_of_leaves`: the frozen `H2TargetR21` (at the anchored realization) from the named leaves — reuse every accepted
    reduction; every hypothesis must be a named `def … : Prop` that is either frozen elsewhere or in `H2FStatements`.
    `H2FSanity.lean`: no leaf of `H2FStatements` is refutable by the degenerate instances that refuted B2S1 (state and prove the
    relevant non-vacuity facts), and no leaf is trivially true.
T4. `WAVE.md` (≤ 50 lines): the H2 leaves ordered by (on the path, size, dependence), each as a three-line brief for a 90-minute
    worker run, marking which pairs are independent enough to give to two models at once.
Done = T1–T3 compiled officially with the throwing audit `H2FAudit`, and T4.
