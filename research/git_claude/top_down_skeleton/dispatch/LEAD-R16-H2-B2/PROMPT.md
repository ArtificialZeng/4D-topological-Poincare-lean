# LEAD-R16-H2-B2 (time box: 100 minutes) — H2 leaf B2: status of B2S1–B2S8 and the next producers

Read `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R16.md` first; it is binding.
Scope (write only here): `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h2_b2_chain_r16` (module prefix `B2C`).

Frozen programme: `B2SStatements.lean` (B2S1–B2S8) and the reduction `b2_of_leaves` in `lead_h2_b2_spike` (namespace
`Poincare4D.B2S`). Since 2026-11-16 the integration tree gained: `literal_b2s4 : B2S4` (`lead_h2_literal_birth`), the B2S5 finite
source shift, Euclidean boundary rank and relative curve avoidance (`lead_h2_finite_source_shift`, `lead_h2_disk_boundary_rank`,
`lead_h2_disk_curve_avoidance`), B2S6 marked non-local flow strip work, B2S7 original pair removal / survivor chart localization /
Lyapunov gluing (`lead_h2_b2s7_*`), and task records under `integration/coord/resumptions/20261118-return/` (names starting `H2-`).
Targets:
T1 (first 20 minutes). `LANE_STATUS.md`: for each of B2S1 … B2S8 the theorem proving the frozen statement (name, file, commit) or
    the exact named residual and where the latest work is (including unintegrated WIP in the `codex*` worktrees).
T2. Close the producer that is nearest to done (expected B2S5: the previous lead's route — reuse the compiled
    `euclidean_repair_preserving_compact`; split the disk into compact interior and protected rank shell; injective protected
    shell from the embedded boundary and local injection; `controlledSelfTransversality_raw` for the finite double-pair set).
T3. Then the next nearest (B2S7 or B2S6), same standard.
T4. If and only if every B2S1–B2S8 has a theorem: `b2_holds` by `b2_of_leaves`, with the audit module `B2CAudit`.
Done = T1 plus at least one frozen B2S statement newly proved with NO hypotheses (exact type checked in `B2CAudit`), or a compiled
reduction of it to smaller frozen statements. Do not restate or weaken B2S statements; `frozen_birth_chart_obstruction` concerned a
raw chart, not the frozen B2S4 (which `literal_b2s4` proves).
