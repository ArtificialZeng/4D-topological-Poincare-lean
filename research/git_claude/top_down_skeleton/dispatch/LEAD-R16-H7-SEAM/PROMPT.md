# LEAD-R16-H7-SEAM (time box: 90 minutes) — H6/H7: the first trajectory seam of the itinerary

Read `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R16.md` first; it is binding.
Scope (write only here): `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h7_first_seam_r16` (module prefix `H7S`).

Context: the terminal chain is `poincare_of_actual_bare_proper_product` ← own-realization product ← `H7TargetR3` ←
`h6ToH7Target_holds` (conditional) ← `CertifiedChunks` ← `oneChunkExchangeTarget` ← H1…H5. Both critical-path analyses of today
(`claude-q/research/git_codex/lead_critical_path_20261121/CRITICAL_PATH.md`, `…_agy/CRITICAL_PATH.md`) find the certified exchanged
chunks and their itinerary unstaffed; H6's generic cancellation is proved (gate AcceptH6CancellationFull), the actual exchanged
presentation and the itinerary are open. The anchored realization is fixed once at the entry of the chain (lead decision).
Targets:
T1 (first 20 minutes). `LANE_STATUS.md`: the frozen statements between `oneChunkExchangeTarget` and `H7TargetR3` (names, files:
    `OneChunkTarget.lean` l. 28, 82, 206; the H456 gate `ActionR4.added_eq_successor`; `Itinerary.continuation`; the Diagram 10.6
    handoff), each PROVED / CONDITIONAL / OPEN, and the exact premises `Itinerary.continuation` needs at a seam between two
    consecutive exchanged chunks.
T2. Specify (frozen in `H7SStatements.lean`, official compile) and prove the first-to-last seam incidence and mark agreement
    needed by `Itinerary.continuation`, on the original exchanged chunks with the original pair of face reads: an audited adapter
    that plugs into `Itinerary.continuation` for that seam with every remaining same-point, coordinate or ownership premise named.
T3. If an implied premise fails: the exact counter-instance (compiled where possible) and ONE replacement field proposed to the
    lead, with the consumer step re-proved under it.
T4. `NEXT.md` (≤ 40 lines): the remaining seams and the remaining inputs of `CertifiedChunks`, as three-line briefs.
Done = T1, T2 (or T3) compiled officially with the throwing audit `H7SAudit`, and T4.
