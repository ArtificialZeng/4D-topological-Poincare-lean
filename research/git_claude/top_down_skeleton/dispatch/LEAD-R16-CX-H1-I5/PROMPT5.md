# LEAD-R16-CX-H1-I5, continuation 5 (time box: 100 minutes) — the I5 collar leaf: I5 from disk general position alone

`COMMON_R16.md` stays binding (non-vacuity rule at its end). Same scope, prefix `I5X`. Run 4 is accepted (the planar leaf is
proved; I5 now needs only `I5C.TransverseDiskApproximationLeaf U`). That leaf is reduced, in the I3 scope
(`codex-2/research/git_codex/lead_h1_i3_chain_r16`, READ-ONLY for you: `source/DGPStatements.lean`, `source/DGPI5.lean`
`transverseDiskApproximationLeaf_of_diskGeneralPosition`), to two inputs: `DiskGeneralPosition U` — the common disk-embedding
theorem, being proved there, NOT yours — and `I5GeneratorCollarLeaf U` (`DGPStatements.lean:99`), which is I5-specific and
unowned. It is yours now. First read that scope's `PROGRESS.md`: if it shows the collar leaf already under way there, say so
and go straight to T3.
Targets, in this order; stop one only at its strike limit; VACUOUS / NON-VACUOUS for every proved statement:
T1 (first 20 minutes) — is `I5GeneratorCollarLeaf U` TRUE as frozen? It quantifies over EVERY closed `X` with a neat frontier,
    EVERY open `B`, every `k` (including 0) and loops whose null-homotopies merely stay in `B`, and asks for REPLACED
    generators that are embedded frontier circles with smooth, injective, full-rank, RADIAL collars lying in
    `B ∩ interiorStratum U` with pairwise disjoint shells. Check degenerate inputs with compiled evidence: loops on a physical
    side or corner of the frontier; a null-homotopy that leaves the frontier on both sides or runs inside it; `B` thin around
    the loop; base points. If it is false or too strong, write `COLLAR_NOTE.md` with a compiled counter-instance and the MINIMAL
    repair that the consumer `transverseDiskApproximationLeaf_of_diskGeneralPosition` can still use (say which lines of
    `DGPI5.lean` change), freeze the repaired statement in YOUR scope, and prove that one. An independent review of the same
    file is running; its verdict reaches you through the lead.
T2 — the proof: generators made embedded and pairwise disjoint in the 4-dimensional frontier (1 + 1 < 4; normal generation is
    invariant under free homotopy and change of base path); a regular one-sided collar from the neat frontier's function;
    the given null-homotopy re-used inside `B` for the continuous extension; disjoint shells. Compiled non-vacuity on an
    actual frontier of the anchored realization with `k ≥ 1`.
T3 — exports: `transverseDiskApproximationLeaf_of_diskGeneralPosition'` and `i5GeometryW_of_diskGeneralPosition (R)
    (h : DiskGeneralPosition U) : i5GeometryW R` (or on the repaired collar statement), with a throwing audit.
Final message ≤ 12 lines: verdict on the frozen statement, what is PROVED non-vacuously, what is open, completion %.
