# LEAD-R16-CX-H1-I4S2 (time box: 110 minutes) — the last H1 geometry: Stage 2 of I4

Read `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R16.md` first; it is binding — above all
its non-vacuity rule and its last section (one environment per scope; no unsafe or well-founded recursion in owned modules).
Scope (write only here): `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_h1_i4_stage2_r16_cx` (module prefix `I4S`);
make it with the lead's scope tool on top of the I4 scope's `continuation4` environment plus the I3 and I5 scopes' built
objects named below. Everything else is READ-ONLY.

Where H1 stands. `H1Target` needs `i3GeometryW`, `i4GeometryWR22`, `i5GeometryW`. I5 is CLOSED (`I5X.i5GeometryW_holds`,
`codex-2/research/git_codex/lead_h1_i5_chain_r16_cx/r6`). I3 is down to five small leaves, with the disk-embedding theorem
proved (`DGP.diskGeneralPosition_holds`, `codex-2/research/git_codex/lead_h1_i3_chain_r16`). I4 was frozen an hour ago as R23
(`codex-4/research/git_codex/lead_h1_i4_chain_r16/continuation4/source/I4CStatementsR23.lean`, `CHANGES_R23.md`; gate passed):
`i4GeometryWR22_of_stage1_stage2_R23` reduces it to Stage 1.5 `I4Stage1ArchFree R` (another worker, in that scope — do not
touch) and Stage 2: `I4BandRelPi1Leaf R`, `I4Stage2ArchFreeR23 R` (which uses `I4NullLoopInteriorCollar`). Stage 2 is yours.
What is already proved there and must be reused, not rebuilt: Stage 2 step 1 without any Hurewicz theorem
(`h2_minusBoundary_equiv_h1_frontier_rel_side`, `h1_frontier_surj_h2_of_archFree`, `exists_loop_rep_h2_of_connected_frontier`),
finite generation (`i4CompactH1FG_holds`, `i4FiniteGenH2_holds`), the single-handle theorems
(`invUpTo_three_of_single_interior_subtract`, `traceH1_subsingleton_of_single_interior_two`,
`h2_quotient_surjective_of_single_interior_two`).
Targets, in this order; stop one only at its strike limit; VACUOUS / NON-VACUOUS for every proved statement:
T1 (first 25 minutes) — truth before proof. For each of the three statements: degenerate inputs (rank bound 0, `b₁ = b₂`, a
    tail whose frontier is disconnected but arch-free, a null loop that is constant or lies on a physical side); what
    inhabits the inputs on the anchored realization. A compiled counter-instance and the minimal repair if one is false —
    frozen in YOUR scope, with the one-line change needed in `i4GeometryWR22_of_stage1_stage2_R23`.
T2. `I4NullLoopInteriorCollar`: a continuous disk in an open interior set with boundary on the frontier gives an
    `InteriorDiskRequest … .subtract` with the same boundary class. The pieces exist: the I5 circle germ theorem
    (`i5InteriorCircleGermApproximationLeaf_holds`: regular embedded circle germs, free homotopies in the band), the disk
    theorem, and the I3 construction of the exact `InteriorDiskRequest` from an isolated interior contour (I3 run 4,
    `I3C…`; that scope is under an environment repair — if a module of it does not import, use its earlier environment record
    and say so).
T3. `I4BandRelPi1Leaf R`: relative π₁ of a band from the invariants (`InvUpTo 3`) and the level structure of `R`.
T4. `I4Stage2ArchFreeR23 R`: the uniform sequence of single moves — one generator loop of the relative `H₂` (step 1), its
    null-homotopy in the band (T3), the collar request (T2), one interior 2-handle subtraction, the rank bound drops
    (`H2GenBound`), repeat `r` times; then `InvUpTo 4`.
T5. `i4GeometryWR22_of_stage1 (R) : I4Stage1ArchFree R → i4GeometryWR22 R`, with a throwing audit.
Residues as NAMED statements with exact types. Final message ≤ 14 lines, starting with "Stage 2 leaves: 3 → N open".
