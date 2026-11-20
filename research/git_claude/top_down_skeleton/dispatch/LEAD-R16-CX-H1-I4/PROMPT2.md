# LEAD-R16-CX-H1-I4, continuation 2 (time box: 60 minutes) — adjudicate the obstruction found by the paired run

`COMMON_R16.md` stays binding; same scope (`lead_h1_i4_chain_r16_cx`, prefix `I4X`). Your first run is accepted pending this check.
The other model, on the same brief, reports that the FROZEN target is obstructed. Its scope (now readable):
`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_h1_i4_chain_r16` — `source/I4CObstruction.lean`
(`not_seqProg_i4Allowed_of_clopen_obstruction`: a neat tail with a clopen frontier component in the interior stratum carrying a
nonzero class under `clopenObstructionMap` cannot reach `InvUpTo 4 n` by subtracted 2-handle batches), `HANDOFF.md` §"Geometric
witness X_bad", and its two proposed repairs (A: add a "frontier components meet the side" hypothesis; B: allow k = 1 subtracted handles).
Also note: `codex-2/research/git_codex/lead_h1_i3_chain_r16` proves mixed placement impossible in the frozen `HandleSiteR2`, while
your reduction "uses interior or mixed minus-side subtractions".
Targets:
T1. Is the obstruction real for the frozen `i4GeometryWR21 R`? Either (a) a compiled theorem that a tail satisfying the hypotheses
    the target actually grants (`InvUpTo 3 n`, the band and depth clauses of `improvementGeometry R 3 …`) can carry such a
    component and class — then say which of your seven leaves is false on it and prove that; or (b) a compiled theorem that the
    hypotheses exclude it (e.g. `Inv1`–`Inv3` or neatness force every frontier component to meet a side or kill the class).
T2. Mixed sites: does your reduction need `.mixed` placements? If yes, restate it with interior and half sites only, or prove it
    cannot be done.
T3. `VERDICT.md` (≤ 40 lines): frozen target TRUE AS STATED / FALSE AS STATED / UNDECIDED, the evidence theorems, and the ONE
    repair you recommend (smallest change that Freedman's argument F:3510–3529 supports and that `improveTargets_of_geometry`'s
    other hypotheses — in particular `stagesMeetFrontier R` — can discharge).
Final message ≤ 15 lines.
