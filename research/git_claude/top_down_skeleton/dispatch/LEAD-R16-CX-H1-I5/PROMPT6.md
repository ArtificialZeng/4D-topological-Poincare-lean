# LEAD-R16-CX-H1-I5, continuation 6 (time box: 110 minutes) — close I5: the circle approximation leaf

`COMMON_R16.md` stays binding (non-vacuity rule at its end). Same scope, prefix `I5X`. Run 5 is accepted (gate AcceptH1I5Collar).
Two facts since you started. (1) `DGP.diskGeneralPosition_holds` is PROVED and accepted
(`codex-2/research/git_codex/lead_h1_i3_chain_r16/source/DGPConclusion.lean`, gate AcceptH1DiskGeneralPosition; READ-ONLY,
its owner is working there now — base a sub-scope on that scope's built objects, do not write into it). (2) An independent
review judged your collar statement and `DiskGeneralPosition` true (`claude-q/research/git_codex/lead_review_h1_agy/REVIEW_DGP.md`).
So I5 is ONE leaf from closed: `I5InteriorCircleGermApproximationLeaf U`.
Targets, in this order; stop one only at its strike limit; VACUOUS / NON-VACUOUS for every proved statement:
T1. `I5InteriorCircleGermApproximationLeaf U`: finitely many continuous loops in the interior part of a neat frontier, inside
    an open band `B`, are freely homotopic in `B` to pairwise DISJOINT regular embedded circle germs. The frontier is a regular
    4-dimensional level set, so this is general position in dimension 1 + 1 < 4. Reuse, do not rebuild: the multi-chart
    induction of the disk theorem in the I3 scope (`DGPChartSmoothing`, `DGPAtlasSmoothing`, `DGPNullAvoidance`,
    `DGPBadParameters`, `DGPEmbeddedStability`, `DGPChartFamily`, `DGPCompactCompare`) specialised to a circle source; work
    in flow-box charts of the frontier (frontier × interval, from the neat frontier's regular function and your full-rank
    radial collar) or do the general position in the 5-dimensional carrier and push back along the transverse flow —
    choose the shorter and say which. The free homotopies must stay in `B`; the radial germ comes from your actual-frontier
    collar construction. Check `k = 0` and a loop that is constant.
T2. `i5GeometryW_holds (R : OriginalRealization U) : i5GeometryW R` with NO hypothesis (your export + the disk theorem + T1),
    and a throwing audit `I5XAudit6` whose closure walk goes through the I3 scope's modules and the staged library modules.
T3. Non-vacuity on the actual anchored frontier with `k ≥ 1`.
If T1 does not close, the residue is ONE named statement with exact type, as small as you can make it.
Final message ≤ 12 lines, starting with "I5: CLOSED" or "I5: one leaf open — <name>".
