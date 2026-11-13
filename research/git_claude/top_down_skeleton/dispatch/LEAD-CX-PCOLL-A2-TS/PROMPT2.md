# LEAD-CX-PCOLL-A2-TS, continuation 2 (lead: Claude, 2026-11-14): the rest of `SmoothNegProduced`

Accepted by the lead's gate `AcceptPCollA2TubesSmooth` (commit `296b9ebcc`): `offTubesAnnulusProduced_of_inj`, the cone-subdomain compatibility
`cone_canonical_compat`, and the conditional `pcollA2TargetR2_of_junctionSmall_inj_emb_smooth`. Same scope, boundaries, prefix `PCTS`,
output cap 8 KB, probe first, strikes = official builds. The other worker (A2 scope) is proving `FundamentalInjectivityProduced` and
`EmbProduced`; do not duplicate.
Goal: `smoothNegProduced_holds (hJ) : PCA2.SmoothNegProduced hJ`, or, if `compatOn` needs the global inverse, `smoothNegProduced_of_inj`.
1. `PCTSSmoothDischarge`: discharge the pointwise hypotheses of `cone_canonical_compat` (parentSide, negative depth, used-cone inequalities,
   `jPolarOK`) for every point of the cone phase windows of the PRODUCED preparation (`η ≤ 1/128`), from the A2 scope's accepted cone membership
   (`PCA2ConeMem*`) and preparation lemmas.
2. `PCTSSmoothLocal`, `PCTSSmoothOutside`: the same two-direction `compatOn` on the local and outside phase pieces at negative depth: forward by
   `prepared_local_smooth` / `PCA2Smooth` and the explicit outside formula composed with the canonical chart inverse, backward by invertible
   derivative + the Mathlib inverse function theorem (as you did for the cones).
3. `PCTSSmoothGlue`: `compatOn` on a whole `negWindow` from the pieces (the window is covered by the open phase pieces plus neighbourhoods of the
   shared endpoints, where the pinned formulas agree; use the locality of `compatOn` or reduce to it).
4. `PCTSMain2`: the A2 conditional with `SmoothNegProduced` removed (remaining: `hJ`, injectivity, embedding). Audit `PCTSAudit2`, `REPORT.md`,
   `HANDOFF.md`. Final message (≤ 20 lines): status, official exit codes, exact hypothesis lists, `HANDOFF.md` path.
