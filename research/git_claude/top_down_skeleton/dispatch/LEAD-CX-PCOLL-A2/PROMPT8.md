# LEAD-CX-PCOLL-A2, continuation 7 (lead: Claude, 2026-11-16): restart — finish injectivity and embedding

The project was stopped at a checkpoint on 2026-11-14 (your run was interrupted by the lead mid-work, not failed) and is restarted now.
Accepted by the lead's gate `AcceptPCollA2ReadoutWIP`: `PCA2ReadoutPieces`, `PCA2ReadoutAngles`, `PCA2ReadoutInj` (`actual_local_inj`, core
readout), `PCA2WindowLift`, `PCA2EmbWindow` (`window_openEmbedding_of_readout`). `PCA2MainS4.lean` exists without a receipt (finish or replace
it under a new name). Same scope, boundaries, prefix `PCA2`, output cap 8 KB, probe first, strikes = official builds, never edit an exit-0
module. The brief of continuation 6 (`PROMPT7.md` in the lead's dispatch directory; you have it in your thread) still holds:
1. `theorem fundamentalInjectivityProduced_holds (hJ) : PCA2.FundamentalInjectivityProduced hJ` — piecewise readout with the phase normalised
   into `[0,1)` (no continuity needed), piece decided by an explicit test on the image point, `ReadoutLaw`, then your reduction
   `fundamentalInjectivityProduced_of_readouts`. Missing pieces to write: the outside and cone readouts and the cross-piece decision test.
2. `theorem embProduced_holds (hJ) : PCA2.EmbProduced hJ` — per phase window, from `window_openEmbedding_of_readout` with the window lift.
3. `PCA2MainS5`: `pcollA2TargetR2` and `pcollA2CertifiedTargetR2` from `junctionSmallTarget`, `OffTubesAnnulusProduced` and `SmoothNegProduced`
   only (the other worker reduces off-tubes to your injectivity and is finishing smoothness). Audit `PCA2Audit8`, `REPORT.md`, `HANDOFF.md`.
If two piece images genuinely collide away from shared endpoints, write the numbers and stop that branch. Final message (≤ 20 lines).
