# LEAD-CX-PCOLL-A2-EMB, continuation 2 (lead: Claude, 2026-11-16): `ContinuousProduced`

Accepted (gate `AcceptPCollA2Emb`, commit `867bca7b00`): half-space invariance of domain, the block boundary charts, and
`embProduced_of_inj_of_continuous`. The invariance-of-domain route works; only whole-parent continuity is missing. Same scope, boundaries,
prefix `PCE`, HARD output cap 8 KB (you exceeded it in discovery: `grep -n`/`sed -n` ≤ 60 lines), probe first, strikes = official builds.
Goal: `theorem continuousProduced_holds (hJ : junctionSmallTarget) : PCE.ContinuousProduced hJ`, then
`embProduced_of_inj (hJ) (hI) : PCA2.EmbProduced hJ`.
Follow your own plan (HANDOFF "Continuation for the lead"), one module per item (≤ 300 lines):
1. `PCEPieces`: on the fundamental phase interval the four CLOSED phase pieces (`[0, η₀]` cone `false`, `[η₀, 1/2 − η₀]` local,
   `[1/2 − η₀, 1/2]` cone `true`, `[1/2, 1]` outside) and the closed core; on each, `producedMap` equals a formula that is continuous on the
   closed piece (extend each pinned formula to its closed piece).
2. `PCEAgree`: agreement on the overlaps. Facts from the frozen package (check by probes): cone↔local at `jSide j · X = η₀`:
   `jWeightR = 0` there and `jLocalR2 = jLocalR` by `jLocalR2_far` (`PCollR2Sanity`), so the cone formula equals the local formula at the
   endpoint; cone↔outside at `X = 0`: `jWeightR = 1`, `jPolarR2 = jOut`, and the port chart reads the outside collar as `jOut` (the identity
   `outsideInclusion (parentCoord q) = cdisk (k,j) ⟨jDisk … (jOut … q), _⟩` near the port; the A5 scope proved an "outside agreement" of this
   kind in `codex-2/research/git_codex/lead_stage_base_assembly/source/SBA5R4BoundaryCone.lean`, read-only); core↔pieces at depth `0`:
   `jPolarR2_core`, your bounded interpolation at zero regularised depth (`PCEInterpolation`).
3. `PCEPeriodic`: endpoint agreement after `phaseReduce` (phase `1 ≡ 0`: outside piece at `re = 1` versus cone `false` at `re = 0`).
4. `PCEGlue`: `ContinuousOn` on the parent side from the finite closed cover (`ContinuousOn.union_of_isClosed`-style lemmas; state the exact
   Mathlib lemma you use), then `continuousProduced_holds` and `embProduced_of_inj`.
Audit `PCEAudit2`, `REPORT.md`, `HANDOFF.md`. If an agreement fails (two formulas differ at a shared point), give the point and both values:
that would be a defect of the produced map, and the lead must know. Final message (≤ 20 lines).
