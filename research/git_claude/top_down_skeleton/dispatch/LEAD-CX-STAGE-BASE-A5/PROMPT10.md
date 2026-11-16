# LEAD-CX-STAGE-BASE-A5, continuation 10 (lead: Claude, 2026-11-16): the cone case, the local case, the endpoints

Accepted (gate `AcceptStageBaseA5R4e`, commit `7eaed87c20`): the fifteen shape comparisons, the outside case from the cone case, and
`smoothStage_of_A2certified_of_local_and_cone`. Good: the diagnosis held. Same scope, boundaries, prefix `SBA5`, output cap 8 KB (keep
inspections ≤ 60 lines), probe first, strikes = official builds. Two frozen cases remain; do them in this order.
1. CONE case (`boundaryConeCaseTargetR4_holds`), exactly as your HANDOFF l. 15 plans: the `FullPortCoordinates` record for the restricted raw
   parent chart at each frozen cone point, from `cone_neighborhood_fullPort`, `fullPortMap_injective`, the certificate's smooth local inverse of
   `jPolarR2` through depth zero, and the smooth local inverse of the physical `jDisk` polar map (`ThreeStageSmoothAtlas.contDiff_jDisk`,
   `jDiskInv_jDisk`, …) with the angular window and nonzero radii at boundary points. One module per bridge (≤ 300 lines).
2. LOCAL case, STRICT phases first (`η₀ < re < 1/2 − η₀`): plumbing window, domain stability on an open parent neighbourhood, both
   transition identities, then `common_from_model_neighborhood` and `plumbing_compat_shape`.
3. LOCAL case, the two ENDPOINT phases `re = η₀` and `re = 1/2 − η₀`. The lead read the definitions (`PCollStatementsR2.lean` l. 42–51,
   `PCollR2Sanity.lean` l. 26): on the cone side of the endpoint (`D̃/2 ≤ jSide j · X < η₀`) the weight `jWeightR` is `0`, so the collar is
   `jLocalR2` (the local polar point with radial part lowered by `jCut η₀ X · (D̃ − D)`), and for `jSide j · X ≥ η₀` the local formula equals
   `jLocalR2` by `jLocalR2_far`. So near an endpoint the collar is the SINGLE formula `jLocalR2` on both sides, read in the port chart. Use
   it: smoothness of `jLocalR2` directly from its definition (`jCut` is smooth; `regDepth` and `jLocalR` as in your local lemmas), invertible
   derivative at the endpoint because the correction term and its derivative vanish there (`Real.smoothTransition` is `0` on `(−∞, 0]`, so
   its derivative at `0` is `0`), hence the same derivative as the local formula. The smoothness worker is proving the same edge analysis at
   negative depth in `codex-desk/research/git_codex/lead_parent_collar_a2_tubes_smooth` (modules `PCTSEdge*`, read-only; reuse its
   statements if its objects are importable from your path — check by a probe; do not wait for it). An endpoint point also satisfies the
   cone case's hypotheses when `jSide j · X < η₀` fails only by equality: check whether the cone case's `FullPortCoordinates` construction
   extends to the closed endpoint (then the endpoint needs no separate argument).
4. `SBA5R4Close2`: `smoothStage_of_A2certified : pcollA2CertifiedTargetR2 → smoothStageTarget`. Audit `SBA5AuditR4f`, `REPORT.md` (list any
   40–70-line Mathlib-level sub-lemma for a weaker prover: exact statement and hints), `HANDOFF.md`.
If a frozen case is false at an endpoint, give the point and the two one-sided formulas with numbers. Final message (≤ 20 lines).
