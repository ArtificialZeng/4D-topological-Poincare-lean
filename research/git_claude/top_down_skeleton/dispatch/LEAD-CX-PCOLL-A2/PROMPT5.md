# LEAD-CX-PCOLL-A2, continuation 4 (lead: Claude, 2026-11-14): certified output; injectivity and embedding

Accepted by the lead's gate `AcceptPCollA2Small` (commit `cfa98fe25`): `junctionSmallTarget` freeze, small preparation (`η ≤ 1/128`), cone
membership, `boundary`, `off_outer`, and the conditional `pcollA2TargetR2_of_junctionSmall` with four `…Produced` predicates. Same scope,
boundaries, prefix `PCA2`, output cap 8 KB. Never edit or rebuild a module with an exit-0 receipt (other workers import your objects).
Strikes count official builds only; probe first. An unresolved step is a reason to TRY, split, and try again.

## Division of labour (binding)
- YOU: `FundamentalInjectivityProduced` and `EmbProduced`, and the certified output below.
- Another Codex worker will prove `OffTubesAnnulusProduced` and `SmoothNegProduced` in its own scope, importing your accepted objects. Do NOT
  work on those two; do not rename or change their definitions.

## Item 1 — certified output (small, do it first)
The SmoothStage chain (`/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_stage_base_assembly`, gate `AcceptStageBaseA5R4`) consumes
`pcollA2CertifiedTargetR2`, frozen in that scope's `SBA5R4Certified.lean` (`ParentJunctionCertified P`: the junction body at `P`'s OWN `η₀`,
`lam`, with some `ρ`, `radius + P.ε < ρ < 1/16`). The lead staged the byte-identical object in your `objects/` (provenance
`imports/SBA5R4Certified/PROVENANCE.json`; `dev/probe/ImpCert.lean` imports `PCA2MainS` and `SBA5R4Certified`, run 067 exit 0).
New module `PCA2Certified`: `pcollA2CertifiedTargetR2_of_junctionSmall` with EXACTLY the hypotheses of `pcollA2TargetR2_of_junctionSmall`
and conclusion `pcollA2CertifiedTargetR2`. The certificate is what `junctionSmallTarget` returns for your chosen `η₀` and profile (which
satisfies `L ≤ c`, `κ ≤ c η₀`), with your preparation's `ρ`; restate nothing, reuse your preparation lemmas.

## Item 2 — `FundamentalInjectivityProduced` (new modules `PCA2InjAngles`, `PCA2InjRegions`, `PCA2InjMain`, ≤ 300 lines each)
Your HANDOFF: same-cone injection needs an angular-window producer; cross-piece injection needs region ordering. Route:
(a) `PCA2InjAngles`: on the produced preparation (`η ≤ 1/128`, `κ/η ≤ 1/16`), the polar angle of `jPolarR2` on each cone piece stays in the window
your `PCA2Inj` lemmas assume — derive it from the explicit formula and the numeric bounds of `PLAN4.md` (state the window as an explicit
inequality first, check it numerically in `dev/num/`, then prove).
(b) `PCA2InjRegions`: each piece's image lies in its own region — cone `j` in `cReg (k, j)` (proved: cone membership), the local piece in the
local region, the outside piece in the outside region — and these regions are pairwise disjoint except along the shared phase boundaries,
where the pinned formulas agree (`local_formula`/`cone_formula`/`outside_formula` at the endpoints). Prove disjointness from the region
definitions, NOT by computing preimages.
(c) `PCA2InjMain`: combine within-piece injectivity (cones: certificate `InjOn`; local: `pcollInj_holds`; outside: explicit formula) with (b)
and your integer-shift bookkeeping.
## Item 3 — `EmbProduced` (`PCA2EmbMain`, ≤ 300 lines)
On each phase window: continuity (piecewise, closed cover by phase), injectivity (item 2), and openness of the image relative to the block
(local homeomorphisms: certificate `IsOpen` image + invertible derivative on cones, `pcollCornerHomeo_holds` on the local piece, the outside
formula), then `IsOpenEmbedding.of_continuous_injective_isOpenMap`. The zero-depth closed core: points map into the boundary set (your proved
`boundary` field); openness there is relative to the manifold-with-boundary chart of the block.
## Item 4
`PCA2MainS2`: the conditional theorem with only the two remaining predicates (`OffTubesAnnulusProduced`, `SmoothNegProduced`) as hypotheses,
for both `pcollA2TargetR2` and `pcollA2CertifiedTargetR2`. Cumulative throwing audit `PCA2Audit5`, `REPORT.md`, `HANDOFF.md` after each module.
Final message (≤ 25 lines): status per item, official exit codes, exact hypothesis lists, `HANDOFF.md` path.
