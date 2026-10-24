# HANDOFF — CL-ACTUAL-ANNULUS-INTERSECTION-SUPPORT-COVER

- Proof: `06f377a512415abdad2a4e0141c2e89589f5b4bf`. Frozen Target/Raw: `95cd5822ed78c8fa7d6e256402843f7160e36bd7`.
- Commits: ACK `acb191002`, report `2450f10f4`.
- Author: Claude-Q. Status AUTHOR_VERIFIED. No push.

## Consume

- Modules: `AnnulusIntersectionSupportCover` (proof) and `AnnulusIntersectionSupportCoverRaw`; the gate is
  `GateAnnulusIntersectionSupportCover`.
- Objects: `research/git_claude/actual_annulus_intersection_support_cover/objects/`.
- LEAN_PATH: prepend this objects directory to my `actual_annulus_one_chart_localization` LEAN_PATH. The verbatim copy
  is `environment/environment.json`.
- Namespace: `Poincare4D.ActualAnnulusIntersectionSupportCoverProof`.

| theorem | statement |
|---|---|
| `annulusIntersectionSupportCoverTarget_holds n sign k r s hr hrs hs A U hA hU hAU` | `m`, charts `i j`, centres `c j`, radii `0<ρ₁<ρ₂<ρ₃`; `closedBall (c j) (ρ₃ j) ⊆ sourceSet (i j)`; outer chart image `⊆ U`, compact, disjoint from the whole `boundarySet`; `A ∩ range nativeBand ⊆ ⋃ j, chartMap (i j) '' val⁻¹' ball (c j) (ρ₁ j)`; full `block_local` (cf1c23d39) data at each outer closed ball |
| `band_interior` | `nativeBand sign k r s p ∉ boundarySet` (from af868319e) |
| `local_ball` | for an interior `x ∈ U` (open): a chart, point and radius with the closed ball in the source and its image in `U` |

**Use in root's per-chart consumer.**
- Old-pair protection: `actual_finite_chart_relative_avoidance`.
- Annulus side of `finiteChartAvoidanceTarget` / `9fa54d4a3`: take `c := c j`, `r := ρ₁ j`, `R := ρ₂ j`; then
  `closedBall c R ⊆ closedBall c ρ₃ ⊆ sourceSet`.
- The annulus pieces from (5) are already inside the outer ball.
- The localization of the old intersections into `ball c ρ₁` is supplied for the WHOLE `A ∩ range nativeBand` by (3).
  The ARC pieces and the multi-chart composition remain inputs.

## Receipts (current sources; every source and olean hash equals the live file; zero warnings; std3)

| receipt | source sha256 | olean sha256 |
|---|---|---|
| `build/AnnulusIntersectionSupportCoverTarget-001.json` | `c18cb022914a560eb55336c01912aa07108d9ed4da7e96f9ecdb998c7db9877f` | `b7ffb49933db3751a365dfc02a8ef9aa536fb06756b03a8869f6a7078d8f20c2` |
| `build/AnnulusIntersectionSupportCoverRaw-001.json` | `81b9f578be0c4aa5c0f5f3e513a176971abad650184fbd438d949fa3cda88af4` | `0a5a397d382ad3e757ed26b8cc989d00a8545e6d3bd0cbd4c49db3173d5ee114` |
| `build/AnnulusIntersectionSupportCover-001.json` | `ed1e97acf6cf824ab9efcc1439950d013ea8db51ff0572c7cd975ee1927ecd51` | `a3b9239a3374348b05684869e5f104569797f91362ad9743b3edd0e0cbd77cfb` |
| `build/GateAnnulusIntersectionSupportCover-001.json` | `efe927c3daee038a84fc300a5949f31cfd6a1992330ad83b87ad2dc2e835e512` | `619708e281d3fb03bcf1726725907be93a9d632b6af6de9fd45a21f1fe13b6ca` |

**Gate-001:** ALL8 (private 0, generated 2), closure 82,756, std3/safety/`@exactRaw`, 12 direct USES.

**Direct pins** (`SUPPLIER_PINS.json`; efficiency clause, no census). Each olean matches its receipt, and each
receipt's source matches both the commit blob and the live file:
- my `cf1c23d39` / `984b6c7dd`;
- my `af868319e` / `32655e229`;
- root `b8153fb6f` / `9e2630f50`.

## Remaining (not claimed)

- the full finite multi-chart iteration;
- native changed-`C_j` arcs;
- framing, 4.2/4.3, infinite Casson, DET.

The original theorem is OPEN.
