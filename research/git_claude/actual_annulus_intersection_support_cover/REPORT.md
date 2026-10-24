# REPORT — CL-ACTUAL-ANNULUS-INTERSECTION-SUPPORT-COVER

- Contract: integration `74a8afcea`.
- Author: Claude-Q (`agent/claude-q`), exclusive scope `research/git_claude/actual_annulus_intersection_support_cover/`.
- Commits: ACK `acb191002`, freeze `95cd5822e`, proof `06f377a51`.
- Status: AUTHOR_VERIFIED. Not independent semantic acceptance.

## Result

`Poincare4D.ActualAnnulusIntersectionSupportCoverProof.annulusIntersectionSupportCoverTarget_holds :
annulusIntersectionSupportCoverTarget` (`source/AnnulusIntersectionSupportCover.lean:57`) is compiled against the
FROZEN `exactRaw`.

For every original `n`, `sign`, `k` with `0<r<s<1`, ANY compact `A ⊆ FiniteKinkPlumbing.Space sign` and ANY OPEN `U`
with `A ∩ range nativeBand ⊆ U` (the only geometric premise), there are `m` and, indexed by `Fin m`, original charts
`i j`, centres `c j` and radii `0 < ρ₁ j < ρ₂ j < ρ₃ j` (`S/4 < S/2 < S`) with:
1. `closedBall (c j) (ρ₃ j) ⊆ sourceSet (i j)`;
2. `chartMap (i j) '' (val⁻¹' closedBall (c j) (ρ₃ j)) ⊆ U`;
3. `A ∩ range nativeBand ⊆ ⋃ j, chartMap (i j) '' (val⁻¹' ball (c j) (ρ₁ j))`;
4. each outer image is compact and `Disjoint` from the WHOLE `FiniteKinkBoundary.boundarySet sign`;
5. at every outer closed ball, the FULL one-chart band localization of `cf1c23d39` `block_local`: compact pieces, C∞
   coordinates in the ball, the literal `θ`, the EXACT parameter-set equality, the full mark, and the EXACT image
   equality.

An empty intersection gives the empty finite subcover, so `m = 0` is allowed. `range nativeBand` is the actual native
image, with every endpoint retained.

## Construction

- **Compact intersection.** `Z := A ∩ range nativeBand` is compact, because `range nativeBand` is the compact image of
  the compact `loopCircle × I` under root's continuous `nativeBand`.
- **Interiority** (`band_interior` `:28`). Each `nativeBand p` lies off `boundarySet` by my `af868319e` `ray_not_mem`,
  since the time `convexComb r s p.2 < 1` (`convexComb_lt_one`). This is the actual block law, not an input.
- **Margin ball** (`local_ball` `:35`).
  - Canonical `exists_chartMap` gives `i` and `q` with `chartMap i q = x`.
  - `O := val '' (chartMap i ⁻¹' U)` is open in `Ambient`, because `sourceSet i` is open.
  - `Metric.isOpen_iff` gives `ball q ε ⊆ O`; take `S = ε/2`, so `closedBall q S ⊆ O ⊆ sourceSet i` and the chart
    image of the closed ball lies in `U`.
- **Finite subcover.**
  - The open inner images `chartMap i '' (val⁻¹' ball q (S/4))` cover `Z`.
  - Mathlib `IsCompact.elim_finite_subcover` gives a `Finset`, reindexed by `Fin t.card` via `Finset.equivFin`.
  - The data is chosen by `Classical.choose` on a Σ-type.
- **Support facts.**
  - Compactness: my `cf1c23d39` `isCompact_chartImage`.
  - Disjointness from the WHOLE boundary: canonical `chartMap_not_mem_boundary`.
- **Local band.** `ActualAnnulusOneChartLocalizationProof.block_local` at `K := closedBall (c j) (ρ₃ j)`. This is the
  actual consumer of that producer.

There is no mathematical obstruction.

## Evidence

- **Official 4.35 builds** (my `cf1c23d39` environment verbatim, own objects prepended). All exit 0, zero warnings:

  | build | source sha256 | olean sha256 |
  |---|---|---|
  | Target-001 | `c18cb022…` | `b7ffb499…` |
  | Raw-001 | `81b9f578…` | `0a5a397d…` |
  | Proof-001 | `ed1e97ac…` | `a3b9239a…` |
  | Gate-001 | `efe927c3…` | `619708e2…` |

  Each receipt's source and olean hash equals the live file.
- **Gate-001**, derived from my `cf1c23d39` gate:
  - ALL8 owned declarations (private 0, generated 2: `_proof_k`);
  - every owned declaration std3, with no owned axiom, unsafe, partial or implementedBy declaration;
  - closure 82,756, no unsafe constant;
  - `@exactRaw`;
  - 12 direct USES: `block_local`, `isCompact_chartImage`, `ray_not_mem`, `convexComb_lt_one`, `nativeBand`,
    `nativeBand_continuous`, `exists_chartMap`, `chartMap_not_mem_boundary`, `isOpenEmbedding_chartMap`,
    `isOpen_sourceSet`, `boundarySet`, `IsCompact.elim_finite_subcover`;
  - collaring names: upstream 168, all via canonical `nodeBlock`.
- **Efficiency clause.** There is no whitelist, census or rebuild.
  - `SUPPLIER_PINS.json` pins 5 direct modules: my `cf1c23d39` (`AnnulusOneChartLocalization`), my `af868319e`
    (`TerminalRayBlockInterior`), root `b8153fb6f` (`TerminalCompactChartMain/Core/Target`).
  - For each, the olean equals its receipt, and the receipt's source equals both the commit blob and the live file.
  - Canonical `FiniteOrientationTransitions`, `FinitePhysicalInteriorCover` and `FiniteKinkBoundaryDefs`, and Mathlib,
    are used directly.
- **Probes.** `PROBE_PROVENANCE.md`; runs 001–003, all passing, all retained.

## Not claimed

- root's relative clearing and smooth-piece maintenance (not duplicated);
- the full finite multi-chart iteration (composing the per-ball moves);
- native changed-`C_j` arcs;
- framing, 4.2/4.3, infinite Casson, DET;
- the original theorem, which is OPEN.

Ultracode's multi-agent workflow was not used: the contract and the standing rules forbid new models and agents.
