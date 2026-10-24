# REPORT — CL-ACTUAL-FINITE-NATIVE-BAND-CORE

- Contract: integration `965284265`.
- Author: Claude-Q (`agent/claude-q`), exclusive scope `research/git_claude/actual_finite_native_band_core/`.
- Commits: ACK `75e85f9c9`, freeze `a7752ceb1` (committed BEFORE the proof), proof `06f540abb`.
- Status: AUTHOR_VERIFIED. Independent semantic acceptance is separate.

## Theorems

| theorem | line |
|---|---|
| `Poincare4D.ActualFiniteNativeBandCoreProof.finiteNativeBandCoreTarget_holds : ActualFiniteNativeBandCoreNext.finiteNativeBandCoreTarget` | `source/FiniteNativeBandCore.lean:62` |
| `merged_bands` | `:31` |
| `specializes_single_band : ActualChartTargetCoreClearing.targetCoreClearingTarget` | `:183` |
| `exact_consumer` | `:193` |

The setting: a finite `κ : Type`, `k : κ → Fin n`, `r s : κ → I` with `∀ l, 0 < r l < s l < 1`, and
`B := ⋃ l, range (nativeBand sign (k l) (r l) (s l))` LITERALLY. The empty family is allowed.

**(1) Finite-band target-core clearing.** This is the ENTIRE root `d08bf1215` `targetCoreClearingTarget`, field for
field, with all its inputs. It has the same `Cutoff ρ (closedBall z b) (ball z R)`, `‖v‖ < min ε (b-a)`,
`IsotopyControl`, forward and inverse chart marks, joint continuity, `H 0 = id`, stationarity after 1, common compact
support, the physical boundary fixed, the `P`-protection at all times in both directions, `SmoothChartTransport` and
the displacement margin. The final clause becomes
`Disjoint (H 1 '' (⋃ j, chartMap (c j) '' val⁻¹' (f j '' D j))) (B ∩ chartMap i '' val⁻¹' closedBall z a)`.

There is ONE common `ρ`, `v`, `h` and `H` for ALL bands. They come from ONE call of root's GP producer
`finiteChartRegularAvoidanceTarget_holds` (`06e3707c9`) on the MERGED band family. This is not a sequence of per-band
moves, so no earlier disjointness is assumed to survive later moves.

**(2) Finite-band support cover.** For compact `A` and open `U` with `A ∩ B ⊆ U` there are finitely many original
charts, centres and radii `0 < ρ₁ < ρ₂ < ρ₃` with:
- the outer closed balls inside the source;
- the outer images compact, in `U`, and disjoint from the whole physical boundary;
- the inner images covering ALL of `A ∩ B`;
- for every outer ball `j` and EVERY band `l`, the full per-band `cf1c23d39` `block_local` data: exact original
  parameter set, mark and image.

There is no cover or interiority input.

## Proof

- **`merged_bands`.** Apply `block_local` to each band at the same compact `K` and choose the data. The merged family
  is indexed by `Σ l, Fin (m l)` and keeps the band label `l`. It is finite, and
  `⋃ chart images = (⋃ l, range nativeBand_l) ∩ chartMap i '' val⁻¹' K` EXACTLY, via `iUnion_sigma`,
  `iUnion_inter` and the per-band image equalities.
- **(1)** is root's `TargetCoreMain` proof with `block_local` replaced by `merged_bands`, and `Fin m` by the merged
  index:
  - my `e95956e5f` curve localization of all current arcs at `closedBall z b`;
  - ONE avoidance call with the localized arcs against the merged bands;
  - the margin `‖v‖ < min ε (b-a)`;
  - root's inverse-displacement argument, UNCHANGED. A point of `H 1 '' (arcs)` in `B ∩ chartMap i '' closedBall z a`
    has its original preimage within `b` of `z`, so it lies in the localized arc region, where the merged avoidance
    applies.
- **(2)** is my `06f377a51` argument with `B`:
  - `B` is compact as a finite union of the compact ranges;
  - every point is `nativeBand_l p`, interior by `band_interior` (af868319e);
  - `local_ball`, the finite subcover and `Fin m` reindexing;
  - `isCompact_chartImage` and `chartMap_not_mem_boundary`;
  - `block_local` for every band at every outer ball.

## Specialization to one band (recorded, not silent)

`specializes_single_band` takes `κ = Unit`, `k = fun _ => k₀`, `r = fun _ => r₀`, `s = fun _ => s₀`. Then
`⋃ _ : Unit, range nativeBand = range nativeBand` (`iUnion_const`), and it PROVES root's unchanged `d08bf1215`
`targetCoreClearingTarget` from (1). Root's single-band theorem and its proof stay as they are.

## Evidence

- **Official 4.35 builds** (root `d08bf1215` `actual_chart_target_core_clearing` LEAN_PATH verbatim, with own objects and
  my `06f377a51` objects prepended). All exit 0, zero warnings:

  | build | source sha256 | olean sha256 |
  |---|---|---|
  | Target-001 | `850a74dc…` | `2ed7c476…` |
  | Raw-001 | `34062536…` | `335804d8…` |
  | Proof-001 | `cadade96…` | `877ee19d…` |
  | Gate-001 | `2934e167…` | `812f269a…` |

  Each receipt's source and olean hash equals the live file.
- **Gate-001**, derived from my `bce3e76d3` gate:
  - ALL9 owned declarations (private 0, generated 2), every one std3, `specializes_single_band` included;
  - no owned axiom, unsafe, partial or implementedBy declaration;
  - closure 86,290, no unsafe constant;
  - `@exactRaw`;
  - 11 direct USES: `finiteChartRegularAvoidanceTarget_holds`, `block_local`, `isCompact_chartImage`,
    `smoothPieceLocalizationTarget_holds`, `local_ball`, `band_interior`, `nativeBand_continuous`,
    `chartMap_not_mem_boundary`, `merged_bands`, `Set.iUnion_sigma`, `IsCompact.elim_finite_subcover`;
  - collaring names: upstream 168, all via canonical `nodeBlock`.
- **Efficiency clause.** There is no whitelist, census or rebuild. `SUPPLIER_PINS.json` pins 6 direct modules: root
  `d08bf1215` (`TargetCoreTarget`), root `06e3707c9` (`FiniteChartRegularMain`), root `b8153fb6f`
  (`TerminalCompactChartCore`), and my `cf1c23d39`, `e95956e5f` and `06f377a51`. For each, the olean equals its
  receipt, and the receipt's source equals both the commit blob and the live file.
- **Probes.** `PROBE_PROVENANCE.md`; runs 001–005. Runs 001 and 003 failed with ordinary errors and are retained.

## Not claimed

- the full finite multi-chart iteration (root);
- 4.2/4.3 changed-`C_j` arcs;
- infinite Casson, Whitney/DET;
- the original theorem, which is OPEN.

Ultracode's multi-agent workflow was not used: the contract and the standing rules forbid new models and agents.
