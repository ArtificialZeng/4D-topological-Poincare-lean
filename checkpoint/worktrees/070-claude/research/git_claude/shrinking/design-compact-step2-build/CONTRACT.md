# Compact Step 2 domain — contract stated before implementation (named successor of CL-003-THREADFLATNESS)

Date: 2026-10-19 UTC. Author: Claude (Desktop), branch `agent/claude`. Model ID `claude-opus-5-5`, effort `max`.

This is the explicit next obligation named in `design-thread-flatness-build/HANDOFF.md` and in root's chat message
("the compact-neighbourhood K consumer"). It is author work in a new file `DesignCompactStep2.lean`, plus one
reported strengthening of my own producer. It does not touch DS-041 (DeepSeek's generic compact-carrier
`NullFamily` / `LargeFiberValues` API): nothing below re-proves that API.

## Objects

For the original `D`, metric `X`, `e`, `he`, and any `δ > 0` with `cthickening δ (solidTorus 2) ⊆ e.source`
(such `δ` exists by compactness):

- `K := e '' cthickening δ (solidTorus 2)`, compact;
- `π := D.designQuotMap e he`;
- `πK := restrictPiece π K : K → π '' K`, between compact spaces;
- `dK i := {x : K | (x : X) ∈ D.threadDisk e i}`.

## Targets

1. `isCompact_compactNbhd`; `stage_zero_subset_interior_compactNbhd`, meaning `D.stage e 0 ⊆ interior K`;
   `stage_subset_compactNbhd`.
2. `nearHomeomorphismRel_compactNbhd_threadDisk (i) : NearHomeomorphismRel πK (dK i)`, the per-disk Lemma 8.1 on
   the compact `K`.
3. `threadDisk_flat_compactNbhd (i) : IsFlatTwoCell (dK i)`, so every selected disk, the root disk included, is an
   interior flat 2-cell of `K`. Also `threadDisk_image_flat_compactNbhd (i) : IsFlatTwoCell (πK '' dK i)`.
4. `NullFamily dK` and `NullFamily (fun i => πK '' dK i)`; pairwise disjointness of `dK` and of `πK '' dK i`.

Producer strengthening, reported separately: `exists_flatChart_subset` in `ChartPlaneFlat.lean`. For any open
`V ⊆ e.source` containing the original disk, the flat chart has range in `e '' V`. The proof is the same
construction with the thickening taken inside `V`. `isFlatTwoCell_chartPlane` keeps its exact statement and becomes
the case `V = e.source`.

## Not in this contract (root's choice)

- The second quotient `α₂`, which collapses the images of the disks, together with its fibre conditions
  `hfib` and `hnt`.
- The global relative set `A` of Theorem 8.1, and `hdisj₂` against `α₁ '' A`. If `A` contains `frontier` of the
  core, the root disk's boundary circle meets it, so this needs root's decision.
- Step 3, Casson-handle identification, DET, the main theorem.
