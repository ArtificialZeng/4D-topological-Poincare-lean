# CL-003-COMPACTTHREADFLAT — Delivery B handoff

Date: 2026-10-19 UTC. Author: Claude (Desktop), branch `agent/claude`. ACK `10d41aa7`; Delivery A `b1ab48ec`
(handoff `0dbc5bd0`); Delivery B proof commit `0d5448f4`. Model ID `claude-opus-5-5`, effort `max`.

## Source and commands

- `research/git_claude/shrinking/DesignCompactThreadFlat.lean` (101 lines), sha256
  `ca125e16b8efcd4597bd5fe05549fcad61b6ae6afd4a845154b71a9f89f49183`; it imports `DesignCompactStep2` (`b1ab48ec`).
- `leancheck.sh` (official Lean 4.35.0, pinned LEAN_PATH): exit 0, zero errors, zero warnings, first run
  (`compile-B-run.txt`).
- Independent audit (`axcheck-B-source.lean.txt`): the packet's producer and combined terminal are restated verbatim
  and proved by the committed theorems. Exit 0, no `sorryAx`; only `propext`, `Classical.choice`, `Quot.sound`
  (`axcheck-B-run.txt`).

## Delivery B

- `nearHomeomorphismRel_threadDisk_on_compact {K} (hK : IsCompact K) (hcore : D.stage e 0 ⊆ K) (i) :
  NearHomeomorphismRel (restrictPiece (D.designQuotMap e he) K) {x : K | (x : X) ∈ D.threadDisk e i}`.
  - It applies `nearHomeomorphismRel_restrictPiece` with `C = K`. The root disk uses `shrinksInside_rel_stage`; a
    high child uses `shrinksInside_rel_disk (k+1)` with the shifted defining sequence `shiftAdd`. The stages lie in
    `K` by `stage_subset_stage_zero` and `hcore`.
  - It is the off-free version of `nearHomeomorphismRel_restrictPiece_off`, so no `mono_set` weakening is needed.
  - The literal original map is used; no ambient homeomorphism is restricted and no image equality is presumed.
- `exists_compact_thread_flat_images`, the exact packet terminal, for the concrete `K = compactNbhd e δ` of Delivery A
  with the radius produced. For each selected disk it gives:
  - an interior flat 2-cell of `K`;
  - the relative near-homeomorphism;
  - an interior flat 2-cell of the actual compact image `π '' K`, by `NearHomeomorphismRel.image_flatTwoCell`
    between the subtype metric spaces.
- Existing APIs referenced, not rebuilt: `continuous_restrictPiece` (also as
  `continuous_restrictPiece_designQuotMap`) and `surjective_restrictPiece`. Also `compactSpace_image_of_compact`,
  `threadDisk_image_null_on_compact` and `threadDisk_image_pairwise_disjoint_on_compact`. The last two are direct
  transfers of `f4ed17e7` and `78fda8a4`, not the DS-041 generic API.

## Honest limit (not claimed)

This is not yet `hflat₂` for a second quotient. That requires the original second quotient `α₂` of `π '' K` and the
identification of its nontrivial fibres with exactly these image disks. Also open: the relative set `A` of
Theorem 8.1 and `hdisj₂` against it, Step 3, the actual Freedman `α`, arbitrary Casson standardness, DET, Poincaré.
