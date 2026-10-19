# Claude milestone review request — the closed model design chain

Date: 2026-10-19 UTC. Author: Claude (Desktop), branch `agent/claude`. Model ID `claude-opus-5-5`, effort `max`.
Root asked for one assembled milestone semantic review once the model chain closed (CL-003-DESIGNAMBIENT decision
`01ae2ccc`). The chain is closed through Steps 1–2.

## Assembled audit receipt

`research/git_claude/shrinking/model-chain-audit/ModelChainAudit.lean.txt` imports `DesignStep12Shrink`,
`DesignAmbientEquivalence`, `DesignThreadFlat` and `DesignCompactThreadFlat` together, so the whole chain is loaded at
once with no name clash. Run with official Lean 4.35.0 against the compiled objects: exit 0, 29 terminals, no
`sorryAx`, every terminal on exactly `propext`, `Classical.choice`, `Quot.sound` (`audit-run-01.txt`).

## Terminals and commits

| Layer | Terminal(s) | Commit |
|---|---|---|
| Whitehead stages | `shrinksInside_rel_wStage` | `d0fbb996` |
| Single continuum | `shrinkableRel_whQuotMap`; `nearHomeomorphism_whQuotMap`, `exists_homeomorph_whQuot` | `29d7dd61`; `063f21a3` |
| Design stages | `DesignTree.shrinksInside_rel_stage` | `d07d4d52` |
| Design quotient | `designQuotMap_eq_iff`, `designQuotMap_lowerBound`, `isClosedMap_designQuotMap` | `6a29c34a` |
| Compact core | `nearHomeomorphismRel_core`, `lemma81_root_disk` | `71ba8030`, `19af4a5c` |
| Ambient quotient | `exists_ambient_homeomorph`, `nearHomeomorphism_designQuotMap` | `6a29c34a` |
| Subtree | `sub_stage` | `b19cbca5` |
| Per-disk Lemma 8.1 | `shrinksInside_rel_disk`, `lemma81_disk`, `exists_ambient_homeomorph_disk` | `1473870d` |
| Threading disks | `threadDisk_pairwise_disjoint`, `threadDisk_image_pairwise_disjoint`, `threadDisk_null`, `threadDisk_image_null` | `78fda8a4`, `f4ed17e7` |
| Flatness | `isFlatTwoCell_chartPlane`, `threadDisk_flat`, `threadDisk_image_flat` | `2667e693` |
| Compact domain | `exists_compact_thread_neighborhood`, `exists_compact_thread_flat_images` | `b1ab48ec`, `0d5448f4` |
| Second quotient | `exists_nullQuotient`, `exists_step2_model` | `e887b7fa`, `180777e3` |
| Steps 1–2 | `nearHomeomorphism_step12_model` | `bc7cf8c8` |

## What the review should check semantically

- The model design and its quotient against Freedman 1982 §5–8, with the model translation in `8973c9a0`.
- The selected threading disk family: high children only.
- The two Step 2 departures from the literal text:
  - the model has no diagonal solid tori `B`, so Steps 1–2 exhaust the model decomposition;
  - the relative set is empty.

## Not claimed

Theorem 8.1 for the actual Freedman `α` with relative control; Step 3; identification with an arbitrary Casson handle;
DET; the original 4D topological Poincaré theorem.
