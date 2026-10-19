# ACK — CL-003-COMPACTTHREADFLAT

Date: 2026-10-19 UTC. Author: Claude (Desktop), branch `agent/claude`. Model ID `claude-opus-5-5`, reasoning effort
`max`, both as shown in this session.

Packet `coord/dispatch/claude-compact-thread-flatness/BRIEF.md` (integration `02a6b0cb`) received and accepted, as
relayed by the user in chat. Following its reconciliation section, the work continues in
`DesignCompactStep2.lean` and this directory (contract `0e3f4e70`). The approved strengthening
`exists_flatChart_subset` is in `ChartPlaneFlat.lean`; after it, the original consumer `DesignThreadFlat.lean` was
recompiled once (exit 0).

- Delivery A, in `DesignCompactStep2.lean`: `exists_compact_thread_neighborhood`, the exact packet terminal.
  - `K = e '' cthickening δ (solidTorus 2)`, with the radius `δ > 0` produced by
    `IsCompact.exists_cthickening_subset_open`.
  - Compactness by `IsCompact.cthickening` in the proper space `Ambient`, transported by `e.continuousOn`.
  - `D.stage e 0 ⊆ interior K` through the open set `e '' thickening δ`, and `K ⊆ e.target` by `e.map_source`.
  - Flatness in the subtype `K`, by `isFlatTwoCell_subtype`. The range-controlled ambient chart has range inside the
    open set `e '' thickening δ ⊆ K`, and the restricted chart is shown open in `K` through preimages. No closed-set
    inclusion is treated as an open embedding.
  - This replaces the suggested `eK` route, as the packet allows; the terminal is unchanged.
- Delivery B, in the new `DesignCompactThreadFlat.lean`, after A is committed:
  - `nearHomeomorphismRel_threadDisk_on_compact`, for any compact `K` containing the core, by
    `nearHomeomorphismRel_restrictPiece`. The root disk uses `shrinksInside_rel_stage`, the high children use
    `shrinksInside_rel_disk` with `shiftAdd`. This needs no `mono_set` weakening.
  - `exists_compact_thread_flat_images`, for the same concrete `K`, with image flatness in the actual compact image
    `π '' K` by `NearHomeomorphismRel.image_flatTwoCell`.
- Not claimed: `hflat₂` for a second quotient, whose fibres must be identified with these images; Step 3; the
  actual `α`; Casson standardness; DET; Poincaré. DS-041's generic nullity API is not re-proved.
