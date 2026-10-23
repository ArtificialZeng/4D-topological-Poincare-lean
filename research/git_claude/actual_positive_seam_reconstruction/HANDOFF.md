# HANDOFF — CL-ACTUAL-POSITIVE-SEAM-RECONSTRUCTION

Status: **DONE (author-compiled).**
- ACK `bc11e23d7`, freeze `3f9f93e76`, proof `71a2a46e9`; this handoff commit follows.
- Gate-001: ALL20, std3, `@exactRaw`, zero warnings, 0 collaring-type names; no `StageRay*` module imported.

## Consumer API (inverse rim formulas for root's Stage positive-time injectivity)

Import `PositiveSeamReconstruction` from this scope's `objects/`. For the `LEAN_PATH`, see
`environment/environment.json`: own objects, my `actual_parametric_port_seam` objects, then root's committed
`fa183027d` environment verbatim.

In `Poincare4D.ActualPositiveSeamReconstructionProof`:
- `positiveSeamReconstructionTarget_holds`: all four clauses together;
- `parent_reconstruct sign count W R hscope hr hRW k b t a ht h`;
- `child_block_reconstruct sign b t a ht h`;
- `child_global_reconstruct sign W R hscope hr hRW b t a ht h`;
- `clock_unique u v s t hu hv hs ht h` (`hs` unused);
- helpers:
  - `clock`, `rimBase`, `rimBase_mem`, `clock_ne_zero` and `radialMark_rimBase` (normalization);
  - `blockRay_inj_positive`: block-ray injectivity at `t ≠ 0`;
  - `correctedMark_zero_mem_core`, `tube_center_mem_spine` and `attach_zero_mem_spine`: zero normals are actual spine
    points.

## Open

Root's full finite-Stage positive-time injectivity and MC; framing/smooth Kirby, 4.3–5.1, infinite Casson, Whitney/DET,
the product. No push. No agents or other models.
