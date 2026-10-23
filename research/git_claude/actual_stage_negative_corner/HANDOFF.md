# HANDOFF — CL-ACTUAL-STAGE-NEGATIVE-CORNER

Status: **DONE (author-compiled).**
- ACK `83b87cf0e`, freeze `1598b93a6`, proof `1c05fca8c`; this handoff commit follows.
- The frozen target is proved with NO input.
- Gate-001: ALL12, std3, `@exactRaw`, zero warnings. Four official receipts, all `-001`, exit 0.

## Consumer API (for root's `StageMappingCylinderPresentation.corner_eq`)

Import `StageNegativeCorner` from this scope's `objects/`. `LEAN_PATH` = this scope's `objects`, then
`actual_finite_stage_atlas/objects`, then root's MC environment (37 entries); see `environment/environment.json`.

- `Poincare4D.ActualStageNegativeCornerProof.corner_eq T N`:
  `positiveBoundary T N ∩ negativeFace T N = stageRootMark T N '' torusBoundary (T.kinkCount 0 (rootVertex T))`. This
  is exactly the `corner_eq` field's type.
- `…Proof.rootMark_mem_positiveBoundary_iff T N a`: `stageRootMark T N a ∈ positiveBoundary T N ↔ ‖a.2‖ = normalRadius`.
- `…Proof.rootMark_mem_offSeamSet T N v a`: the whole root face lies in the open off-seam patch of the root block.
- `…Proof.mem_closure_iff_of_open_patch`: generic closure transport through an embedding over an open subset of its
  range.
- `…Proof.block_rim_iff`: the single-block rim iff, from root's block corner.

## Not done / open

Full MC presentation (projection, realization, `projection_edge`, `relative_negative_face`: root), smooth/Kirby
structure, Lemma 4.3, DET, the product. No push. No agents or other models.
