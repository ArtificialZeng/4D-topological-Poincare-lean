# REPORT — CL-ACTUAL-STAGE-POSITIVE-BLOCK-COVER

Contract: integration `8adb7f8df`, `coord/lead/tasks/CL-ACTUAL-STAGE-POSITIVE-BLOCK-COVER/TASK.md`. Author: Claude-Q,
branch `agent/claude-q`, exclusive scope `research/git_claude/actual_stage_positive_block_cover/`.
Commits: ACK and semantic review `f0cfae30a`, freeze `2cd0ae9e6`, proof `356d37626`, then this report/handoff.

## Part 0 — bounded semantic reading of root `1ffbb2aa8`

See `ROOT_SEMANTIC_REVIEW.md`. Covered:
- the original Cut, the spine and the projection;
- both zero-time quotient identifications and every positive-time case pair;
- coverage, the fixed endpoints, and the compact-to-T2 homeomorphism.

Receipts match the live objects. **No concrete defect found.** Independence limit: I authored the
retiming/annular/exterior/negative suppliers it consumes, but not these two proofs, and I did not recompile them.

## Result

The frozen target `Poincare4D.ActualStagePositiveBlockCoverNext.stagePositiveBlockCoverTarget` (sha `8484fe92`) is
PROVED: `Poincare4D.ActualStagePositiveBlockCoverProof.stagePositiveBlockCoverTarget_holds`. Its axioms are
`[propext, Classical.choice, Quot.sound]`, and it is compiled through the frozen `@exactRaw` (raw sha `f5554da9`).

`localPositivePiece T N d v` is the contract's literal definition:
- for `d < N`, the original `Subtype.val '' cut (T.sign d v)`;
- for `d = N`, `positiveBoundary (T.sign d v)`.

For EVERY original `T`, `N`, `d ≤ N` and `v` (`N = 0` and zero-kink nodes included):
1. **`preimage_eq`**: `stageBlock T N d hd v ⁻¹' positiveBoundary T N = localPositivePiece T N d v`.
2. **`cover`**: `positiveBoundary T N = ⋃ d : Fin (N+1), ⋃ v, stageBlock … '' localPositivePiece T N d v`.
3. Every piece is compact and closed (`isClosed_localPiece`, with `IsCompact` from the compact block), and the
   restricted `stageBlock` into the SAME `positiveBoundary T N` is a closed embedding.

## Route

- **Open-port identification** (`parentMark_open_iff`), with every boundary parameter kept:
  `parentMark (explicitAttachMap sign count) '' traceInterior count = ⋃ k, tube sign k '' {‖w‖ < r_k}`.
  - Forward: `torusCoordinates` scales the normal norm by `r_k / normalRadius` (`norm_torusCoordinates_snd`).
  - Backward: its inverse.

  No tube is substituted and no equality is assumed. So root's `keptParent` is the boundary minus all open explicit
  tubes (`keptParent_iff`).
- **Literal `cut`** (`mem_cut_iff`): the block positive boundary minus the same open tubes. With my `blockPositive_eq`
  (`277c1cada`) this becomes `incomingKept` minus the open tubes (`mem_localPiece_iff`).
- **Clause 1**: my `positiveBoundary_eq` (Stage positive boundary = retained boundary minus the open root interior)
  and root's `stageBlock_mem_iff`/`keptBlock`:
  - the root block (`d = 0`, `rootVertex_unique`): `keptBlock`'s incoming condition is vacuous, and the root-open
    exclusion is exactly `incomingKept`'s removal (injective `stageBlock`);
  - other blocks: the open root face never meets them (`rootOpen_not_mem`, my open off-seam root patch), and
    `keptBlock`'s incoming condition is `incomingKept`;
  - at the top `d = N`, `keptParent` is not imposed, so the piece is the whole block positive boundary; below the top
    it is imposed, giving the cut.
- **Clause 2**: every Stage point is a block point (`exists_block`).
- **Clause 3**: `cut` is closed in the closed `PositiveBoundary` (my `isClosed_cut`, radii from `admissible_radii`);
  the block is compact; and my `isClosedEmbedding_mapsTo_restrict`.

No Stage MC, ray, atlas, covering or range input. No Stage, retained boundary or spine definition is changed.

## Evidence

| module | receipt | source sha | olean sha |
|---|---|---|---|
| StagePositiveBlockCoverTarget | -001 exit 0, 0 warnings | 8484fe92 | c26535b8 |
| StagePositiveBlockCoverRaw | -001 exit 0, 0 warnings | f5554da9 | 5fc18e4c |
| StagePositiveBlockCover | -001 exit 0, 0 warnings | 420e3dd8 | 9794ea91 |
| GateStagePositiveBlockCover | -001 exit 0, 0 warnings | abd6d735 | a5bab9f3 |

- Environment sha `a75cdc7b…`, in order:
  - own objects;
  - my successor, corner and finite-atlas objects, and root's successor objects;
  - root's COMMITTED MC environment at `1ffbb2aa8` (40 entries). It contains every entry of the path `277c1cada`
    was built on.
- Pins are in `SUPPLIER_PINS.json` (13 supplier objects).

Gate results:
- **ALL22** (private 0, generated 5): every owned declaration has TRANSITIVE std3 axioms. No owned axiom; no unsafe,
  partial or implementedBy declaration.
- Producer closure: 82,206 constants.
- **USES**: `positiveBoundary`, `stageBlock`, `stageBlock_mem_iff`, `isClosedEmbedding_stageBlock`,
  `positiveBoundary_eq`, `blockPositive_eq`, `isClosedEmbedding_mapsTo_restrict`, `rootMark_mem_offSeamSet`,
  `exists_block`, `isClosed_cut`, `admissible_radii`, `parentMark_open_iff`.
- Root's live `GlobalPortRelative` is NOT imported.
- Collaring-type names: 0 in the frozen target; 168 in the producer closure, all via canonical `nodeBlock` (the
  classification and closed blocks); no owned direct reference.

Development: 2 probe runs, both exit 0; run 001 had one deprecation warning (see `PROBE_PROVENANCE.md`).

## Next consumer and OPEN gaps

- Next: root builds the all-height Stage ray map on this finite closed block cover. Each piece carries the block's
  global ray: root's Cut rays for `d < N`, the old block ray for `d = N`. Seam-compatibility comes from the original
  `complete_corrected_seam`/rim laws.
- OPEN: the all-height Stage MC, smooth/Kirby structure, Lemmas 4.3–5.1, infinite Casson, Whitney/DET and the product.

The original theorem is incomplete. There is no completion percentage.
