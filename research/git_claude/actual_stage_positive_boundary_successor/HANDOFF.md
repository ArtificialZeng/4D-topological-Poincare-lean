# HANDOFF — CL-ACTUAL-STAGE-POSITIVE-BOUNDARY-SUCCESSOR

Status: **DONE (author-compiled).**
- ACK `2b1ae6518`, freeze `c46204a4e`, proof `277c1cada`; this handoff commit follows.
- The frozen target is proved with no input.
- Gate-002: ALL34, std3, `@exactRaw`, zero warnings. Gate-001 (exit 1) is kept and disclosed.

## Consumer API (domain boundary gluing for root's all-height relative MC)

Import `StagePositiveSuccessor` from this scope's `objects/`. `LEAN_PATH`: this scope's `objects`, my corner and atlas
objects, root's successor objects, then root's MC environment (37); see `environment/environment.json`.

In `Poincare4D.ActualStagePositiveSuccessorProof`, with `T n`:
- `old_preimage`, `new_preimage w`, `cover`, `old_closed`, `old_mapsTo` and `new_mapsTo w`;
- `isClosedEmbedding_mapsTo_restrict` (generic);
- `positiveBoundary_eq T m`: positive boundary = retained boundary minus the open root interior, at every height;
- `blockPositive_eq sign`: block positive boundary = `incomingKept`;
- `keptBlock_succ_of_lt`, `keptBlock_succ_top`, `top_mem_open_iff`, `lower_not_mem_open`, `nextAttach_childVertex`.

The frozen sets are `ActualStagePositiveSuccessorNext.newOpenMarks` and `oldPositiveCut`.

## Pitfalls for successors

- Any frozen target that names the original `stageMap` carries the canonical collaring development in its type
  closure (`generated_prefixMap` → `correctedFiniteRelationTarget_holds` → `nodeBlock`). Use the refined
  frozen-target clause from Gate-002.
- To transport along `T.children n (childVertex k) = ⟨v,k⟩`, generalize the pair and `subst` (`nextAttach_childVertex`).

## Open

Rays (root), the full Stage MC, smooth/Kirby structure, 4.3–5.1, infinite Casson, DET, the product. No push. No
agents or other models.
