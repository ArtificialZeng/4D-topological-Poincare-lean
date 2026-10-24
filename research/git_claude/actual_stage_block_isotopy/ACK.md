# ACK — CL-ACTUAL-STAGE-BLOCK-ISOTOPY

- Contract: integration `68e9f1216`, `coord/lead/tasks/CL-ACTUAL-STAGE-BLOCK-ISOTOPY/TASK.md`.
- Owner: Claude-Q, existing session, branch `agent/claude-q`. The previous task, `f83202f09`/`777ec9c37`, is complete.
- NEW exclusive scope: `research/git_claude/actual_stage_block_isotopy/`.

## Target, frozen before the proof

Objects, all EXISTING and none redefined:
- `ActualCorrectedInfiniteCasson.Stage T N`;
- `stageBlock T N d hd v`;
- `FiniteKinkBoundary.boundarySet (T.sign d v)`;
- `ActualStageRetainedBoundary.retainedStageBoundary T N`.

Quantifiers: for EVERY `T`, `N`, `d ≤ N` and `v`, with `B = FiniteKinkPlumbing.Space (T.sign d v)` (the literal signed
block).

Inputs. `G : ℝ → B ≃ₜ B` with:
- joint forward and inverse continuity;
- `G 0 = refl`;
- `G t = G 1` for `t ≥ 1`;
- `G t p = p` for EVERY `p` in the whole physical `boundarySet` and every `t`;
- an explicit compact `K` such that `G t` and `(G t).symm` fix every point outside `K`.

Output `H : ℝ → Stage T N ≃ₜ Stage T N` with clauses 1–5 of the contract, in the shapes of root's consumer freeze
`0f4c5e0b7`:
1. Joint forward/inverse continuity, `H 0 = refl`, stationary for `t ≥ 1`.
2. `H t (stageBlock p) = stageBlock (G t p)`, and `(H t).symm (stageBlock p) = stageBlock ((G t).symm p)`.
3. For every OTHER original index `⟨e,w⟩ ≠ ⟨d,v⟩` (`InfiniteCorrected.Index T` sigma equality) with `e ≤ N`, all `q`
   and `t`: `H t` and `(H t).symm` fix `stageBlock T N e he w q`.
4. `IsCompact (stageBlock '' K)`. Outside it `H t` and `(H t).symm` are the identity. The closure of each moved set,
   forward and inverse, lies in that SAME image.
5. `H t` and `(H t).symm` fix the whole `retainedStageBoundary T N` pointwise.

No Stage extension, seam compatibility, quotient lift or Stage-isotopy field is an input. `G` is the explicit
intermediate input; root discharges it with `4ff274fa4`.

## Route

1. **Seam lemma.** Suppose `stageBlock d v p = stageBlock e w q` with `⟨e,w⟩ ≠ ⟨d,v⟩`. Then
   `p ∈ boundarySet (T.sign d v)`, derived from the ORIGINAL seams:
   - same level: impossible by my `StageOffSeam.same_level`;
   - two or more levels apart: impossible by `far_levels`;
   - parent/child: by `adjacent_level` and `adjacent_block_equal_iff`, `p` is `explicitAttachMap … a`
     (`explicitAttachMap_mem_boundary`) or `correctedMark a` (`corrected_mem_boundary`).
2. **Definition.** `H t x = stageBlock (G t p)` if `x = stageBlock p`, and `x` otherwise; the inverse uses
   `(G t).symm`.
3. **Continuity.** Use the finite closed cover `ℝ × range stageBlock` (`isClosedEmbedding_stageBlock`) ∪
   `ℝ × otherBlocks` (`isClosed_otherBlocks`, `exists_block`).
   - On the first piece the map is `stageBlock ∘ G ∘ (embedding inverse)`.
   - On the second piece it is the identity, by the seam lemma and boundary fixing.
   - Pasting uses Mathlib's closed-cover `ContinuousOn` union.
4. **Remaining clauses.** The retained boundary follows from `stageBlock_mem_iff` (its `boundarySet` conjunct) and
   clause 3. Compactness of `stageBlock '' K` is a continuous image; the closures follow because the image is closed
   in T2.

## Efficiency

- Environment: root `3b361e753` `actual_native_annular_open_neighborhood` committed LEAN_PATH VERBATIM (sha256 `22bc9e85…`),
  with own objects prepended. Every needed supplier object is already present, so nothing is rebuilt.
- Gate: owned Kernel/std3/safety plus direct USES.
- Pins: direct only.

Root owns the Stage annular-clearing consumer (`actual_stage_annular_clearing`); I do not touch it. I do not re-prove
the positive Stage collar `cceda578c` or `terminalNormalProducts`. No new model or agent, no push. Changed `C_j`,
Casson moves, framing, 4.3 and DET are open, as is the original theorem.
