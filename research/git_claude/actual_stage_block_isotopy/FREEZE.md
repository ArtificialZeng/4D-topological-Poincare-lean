# Freeze — CL-ACTUAL-STAGE-BLOCK-ISOTOPY

Built by `environment/build.py`: Target-001 and Raw-001, both exit 0, zero warnings, std3.
- Command: `TARGET_FREEZE.json`. Generator: `spec/gen_target.py`.
- The official Target is byte-identical to probe run `001-TargetProbe`.
- Only import: root's `StageRetainedBoundaryTarget` (`56725d018`). Transitively, that brings in
  `actual_corrected_infinite_casson` (`Stage`, `stageBlock`), `FiniteKinkBoundary.boundarySet` and
  `InfiniteCorrected.Index`.
- No new definitions.

## The target `stageBlockIsotopyTarget`

Quantifiers: for EVERY `T`, `N`, `d ≤ N` and `v`, with `B = FiniteKinkPlumbing.Space (T.sign d v)`.

The given `G : ℝ → B ≃ₜ B` and `K : Set B` satisfy:
- joint continuity of `(t,p) ↦ G t p` and `(t,p) ↦ (G t).symm p`;
- `G 0 = refl`;
- `G t = G 1` for `t ≥ 1`;
- `G t p = p` for every `p ∈ boundarySet (T.sign d v)`. This is the forward form only; the inverse form follows;
- `IsCompact K`;
- `G t` and `(G t).symm` fix every point outside `K`.

Then `∃ H : ℝ → Stage T N ≃ₜ Stage T N` with:
1. Joint continuity of `H` and of its inverse family, `H 0 = refl`, and `H t = H 1` for `t ≥ 1`.
2. `H t (stageBlock p) = stageBlock (G t p)` and `(H t).symm (stageBlock p) = stageBlock ((G t).symm p)`, for every
   `t` and `p`.
3. For every `e ≤ N` and `w` with `⟨e,w⟩ ≠ ⟨d,v⟩` in `InfiniteCorrected.Index T`, and every `t` and `q`: both `H t`
   and `(H t).symm` fix `stageBlock T N e he w q`.
4. Support:
   - `IsCompact (stageBlock '' K)`;
   - `H t` and `(H t).symm` are the identity outside `stageBlock '' K`;
   - `closure {x | H t x ≠ x}` and `closure {x | (H t).symm x ≠ x}` both lie in `stageBlock '' K`.
5. `H t` and `(H t).symm` fix every point of `retainedStageBoundary T N`.

Shapes follow root's consumer freeze `0f4c5e0b7`. No Stage extension, seam compatibility, quotient lift or Stage-isotopy
field is an input.
