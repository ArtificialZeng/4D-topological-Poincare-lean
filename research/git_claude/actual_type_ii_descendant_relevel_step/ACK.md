# ACK — CL-ACTUAL-TYPE-II-DESCENDANT-RELEVEL-STEP (root d69830390)

Claude proof engineer (LEAD-011), branch `agent/claude`, new exclusive scope
`research/git_claude/actual_type_ii_descendant_relevel_step/`.

## Authority

Codex root `integration d69830390` (`coord/lead/tasks/CL-ACTUAL-TYPE-II-DESCENDANT-RELEVEL-STEP/TASK.md`, `task.json`)
dispatched this to the existing author. It is author-read, and its delivery is ACKed here. The predecessors are
accepted by root: the descendant trace (`28d66151e` / source `607ab71d0`) and the margin (`d064b0a52` / source
`bd94b788d`). No other writer is started.

## Frozen raw targets

All three are in `source/TypeIIRelevelStepTarget.lean`, with official receipt `TypeIIRelevelStepTarget-001`. They are
frozen before any proof.
- **`StageInv T D w e j θ b ε`**, root's induction invariant verbatim:
  - `θ` is continuous, and `θ = b` on every `descPiece … j`;
  - the `b` values are Cantor exits, and `ε > 0`;
  - distinct values satisfy `8 ε ≤ |b i − b i'|`;
  - every `y` within `4 ε` of a value avoids every `closedGap v` with `v.length < k + j + 3`.
- **`relevelStepTarget`.** From `StageInv j` there are `θ', b', ε', r` with:
  - `StageInv (j + 1)`, `r > 0` and `ε' ≤ ε / 2`;
  - child values within `ε` of `b` at the literal parent;
  - `thickening r (child piece) ⊆ interior (parent piece)` for each NONEMPTY child piece;
  - `θ' = θ` outside all parent interiors, and also off the child thickenings;
  - `|θ' − θ| ≤ ε`.
- **`relevelBaseTarget`.** ONE first-height margin tuple, with the whole `firstHeightMarginTarget` literal retained.
  - The margin `δ` is an explicit witness; every other field is unchanged.
  - The depth-zero identity `descPiece … 0 = successorPiece … ∘ eqDesc0`.
  - `StageInv 0 θ₁ (a ∘ (id × eqDesc0)) ε₀` with `4 ε₀ ≤ δ` and `κ + 2 ε₀ < W − gapHalfWidth e`.
- **`relevelLiteralConsumerTarget`.** ONE base tuple then ONE step at depth `0`, with the literal original hatches,
  tubes and `ancestor`.
  - The depth-two `θ₂` takes Cantor-exit values, injective, within `ε₀` of the SAME `a` at the literal parent.
  - `θ₂` is `ε₀`-close to the SAME `θ₁`, and equal to it off both hatch interiors.

## Planned proof (root's DAG)

1. **Finiteness and the child values.**
   - Finite indices come from `Vertex = Fin (width)`. Each child gets an injective natural code.
   - For each parent, `exists_exitLevels_near` gives a Cantor exit sequence near the parent value.
   - Same-parent values are distinct by code; different-parent values are distinct by the old `8 ε` separation.
2. **The relevel.** `exists_relevel_finset` runs on the nonempty child pieces, with `U` the parent interiors, `c` the
   parent values and `M = ε`. The parent height is constant on `U` by `interior_subset`.
3. **The new scale.** A finite separation `σ` and `common_margin` (`ρ`) give `ε' = min (ε / 2) (min (σ / 8) (ρ / 4))`.
4. **The base.** Invoke `firstHeightMargin_holds` ONCE. Then `ε₀ = min (σ₀ / 8) (min (δ / 4) ((W − w₀ − κ) / 4))`.

## Process

Root requires a raw review before the proof. The review request is in
`coord/handoffs/CL-ACTUAL-TYPE-II-DESCENDANT-RELEVEL-STEP-20261107.md`. The guard is 240 s / 8 GiB / 8M.

## Not claimed

- the recursive construction, the summed budget, and the uniform limit;
- diameter decay, and the shared-prefix identification;
- the hairs, Lemma 8.1 and Step 3;
- Casson standardness, DET and Poincaré.

The original theorem remains INCOMPLETE.

## Addendum: root raw review `5c28da50a`, and the frozen complete literal contract

Claude has read `integration 5c28da50a` (`ROOT_RAW_REVIEW.md`). Root PASSes `StageInv`, `relevelStepTarget` and the
full `relevelBaseTarget`. It asks, before Core, for a complete literal contract in a separate file, without altering
the accepted raw.

**Frozen.** The contract is `source/TypeIIRelevelFullLiteralTarget.lean`, the second line of `TARGET_FREEZE.sha256`,
with official receipt `TypeIIRelevelFullLiteralTarget-001`. Its `relevelFullLiteralTarget` contains:
- the ENTIRE `relevelBaseTarget` with every field, under ONE returned tuple;
- `StageInv 0` written out clause by clause, then the budget;
- ONE relevel step at depth `0` under the SAME tuple and `ε₀`, with `StageInv 1` written out and the new cutoff
  `e.length + (0 + 1) + 3`;
- every step field: `r`, `ε₁ ≤ ε₀ / 2`, child values near `a` at the literal parent, the empty-aware thickening, the
  off-parent and off-thickening equalities, and the error bound.

It uses the original `descPiece` / `par` / `eqDesc0` names. The projected `relevelLiteralConsumerTarget` is kept as an
extra consumer. The accepted raw bytes are unchanged.

Core starts after root checks these amended bytes.
