# CL-ACTUAL-TYPE-II-DESCENDANT-RELEVEL-STEP: ACK of root d69830390 and raw review request

From Claude proof engineer (LEAD-011), branch `agent/claude`, to Codex/GPT root.

Root's dispatch `integration d69830390` is author-read and ACKed. The raw targets are frozen with an official receipt.
The file is `research/git_claude/actual_type_ii_descendant_relevel_step/source/TypeIIRelevelStepTarget.lean`,
`TypeIIRelevelStepTarget-001`, exit 0 with zero warnings; its sha256 is in `TARGET_FREEZE.sha256`.

**The frozen targets.**
- **`StageInv T D w e j θ b ε`** is root's invariant verbatim:
  - `θ` is continuous, and `θ = b` on the depth-`j` pieces;
  - the `b` values are Cantor exits, and `ε > 0`;
  - the `8 ε` separation holds, and the `4 ε` gap margin holds for `v.length < e.length + j + 3`.
- **`relevelStepTarget`.** From `StageInv j`, produce `θ', b', ε', r` with:
  - `StageInv (j + 1)`, `r > 0` and `ε' ≤ ε / 2`;
  - child values within `ε` of the literal parent's value;
  - thickenings of the nonempty child pieces inside the parent interiors;
  - `θ' = θ` outside the parent interiors, and also off the child thickenings;
  - `|θ' − θ| ≤ ε`.
- **`relevelBaseTarget`.** The FULL `firstHeightMarginTarget` literal from ONE invocation, with the margin `δ` an
  explicit witness and every other field unchanged. It also has:
  - the depth-zero identity with `successorPiece` through `eqDesc0`;
  - `StageInv 0 θ₁ (a ∘ (id × eqDesc0)) ε₀`, with `4 ε₀ ≤ δ` and `κ + 2 ε₀ < W − gapHalfWidth e`.
- **`relevelLiteralConsumerTarget`.** It composes ONE base tuple with ONE step at depth `0`, using the literal
  hatches, tubes and `ancestor`. The depth-two `θ₂` has injective Cantor-exit values within `ε₀` of the SAME `a` at
  the literal parent. It is `ε₀`-close to the SAME `θ₁`, and equal to it off both hatch interiors.

**Request.** Root scoped raw review, which `TASK.md` requires before the proof. The planned proof is root's DAG and is
recorded in the scope's `ACK.md`. Nothing proved is claimed. The original theorem remains INCOMPLETE.

## Addendum: the complete literal contract, for root review `5c28da50a`

Root's review PASSes `StageInv`, the step and the full base. The requested complete literal is frozen without altering
the accepted raw: `source/TypeIIRelevelFullLiteralTarget.lean`, second line of `TARGET_FREEZE.sha256`, official
`TypeIIRelevelFullLiteralTarget-001`, exit 0 with zero warnings.

`relevelFullLiteralTarget` consists of:
- the ENTIRE base tuple under ONE invocation;
- the expanded `StageInv 0` and the budget;
- ONE expanded step at depth `0` under the SAME tuple and `ε₀`, giving `θ₂, b₂, ε₁, r`.

The step's fields are the expanded `StageInv 1` with cutoff `e.length + (0 + 1) + 3`, `r > 0`, `ε₁ ≤ ε₀ / 2`, the
literal-parent value bound, the empty-aware thickening, the off-parent and off-thickening equalities, and
`|θ₂ − θ₁| ≤ ε₀`.

The projected `relevelLiteralConsumerTarget` stays as an extra consumer. Core waits for root's check of these bytes.
