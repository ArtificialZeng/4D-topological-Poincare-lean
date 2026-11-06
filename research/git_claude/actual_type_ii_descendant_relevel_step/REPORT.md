# CL-ACTUAL-TYPE-II-DESCENDANT-RELEVEL-STEP: author report

Claude proof engineer (LEAD-011), branch `agent/claude`, exclusive scope
`research/git_claude/actual_type_ii_descendant_relevel_step/`.
- Dispatched by Codex root in `integration d69830390`.
- Raw review PASS by root in `5c28da50a`, for `StageInv`, the step and the full base.
- Freeze commits `81f4d401e` (raw) and `8868352b3` (the complete literal contract root asked for).

## Result

All four frozen targets are proved with official Lean 4.35. The axioms are only `propext`, `Classical.choice` and
`Quot.sound`.

| frozen target | proof |
|---|---|
| `relevelStepTarget` | `relevelStep_holds` |
| `relevelBaseTarget` | `relevelBase_holds` |
| `relevelLiteralConsumerTarget` (projected, extra) | `relevelLiteralConsumer_holds` |
| `relevelFullLiteralTarget` (complete literal, separate file) | `relevelFullLiteral_holds` |

**The objects.** These are the ORIGINAL objects: `T`, `D`, `w`, `e`, with `L = gapCentre e`. The index at depth `j`
is `Bool × Desc T D w j`, and the pieces are `descPiece T D w L j`.

**`StageInv j θ b ε`** is root's induction invariant:
- `θ` is continuous, and `θ = b` on every piece;
- the `b` values are Cantor exits, and `ε > 0`;
- the `8 ε` separation holds;
- the `4 ε` gap margin holds for `closedGap v` with `v.length < e.length + j + 3`.

**The step**, from `StageInv j`, yields `StageInv (j + 1)` and:
- `ε' ≤ ε / 2`;
- child values within `ε` of the literal parent value;
- `thickening r (child) ⊆ interior (parent)` for each NONEMPTY child piece;
- `θ' = θ` off the parent interiors, and off the child thickenings;
- `|θ' − θ| ≤ ε`.

**The base.** ONE `firstHeightMargin_holds` tuple is kept whole: the full literal with `δ` explicit, the depth-zero
identity with `successorPiece`, and `StageInv 0 θ₁ (a ∘ (id × eqDesc0)) ε₀` with `4 ε₀ ≤ δ` and
`κ + 2 ε₀ < W − w₀`.

**The full literal.** The same base tuple, with `StageInv 0` expanded, followed by ONE expanded step at depth `0`
under the SAME tuple. Its new-depth cutoff is `e.length + (0 + 1) + 3`.

## Proof (root's DAG)

1. **`exists_sep`.** A positive finite separation for an injective real family on a finite type, by `Finset.min'` over
   the off-diagonal pairs.
2. **The step.**
   - The indices are finite: `Desc` is a subtype of `Fin (T.width _)`.
   - For each parent, `CantorExit.exists_exitLevels_near` gives an injective Cantor-exit sequence within `ε` of its
     value. Each child takes it at its natural code.
   - Same-parent values are distinct by code. Different-parent values are distinct by the old `8 ε` separation.
   - `exists_relevel_finset` runs on the nonempty child pieces only:
     - `K` is the child pieces, compact and disjoint (`descendantTrace_holds`);
     - `U` is the parent interiors (`descendantTrace_holds` nesting);
     - `c` is the parent values, constant on `U` by `interior_subset`;
     - `M = ε`.
   - The new scale is `ε' = min (ε / 2) (min (σ / 8) (ρ / 4))`, with `σ` from `exists_sep` and `ρ` from
     `common_margin` at the new cutoff `e.length + (j + 1) + 3`.
3. **The base.** `firstHeightMargin_holds` is invoked ONCE and its tuple destructured whole. The separation `σ₀` comes
   from `exists_sep` on `a ∘ (id × eqDesc0)`. Then `ε₀ = min (σ₀ / 8) (min (δ / 4) ((W − w₀ − κ) / 4))`.
4. **The literal consumers.** Each is the base followed by one step at depth `0`. `StageInv` unfolds definitionally
   into the expanded clauses.

## Receipts

All receipts come from official `environment/build.py`, with exit 0 on the first attempt. Every log is empty or
contains only gate and `#print axioms` output (zero warnings). All use environment sha256 `1caa5435…`; this includes
this scope's regenerated Mathlib overlay, certificate `1a17cfdf…`.

| module | receipt | peak RSS | time |
|---|---|---|---|
| TypeIIRelevelStepTarget (frozen) | `-001` | 3.62 GB | 4 s |
| TypeIIRelevelFullLiteralTarget (frozen) | `-001` | 3.61 GB | 4 s |
| TypeIIRelevelStep | `-001` | 3.71 GB | 18 s |
| AuditTypeIIRelevelStep | `-001` | 4.39 GB | 133 s |

**Development probe.** Probe runs are archived in `dev/probe-runs/`. They are not evidence.
- Runs 003–004 failed: a `univ ×ˢ univ` membership that `simp` did not close, the `congrArg` unification pitfall, and
  an unnamed image element.
- Run 008 was an aborted invocation: my generator script did not write the file, so the run directory is empty.
- Run 009 is the audit draft. Afterwards its full-literal coverage was added, and that edit was compiled only by the
  official audit build.
- Run 011 checks the full-literal proof against the final source.

## Audit (`AuditTypeIIRelevelStep-001`)

- **Origin of names.** The four frozen targets and the consumed originals come from their original modules:
  `Desc`, `par`, `descPiece`, `descendantTrace_holds`, `eqDesc0`, `firstHeightMarginTarget`,
  `firstHeightMargin_holds`, `common_margin`, `cantorExitLevels`, `exists_exitLevels_near`, `closedGap` and
  `exists_relevel_finset`.
- **std3 and safety.** All 17 owned declarations pass std3 with no unsafe/partial/implementedBy: 7 + 4 in the target
  modules and 6 in the proof module.
- **Exact types.** All four proofs have exactly the frozen types.
- **Direct consumption.** These pairs are checked:
  - `relevelStep_holds` consumes `exists_relevel_finset`, `exists_exitLevels_near`, `descendantTrace_holds`,
    `common_margin` and `exists_sep`;
  - `relevelBase_holds` consumes `firstHeightMargin_holds` and `exists_sep`;
  - both literal consumers consume `relevelBase_holds` and `relevelStep_holds`.
- **Owned supplier frontier.** 24 modules. None is a shrinking, reembedding, nullity or standardness module.
- **Full transitive closure.** It has 87884 names and 1017 project modules. Three supplier-internal "Shrink" modules
  are reported.
- **Literal consumers.** Both `relevelLiteralConsumer_holds` and `relevelFullLiteral_holds` pass the consumer gate.

## Not claimed; next (root)

The next step is to construct `θ_j`, `b_j`, `ε_j` recursively on the SAME original pieces. It must also:
- sum the error budget, with tail at most `2 ε_j`;
- preserve the original box, the clasp and the pointwise boundary;
- prove the actual continuous uniform limit.

This task proves none of those, and none of the following:
- diameter decay, and the shared-prefix spatial identification;
- the hairs, relative Lemma 8.1 and Step 3;
- Casson standardness, DET or Poincaré.

The original 4D topological Poincaré theorem remains INCOMPLETE.
