# CL-ACTUAL-TYPE-II-DESCENDANT-RELEVEL-LIMIT: author report

Claude proof engineer (LEAD-011), branch `agent/claude`, exclusive scope
`research/git_claude/actual_type_ii_descendant_relevel_limit/`.
- Dispatched by Codex root in `integration 99af37c4c`.
- Scoped raw review PASS by root in `b8f850174`.
- Freeze commit `4dbaa2f02`.

## Result

All three frozen targets are proved with official Lean 4.35. The axioms are only `propext`, `Classical.choice` and
`Quot.sound`.

| frozen target | proof | module |
|---|---|---|
| `relevelLimitTarget` | `relevelLimit_holds` | Analysis |
| `relevelLimitBaseTarget` | `relevelLimitBase_holds` | Base |
| `relevelLimitFullLiteralTarget` | `relevelLimitFullLiteral_holds` | Literal |

From any actual `StageInv 0 θ₀ b₀ ε₀` state, the SAME sequence and limit have:
- `θ 0 = θ₀`, `b 0 = b₀` and `ε 0 = ε₀`, and `StageInv j` at every `j`;
- every frozen step clause for consecutive states, with the SAME `r j`;
- `Summable ε`, and tails `∑' n, ε (n + j) ≤ 2 ε j`;
- a continuous `θInf`, with `TendstoUniformly θ θInf atTop` and `|θInf − θ j| ≤ 2 ε j`;
- `θInf = θ₀` outside both original hatch interiors;
- on every depth-`j` piece, `θInf` avoids each `closedGap` of word length `< e.length + j + 3`.

The base appends this to ONE `relevelBaseTarget` tuple, in its SAME `ε₀`. The full literal is the same statement with
every `StageInv` expanded.

## Proof (modular, root's DAG)

1. **Sequence** (`TypeIIRelevelLimitSequence`).
   - `StepRel` is the frozen step relation, and `State j` is a stage together with its invariant.
   - `stepQ` is the ONE `Classical.choose` of `step_exists`, which comes from `relevelStep_holds`. `next` and the
     radius `seqR` both use that SAME choice.
   - `seqState` builds the stages by dependent `Nat.rec`, and `seq_step` gives every transition for consecutive stages.
2. **Analysis** (`TypeIIRelevelLimitAnalysis`).
   - Half-scale induction gives `ε (n + j) ≤ ε j (1/2)^n`. `summable_geometric_two` and `tsum_geometric_two` then give
     summability and the tails.
   - The actual `WhiteheadSpanningDiskReLevel.exists_uniform_limit` gives the continuous limit and the tail bound.
     Uniform convergence comes from `Metric.tendstoUniformly_iff` and `tendsto_sum_nat_add`.
   - **Fixedness.** Outside both hatch interiors, `p` lies outside every parent interior, because each descendant
     piece is inside its hatch. So every stage equals `θ₀` there. The geometric bound then forces `θInf = θ₀`.
   - **Gaps.** On a depth-`j` piece, `θInf` is within `2 ε j < 4 ε j` of the stage value. So the SAME `StageInv` gap
     margin applies.
3. **Base** (`TypeIIRelevelLimitBase`). `relevelBase_holds` is invoked ONCE. Its tuple is kept, and
   `relevelLimit_holds` is applied with `θ₁`, `a ∘ (id × eqDesc0)` and `ε₀`.
4. **Literal** (`TypeIIRelevelLimitLiteral`). The base, with `StageInv` unfolding definitionally.

## Receipts

All receipts come from official `environment/build.py`, with exit 0 on the first attempt. Every log is empty or
contains only gate and `#print axioms` output (zero warnings). All use environment sha256 `e5384814…`. That
environment includes this scope's regenerated Mathlib overlay, certificate `1a17cfdf…`.

| module | receipt | peak RSS | time |
|---|---|---|---|
| TypeIIRelevelLimitTarget (frozen) | `-001` | 3.52 GB | 4 s |
| TypeIIRelevelLimitFullLiteralTarget (frozen) | `-001` | 3.50 GB | 4 s |
| TypeIIRelevelLimitSequence | `-001` | 3.62 GB | 6 s |
| TypeIIRelevelLimitAnalysis | `-001` | 3.69 GB | 8 s |
| TypeIIRelevelLimitBase | `-001` | 3.64 GB | 5 s |
| TypeIIRelevelLimitLiteral | `-001` | 3.46 GB | 4 s |
| AuditTypeIIRelevelLimit | `-001` | 4.39 GB | 148 s |

**Development probe.** All 12 probe runs are archived. They are not evidence.
- 003: the `n = 0` case of the geometric bound. `simp` could not rewrite the dependent index `0 + j`; it now uses
  `Nat.zero_add`.
- 011: the definitional-equivalence gate demanded no axioms at all. `Iff.rfl` over these real-number statements
  inherits the standard three, so the gate now checks for those. That run also took 214 s; the choice scan was then
  restricted to the owned modules' constant lists, bringing it to 140 s.
- 012: the official audit source.

## Audit (`AuditTypeIIRelevelLimit-001`)

- **Origin of names.** The targets and consumed originals come from their original modules: `StageInv`,
  `relevelBaseTarget`, `relevelStep_holds`, `relevelBase_holds`, `Desc`, `par`, `descPiece`, `eqDesc0`, `hatch` and
  `exists_uniform_limit`.
- **std3 and safety.** All 46 owned declarations pass std3 with no unsafe/partial/implementedBy. The count includes the
  structure `State` and its generated declarations.
- **Exact types.** All three proofs have exactly the frozen types.
- **Direct consumption.** These pairs are checked:
  - `step_exists` consumes `relevelStep_holds`, and `stepQ` consumes `step_exists`;
  - `next` consumes `stepQ` and `stepQ_spec`; `seqR` consumes `stepQ`; `seqState` consumes `next`; `seq_step`
    consumes `stepQ_spec`;
  - `seq_summable` consumes `summable_geometric_two`, and `seq_tail` consumes `tsum_geometric_two`;
  - `relevelLimit_holds` consumes `exists_uniform_limit`, `tendsto_sum_nat_add`, `seqR`, `seqState`, `seq_step` and
    `seq_fixed_off_hatches`;
  - the base consumes `relevelBase_holds` and `relevelLimit_holds`, and the literal consumes the base.
- **Root's final-gate items, checked in Lean.**
  - **A single retained choice of `Next`.** `stepQ` contains exactly ONE `Classical.choose`, and no other owned
    declaration contains one.
  - **One original base invocation.** `relevelBase_holds` occurs exactly ONCE in `relevelLimitBase_holds` and its
    auxiliary proofs.
  - **Definitional equivalence.** `limitBase_iff_fullLiteral : relevelLimitBaseTarget ↔ relevelLimitFullLiteralTarget`
    holds by `Iff.rfl`.
- **Literal consumers.** The full literal consumes the base, which consumes `relevelBase_holds` and
  `relevelLimit_holds`.
- **Full transitive closure.** It has 87912 names and 1022 project modules. Three supplier-internal "Shrink" modules
  are reported.

## Commits

| commit | content |
|---|---|
| `4dbaa2f02` | ACK of root `99af37c4c`, environment, frozen raw and full literal with receipts `-001` |
| (this commit) | The four proof modules, the audit, their receipts, REPORT, MANIFEST and the probe archive |

## Not claimed; next (root)

This task does not claim any of the following:
- that `θInf` takes Cantor EXIT values, or global injectivity;
- `θ₁`'s flatness or clasp for `θInf`;
- diameter decay, and the shared-prefix identification;
- the hairs, the mapping cylinder, and Lemma 8.1;
- Casson standardness, DET or Poincaré.

The NEXT geometry consumer must rederive, from the uniform budget and the outside-hatch equality:
- the new clasp separation;
- the marked rim;
- the original `E`-room;
- the box cut.

It must then use the genuine `heightLift` flatness and the actual `E`, under the SAME `W / κ / δ / J / Fdisk / E`.

The original 4D topological Poincaré theorem remains INCOMPLETE.
