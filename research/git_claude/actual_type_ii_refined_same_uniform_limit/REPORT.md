# CL-ACTUAL-TYPE-II-REFINED-SAME-UNIFORM-LIMIT: author report

Claude proof engineer (LEAD-011), branch `agent/claude`, exclusive scope
`research/git_claude/actual_type_ii_refined_same_uniform_limit/`.

| step | commit |
|---|---|
| Dispatch | `integration 61ccae657` |
| ACK, freeze | `19bd3c549` |
| Review request | `dd59373c7` |
| Root raw approval, Core authorized | `integration a7679e041` (receipt `2cb9f1922`) |

As the TASK required, no proof was compiled before that approval. Probes 001–003 compiled only the targets and their
definitional check. The proofs were drafted as text before the approval and compiled only after it (probes 004
onwards).

## Result

The frozen `originalRefinedSameUniformLimitTarget` and its full literal are proved with official Lean 4.35. The proofs
are `refinedSameLimit_holds` and `refinedSameLimitFullLiteral_holds`. The axioms are only `propext`,
`Classical.choice` and `Quot.sound`.

`refinedAllDepth_holds` is invoked exactly ONCE, at the internally chosen width
`εuse = min ε (min (leftEndpoint e) (1 − rightEndpoint e) / 4)`. Its ENTIRE tuple is returned:
- the base tuple, the refined depth-one geometry, and the SAME `θ₂`, `b₂`, `ε₂`, `r`;
- the exact routing and the fixed-first all-depth geometry;
- the SAME chosen `Θ`, `b`, `η`, `rseq` with all their fields.

Only `W < gapHalfWidth e + εuse` is weakened, to the caller's `W < gapHalfWidth e + ε`. Inside the SAME
`∃ Θ b η rseq`, the limit block gives `Θinf` with the following properties.

1. **The analytic limit of the SAME sequence.**
   - `Summable η` and the tails `∑' η (j + n) ≤ 2 η n`;
   - `Θinf` is continuous, `TendstoUniformly Θ Θinf atTop`, and `|Θinf − Θ n| ≤ 2 η n`.
2. **Fixed rooms.**
   - `Θinf = Θ n` off the stage-`n` interiors;
   - `Θinf = θ₁` off the old depth-zero `descPiece` interiors;
   - `|Θinf − θ₁| ≤ 2 ε₀`.
3. **Gaps.** On every stage-`n` piece, `Θinf` avoids every `closedGap u` with `u.length < e.length + n + 4`.
4. **Marked geometry.** The nine actual `nine_outputs` fields hold for `Θinf`, with the SAME `W`, `κ`, `ε₀`, `E` and
   `Fdisk`. Also `Θinf ∈ (0, 1)` everywhere.
5. **The physical read.**
   - On `truncDisk 2`, the placed height is `Θinf` and the spatial read is `sourceRead`.
   - A point is in `Γ = ⋂ n, ⋃ q, pieceAt n q` iff its spatial read lies, at every depth, in some original tube
     `tubeOf T (D + 1 + ((n + 1) + 1)) v`.
   - The placed limit disk is disjoint from every deep `stageBox T (D + 1 + (n + 1)) v (gapCentre u) (gapHalfWidth u)`
     with `u.length < e.length + n + 4`.
6. **Refined addresses.**
   - `Γ` is compact, `Γ ⊆ truncDisk 2`, and `Θinf` takes Cantor EXIT values on `Γ`.
   - Each point of `Γ` has a unique coherent address `i : ∀ n, RefinedAt n`.
   - Different stage-`n` labels are separated by `4 η n`.
   - Two points of `Γ` have the same `Θinf` iff they share a label at every stage.

## Proof

1. **The limit** (`TypeIIRefinedSameLimitAnalysis`, `same_limit`). This step is generic over the SAME sequence's
   frozen fields.
   - Summability uses `Summable.of_nonneg_of_le` against `η 0 · (1/2)^j`. The tails use `summable_nat_add_iff`,
     `tsum_le_tsum` and `tsum_geometric_two`.
   - ONE `exists_uniform_limit Θ hcont η hsum hstep` gives the limit. Uniform convergence follows from
     `tendsto_sum_nat_add`.
   - **Fixedness.** `interior_root_from` composes strict nesting from stage `n`, so the per-step outside law gives
     `Θ (n + m) x = Θ n x`. Then `|Θinf − Θ n| ≤ 2 η n 2^{-m} → 0` (`ge_of_tendsto'`).
   - **Gaps.** On a piece, `|Θinf − b n q| ≤ 2 η n < 4 η n`, so the stage gap margin applies.
2. **Addresses** (`TypeIIRefinedSameLimitAddress`, `same_addresses`).
   - `Γ` is compact because each stage union is finite (`finite_refinedAt`) and compact.
   - EXIT holds because no finite gap contains `Θinf x`: at stage `u.length` the gap clause applies.
     `exists_openGap_of_mem_compl` then excludes the complement of the Cantor set.
   - Labels come from `choose`. Uniqueness and coherence come from same-stage disjointness and strict nesting.
   - Separation is `8 η n − 2·2 η n`. The fibre law uses separation forward and `|Θinf x − Θinf y| ≤ 4 η n → 0`
     backward.
3. **Assembly** (`TypeIIRefinedSameLimitCore`).
   - **Depth zero.** `refinedK ⊆ refinedU ⊆ interior old(0)`, `Θ 0 = θ₂` and the inherited θ₂-outside law give the
     fixed depth-zero rooms. `η 0 = ε₂ ≤ ε₀ / 2` and `|θ₂ − θ₁| ≤ ε₀` give the `2 ε₀` bound.
   - **Marked geometry.** The hatch cases (`hatch true/false` are `spanHatchHigh/Low 2` by `rfl`) feed ONE
     `nine_outputs`. `mem_Ioo_of_budget` with `εuse ≤ min … / 4` gives the range.
   - **The read.** `read_point` and `trace_point` at depth `n + 1`, with the accepted coverage
     `descPiece (n + 1) i = ⋃ q, pieceAt n q`, give the read and the `Γ` iff.
   - **Deep boxes.** The `stageBox` disjointness reads the height back via `read_point`. It turns the box interval into
     `closedGap u` (`gapCentre_sub/add`) and uses the stage gap clause.

## Receipts

All receipts come from official `environment/build.py`, with exit 0 on the first attempt, under environment sha256
`20a0e528…` (root's receipt records the same). This scope's Mathlib overlay has certificate `1a17cfdf…` and is not
committed. Every log is empty, except the audit's, which contains only gate and `#print axioms` output.

| module | receipt | source sha256 | peak RSS | time |
|---|---|---|---|---|
| TypeIIRefinedSameLimitTarget (frozen) | `-001` | `eeb46826…` | 3.79 GB | 7 s |
| TypeIIRefinedSameLimitFullLiteralTarget (frozen) | `-001` | `b2bdf88c…` | 3.83 GB | 6 s |
| TypeIIRefinedSameLimitAnalysis | `-001` | `42b85ed9…` | 3.83 GB | 9 s |
| TypeIIRefinedSameLimitAddress | `-001` | `3bcf4166…` | 3.83 GB | 6 s |
| TypeIIRefinedSameLimitCore | `-001` | `e516018c…` | 3.93 GB | 40 s |
| TypeIIRefinedSameLimitLiteral | `-001` | `4ed6fe9b…` | 3.82 GB | 6 s |
| AuditTypeIIRefinedSameLimit | `-001` | `f6eaeb16…` | 4.64 GB | 159 s |

**Source binding.** In every receipt, `source_sha256` before and after compilation are equal. The target hashes equal
`TARGET_FREEZE.sha256` and root's `ROOT_RAW_RECEIPT.json`. MANIFEST lists every committed file.

**Development probe.** All 9 probe runs are archived; they are not evidence. Every run exited 0.
- Runs 004–006 and 008 compiled the four proof modules on the first attempt after approval.
- Run 007 only printed the origin module of each consumed name, so the audit's origin table is exact.
- Run 009 was the audit.

## Audit (`AuditTypeIIRefinedSameLimit-001`)

- **Origin of names.** The two frozen targets come from their own modules, and every consumed original from its true
  module:
  - the predecessor: `originalRefinedAllDepthContinuationTarget`, `refinedAllDepth_holds`, `RefinedAt`, `pieceAt`,
    `parentAt`, `finite_refinedAt`, `pieceAt_sub`, `Refined`, `refinedK`;
  - the marked geometry and the read: `nine_outputs`, `read_point`, `trace_point`, `mem_Ioo_of_budget`;
  - the limit: `exists_uniform_limit` (`WhiteheadSpanningDiskReLevel`);
  - Cantor: `cantorExitLevels`, `gapCentre_sub/add`, `closedGap`, `exists_openGap_of_mem_compl`,
    `zero_lt_leftEndpoint`, `rightEndpoint_lt_one`;
  - `hatch_subset_truncDisk`, `Desc`, `par`, `descPiece`.
- **std3 and safety.** All 23 owned declarations pass std3 with no unsafe/partial/implementedBy. The count includes
  private and generated declarations.
- **Exact types.** Both proofs have exactly the frozen types.
- **Direct consumption.** 16 pairs are checked, following auxiliary proofs:
  - `same_limit` consumes `exists_uniform_limit` and `interior_root_from`;
  - `same_addresses` consumes `finite_refinedAt` and `exists_openGap_of_mem_compl`;
  - the Core consumes `refinedAllDepth_holds`, `same_limit`, `same_addresses`, `nine_outputs`, `mem_Ioo_of_budget`,
    `read_point`, `trace_point`, `pieceAt_sub`, `hatch_subset_truncDisk`, `zero_lt_leftEndpoint` and
    `rightEndpoint_lt_one`;
  - the full literal consumes the Core.
- **Root's gate items, checked in Lean.**
  - **One predecessor call.** `refinedAllDepth_holds` occurs exactly ONCE in `refinedSameLimit_holds` and its
    auxiliary proofs.
  - **The limit of the SAME sequence.** `same_limit` occurs exactly ONCE in the Core, and `exists_uniform_limit`
    exactly ONCE in `same_limit`. The target places `TendstoUniformly Θ Θinf` inside the SAME `∃ Θ b η rseq` that
    carries every accepted sequence field, so its type forces the limit to be of the selected sequence.
  - **One marked-geometry call and one address call.** `nine_outputs` and `same_addresses` each occur exactly ONCE in
    the Core.
  - **No new choice.** The Core contains no `Classical.choose`.
  - **Raw ↔ full literal** holds by `Iff.rfl`, in the official audit.
  - **Literal consumer.** The full literal consumes `refinedSameLimit_holds`.
- **Owned supplier frontier.** 34 modules. None is a shrinking, reembedding, nullity or standardness module.
- **Full transitive closure.** It has 88147 names and 1042 project modules. As in the accepted predecessor's audit, it
  reports three internal closure modules: `BoxShrink`, `CellularShrinking` and `ActualOuterShrink`. They come from
  accepted upstream suppliers; no owned declaration consumes them directly.

## Commits

| commit | content |
|---|---|
| `19bd3c549` / `dd59373c7` | ACK, environment, frozen raw and literal (`-001`), and the review request |
| (this commit) | The four Core modules, the audit, their receipts, REPORT, MANIFEST and the probe archive |

This is an author compile. Root's `a7679e041` is an independent source review of the raw target, with no independent
rebuild. Source integration and an independent Core compile are root's.

## Not claimed; next

This task does not claim any of the following:
- physical diameter decay of the pieces, nonemptiness or survival of every branch, or singleton fibres;
- shrinking, ambient flatness of the limit beyond the inherited `IsFlatTwoCell`, or an ambient isotopy;
- new per-port splitting at deeper ports;
- hairs, the mapping cylinder, Casson standardness, DET or Poincaré.

The exact fibre law reduces the singleton question for `Γ` to address-wise physical decay, which root names as a
separate packet.

The original 4D topological Poincaré theorem remains INCOMPLETE.
