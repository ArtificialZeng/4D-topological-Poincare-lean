# CL-ACTUAL-TYPE-II-REFINED-ALL-DEPTH-CONTINUATION: author report

Claude proof engineer (LEAD-011), branch `agent/claude`, exclusive scope
`research/git_claude/actual_type_ii_refined_all_depth_continuation/`.

| step | commit |
|---|---|
| Dispatch | `integration f70bac77a` |
| Freeze | `380eae236` |
| Review request | `44efbb8ff` |
| Root raw approval, Core authorized | `1ad203923` |

As the TASK required, no proof was compiled before that approval. Probes 001–006 compiled only the targets and their
definitional checks. The proofs were drafted as text before the approval and compiled only after it (probes 007
onwards).

## Result

The frozen `originalRefinedAllDepthContinuationTarget` and its full literal are proved with official Lean 4.35. The
proofs are `refinedAllDepth_holds` and `refinedAllDepthFullLiteral_holds`. The axioms are only `propext`,
`Classical.choice` and `Quot.sound`.

`refinedRelevel_holds` is invoked exactly ONCE. Its ENTIRE tuple is returned: the base tuple, the refined depth-one
geometry, the SAME `θ₂`, `b₂`, `ε₂` and `r`, and all fourteen height fields. Inside the SAME `∃ θ₂ b₂ ε₂ r` the proof
adds three blocks.

**1. Exact routing.** `ancestor T (D + 2) j (liftVertex u) = (firstAncestor j u).val` for every original depth `j`,
with no caller hypothesis.

**2. The fixed-first refined all-depth geometry**, for every stage `n`:
- the actual pieces `pieceAt n` are compact and pairwise disjoint;
- they exactly cover each coarse original depth-`(n + 1)` piece;
- they are strictly nested in the ambient space: `pieceAt (n + 1) q ⊆ interior (pieceAt n (parentAt n q))`.

The first-component tag is fixed, the unsplit fallback is kept, and empty pieces and labels are supported.

**3. The actual recursive continuation.** `Θ 0 = θ₂`, `b 0 = b₂` and `η 0 = ε₂`, all by `rfl`.
- **At every stage:**
  - `Θ n` is continuous;
  - `b n` is injective with values in `cantorExitLevels`, and `Θ n = b n q` on the closed piece;
  - `η n > 0`, with the `8 η n` separation and the gap margin at depth `e.length + n + 4`.
- **The transitions:**
  - `0 < rseq n` and `η (n + 1) ≤ η n / 2`;
  - each exit lies within `η n` of its parent's value;
  - the support lies in the parent interiors, with `Θ (n + 1) = Θ n` off them and off the thickenings;
  - `|Θ (n + 1) − Θ n| ≤ η n`.
- **The budgets:**
  - dyadic decay `η (n + m) ≤ η n / 2^m`;
  - telescoping `|Θ (n + m) − Θ n| ≤ 2 η n − 2 η (n + m)`;
  - `Θ n = θ₂` off the initial refined interiors;
  - `|Θ n − θ₁| ≤ 2 ε₀`.

## Proof

1. **Routing** (`TypeIIRefinedAllDepthGeometry`). The leaf `children_cast`, proved by `subst`, together with
   `Nat.add_right_comm` and proof irrelevance of the cast, gives the immediate-parent bridge. Induction on `j` then
   gives the exact routing.
2. **Geometry.**
   - **Eligible first ports** use the SAME `componentDescendant_holds` at `v₀ = firstAncestor (n + 1) u` on the proved
     routes (`eligible_trace`, `eligible_nest`). At the successor both sides use the same first ancestor (`rfl`) and
     the same tag.
   - **Unsplit ports** use `isCompact_descPiece`, `disjoint_descPiece` and `desc_nested`.
3. **The step** (`TypeIIRefinedAllDepthStep`).
   - **Rooms.** `U q = interior (pieceAt n (parentAt n q))`. `Θ n` is constant on it because it is constant on the
     whole closed parent (`interior_subset`).
   - **Exits.** `exists_exitLevels_near` with radius `η n` and forbidden set `∅`, coded by `Fintype.equivFin`.
   - **The perturbation.** `exists_relevel_finset` with `M = η n`.
   - **Scales.** `exists_sep` and `common_margin (e.length + (n + 1) + 4)`, with
     `η' = min (η n / 2) (min (σ/8) (ρ/4))`.
4. **The sequence** (`TypeIIRefinedAllDepthCore`). The ONE chosen `stepQ`, a single `Classical.choose`, gives the
   whole next tuple and its radius `rseq n` together. The stages are built by dependent `Nat.rec` from the SAME
   `(θ₂, b₂, ε₂)`. The coarse `relevelLimit_holds` is NOT used.
5. **The budgets.**
   - Decay and telescoping follow by induction on `m`.
   - **Outside-fixedness.** `interior_root` composes strict nesting to put every later interior inside an initial one.
   - **Final bound.** It uses `2 ε₂ ≤ ε₀` and the inherited `|θ₂ − θ₁| ≤ ε₀`.

## Receipts

All receipts come from official `environment/build.py`, with exit 0 on the first attempt, under environment sha256
`90c9b42f…`. This scope's Mathlib overlay has certificate `1a17cfdf…` and is not committed. Every log is empty, except
the audit's, which contains only gate and `#print axioms` output.

| module | receipt | source sha256 | peak RSS | time |
|---|---|---|---|---|
| TypeIIRefinedAllDepthTarget (frozen) | `-001` | `39618ada…` | 3.81 GB | 6 s |
| TypeIIRefinedAllDepthFullLiteralTarget (frozen) | `-001` | `cb47d344…` | 3.80 GB | 6 s |
| TypeIIRefinedAllDepthGeometry | `-001` | `5e94be83…` | 3.77 GB | 9 s |
| TypeIIRefinedAllDepthStep | `-001` | `5edceb81…` | 3.84 GB | 5 s |
| TypeIIRefinedAllDepthCore | `-001` | `b839ab35…` | 3.85 GB | 14 s |
| TypeIIRefinedAllDepthLiteral | `-001` | `9a48fc2c…` | 3.81 GB | 7 s |
| AuditTypeIIRefinedAllDepth | `-001` | `d4bb7ff2…` | 4.62 GB | 149 s |

**Source binding.** In every receipt, `source_sha256` before and after compilation are equal. The target hashes equal
`TARGET_FREEZE.sha256` and root's `1ad203923` record. MANIFEST lists every committed file.

**Development probe.** All 11 probe runs are archived; they are not evidence.
- **Run 003, the one failure.** Pattern-matching `firstAncestor` was not definitionally equal to the literal's
  `Nat.rec`, which broke `Iff.rfl`. The raw target was therefore frozen with the explicit `Nat.rec`, with the same
  equations by `rfl`.
- **Runs 007–010.** All four proof modules compiled on the first attempt after approval.

## Audit (`AuditTypeIIRefinedAllDepth-001`)

- **Origin of names.** The two frozen targets come from their own modules, and every consumed original from its true
  module:
  - the predecessor: `originalRefinedDepthOneRelevelTarget`, `refinedRelevel_holds`, `Refined`, `refinedK`,
    `firstDisk`, `firstDisk_sub`;
  - the relevel step: `exists_sep`, `StageInv`;
  - the exits and the perturbation: `common_margin`, `exists_exitLevels_near`, `exists_relevel_finset`;
  - the descendants: `componentDescendant_holds`, `liftVertex`, `ancestor`;
  - the descendant trace: `Desc`, `par`, `descPiece`, `isCompact_descPiece`, `disjoint_descPiece`, `desc_nested`.
- **std3 and safety.** All 74 owned declarations pass std3 with no unsafe/partial/implementedBy. The count includes
  the `State` structure and its generated declarations.
- **Exact types.** Both proofs have exactly the frozen types.
- **Direct consumption.** 25 pairs are checked, following auxiliary proofs:
  - the routing consumes `children_cast`;
  - the geometry consumes the SAME `componentDescendant_holds` and the descendant-trace lemmas;
  - the step consumes `exists_exitLevels_near`, `exists_relevel_finset`, `exists_sep` and `common_margin`;
  - the Core consumes `refinedRelevel_holds` and the sequence lemmas.
- **Root's gate items, checked in Lean.**
  - **One predecessor call.** `refinedRelevel_holds` occurs exactly ONCE in `refinedAllDepth_holds` and its auxiliary
    proofs.
  - **One choice per step.** `stepQ` contains exactly ONE `Classical.choose`.
  - **Raw ↔ full literal** holds by `Iff.rfl`, in the official audit.
  - **Stage zero is literally the accepted data.** `RefinedAt T D w 0 = Refined T D w` and
    `pieceAt T D w L 0 = refinedK L`, both by `rfl`, in the official audit.
  - **Literal consumer.** The full literal consumes `refinedAllDepth_holds`.
- **Owned supplier frontier.** 35 modules. None is a shrinking, reembedding, nullity or standardness module.
- **Full transitive closure.** It has 88114 names and 1036 project modules.

## Commits

| commit | content |
|---|---|
| `380eae236` / `44efbb8ff` | ACK, environment, frozen raw and literal (`-001`), and the review request |
| (this commit) | The four Core modules, the audit, their receipts, REPORT, MANIFEST and the probe archive |

This is an author compile. Root's `1ad203923` is an independent source review of the raw target, with no independent
rebuild. Source integration and an independent Core compile are root's.

## Not claimed; next

This task does not claim any of the following:
- a uniform limit of `Θ n`;
- physical diameter decay, or survival of every component;
- singleton fibers, or new per-port splitting at deeper ports;
- ambient flatness, an isotopy or shrinkability;
- hairs, the mapping cylinder, Casson standardness, DET or Poincaré.

The dyadic scalar control would support a later scalar uniform-limit / gap consumer, which root names as a separate
packet.

The original 4D topological Poincaré theorem remains INCOMPLETE.
