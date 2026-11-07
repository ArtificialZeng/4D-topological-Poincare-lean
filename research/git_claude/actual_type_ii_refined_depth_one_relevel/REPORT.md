# CL-ACTUAL-TYPE-II-REFINED-DEPTH-ONE-RELEVEL: author report

Claude proof engineer (LEAD-011), branch `agent/claude`, exclusive scope
`research/git_claude/actual_type_ii_refined_depth_one_relevel/`.

| step | commit |
|---|---|
| Dispatch | `integration cbee9e54a` |
| Freeze | `2d88c4f8c` |
| Review request | `d584b4e3c` |
| Root raw PASS, Core authorized | `93c98f996` |

As the TASK required, no proof was compiled before that approval. Probes 001–005 compiled only the targets and their
`Iff.rfl` equivalence. The proofs were drafted as text before the approval and compiled only after it (probes 006
onwards).

## Result

The frozen `originalRefinedDepthOneRelevelTarget` and its full literal are proved with official Lean 4.35. The proofs
are `refinedRelevel_holds` and `refinedRelevelFullLiteral_holds`. The axioms are only `propext`, `Classical.choice` and
`Quot.sound`.

`relevelBase_holds` is invoked exactly ONCE. Its ENTIRE tuple is returned, including the same `θ₁`, `a`, every
boundary / gap / mark / flatness field, and `ε₀` with its `StageInv` and margins. Inside the SAME `∃ ε₀`:

**Labels.** `Refined` is the coarse label `(h, u)` with a branch tag. The tag `true` is allowed only for an eligible
first port: `phaseBudget k < 1 ∨ T.kinkCount (D + 1) w ≤ 9`. Every other port is a single unsplit label carrying its
whole original piece. Empty pieces and an empty index are both supported.

**Geometry.**
- every `K(q)` is compact, and distinct labels have disjoint pieces;
- every `U(q)` is open, and `K(q) ⊆ U(q) ⊆ interior (old(0, h, par u))`;
- each coarse original depth-one piece is exactly the union of its refined pieces.

**The actual continuous second height `θ₂`.**
- `b₂` is injective with values in `cantorExitLevels`, and each `b₂ q` is within `ε₀` of the SAME parent value
  `a (h, eqDesc0 (par u))`;
- `θ₂ = b₂ q` on `K(q)`;
- `0 < ε₂ ≤ ε₀/2` and `0 < r`;
- the `8 ε₂` separation, and the gap margin at depth `e.length + 4`;
- the thickenings of nonempty pieces lie in the rooms;
- `θ₂ = θ₁` off those thickenings and off the old depth-zero interiors, and `|θ₂ − θ₁| ≤ ε₀`.

## Proof

1. **Geometry** (`TypeIIRefinedDepthOneRelevelGeometry`).
   - **Routing** at depths one and zero holds by `rfl`. `liftVertex` is `Fin.cast` along a definitional equality,
     and then `ancestor` and `par` unfold. It is not assumed.
   - **Eligible ports** use the SAME `componentDescendant_holds` at `v₀ = par u`:
     - its routed depth-one compact / disjoint / covering fields;
     - its `j = 0` nesting, which lands in `interior (firstDisk)` because `firstDisk ⊆ old(0)`.

     The inclusion `firstDisk ⊆ old(0)` comes from the SAME `ramifiedComponent_holds`.
   - **Unsplit ports** use `desc_nested`, `isCompact_descPiece` and `disjoint_descPiece`.
   - **Disjointness.** Labels with distinct coarse parts are disjoint by `disjoint_descPiece`. Labels with the same
     coarse part differ in their tag, which forces eligibility, and then the two components are disjoint.
2. **The height** (`TypeIIRefinedDepthOneRelevelCore`), following the accepted relevel-step pattern:
   - **Exits.** `exists_exitLevels_near` gives exits at each old parent value, with radius `ε₀` and forbidden set `∅`.
     They are coded by `Fintype.equivFin Refined`, and distinct parents stay distinct through `StageInv`'s `8 ε₀`.
   - **The perturbation.** `exists_relevel_finset` runs on `univ.filter (K q).Nonempty`, with the actual `K` and `U`,
     `θ₁ = parentHeight` on `U` (from `StageInv`'s constancy), and `M = ε₀`.
   - **Scales.** `exists_sep` and `common_margin` at `e.length + 4`, with `ε₂ = min (ε₀/2) (min (σ/8) (ρ/4))`.

## Receipts

All receipts come from official `environment/build.py`, with exit 0 on the first attempt, under environment sha256
`391b081b…`. This scope's Mathlib overlay has certificate `1a17cfdf…` and is not committed. Every log is empty, except
the audit's, which contains only gate and `#print axioms` output.

| module | receipt | source sha256 | peak RSS | time |
|---|---|---|---|---|
| TypeIIRefinedDepthOneRelevelTarget (frozen) | `-001` | `0599d9a2…` | 3.81 GB | 6 s |
| TypeIIRefinedDepthOneRelevelFullLiteralTarget (frozen) | `-001` | `b40431d4…` | 3.78 GB | 6 s |
| TypeIIRefinedDepthOneRelevelGeometry | `-001` | `1708a233…` | 3.80 GB | 20 s |
| TypeIIRefinedDepthOneRelevelCore | `-001` | `13ac83fb…` | 3.86 GB | 7 s |
| TypeIIRefinedDepthOneRelevelLiteral | `-001` | `0d5f5b51…` | 3.80 GB | 6 s |
| AuditTypeIIRefinedDepthOneRelevel | `-001` | `0e57aa18…` | 4.61 GB | 157 s |

**Source binding.** In every receipt, `source_sha256` before and after compilation are equal. The target hashes equal
`TARGET_FREEZE.sha256` and root's `93c98f996` record. MANIFEST lists every committed file.

**Development probe.** All 13 probe runs are archived; they are not evidence. The failures were:
- 001: implicit `T D w` in unannotated binders of the raw tail, fixed before the freeze;
- 006, 007 and 009:
  - the routed nesting hypothesis was stated with unreduced lambdas, so it is restated with its intended type;
  - the Core needed the Geometry object;
  - one supplier name needed qualification;
  - the deprecated `if_pos` / `if_neg` were renamed.

## Audit (`AuditTypeIIRefinedDepthOneRelevel-001`)

- **Origin of names.** The two frozen targets come from their own modules, and every consumed original from its true
  module:
  - the relevel step: `relevelBaseTarget`, `relevelBase_holds`, `StageInv`, `exists_sep`;
  - the exits and margins: `common_margin`, `exists_exitLevels_near`;
  - the generic perturbation: `exists_relevel_finset`;
  - the predecessors: `componentDescendant_holds`, `liftVertex`, `ramifiedComponent_holds`, `phaseBudget`;
  - the descendant trace: `Desc`, `par`, `descPiece`, `isCompact_descPiece`, `disjoint_descPiece`, `desc_nested`.
- **std3 and safety.** All 24 owned declarations pass std3 with no unsafe/partial/implementedBy.
- **Exact types.** Both proofs have exactly the frozen types.
- **Direct consumption.** 15 pairs are checked, following auxiliary proofs:
  - the geometry consumes the SAME `componentDescendant_holds`, `ramifiedComponent_holds` and both routings;
  - the core consumes `relevelBase_holds`, `exists_exitLevels_near`, `exists_relevel_finset`, `exists_sep` and
    `common_margin`.
- **Root's gate items, checked in Lean.**
  - **One base call.** `relevelBase_holds` occurs exactly ONCE in `refinedRelevel_holds` and its auxiliary proofs.
  - **Definitional equivalence.** Raw ↔ full literal is reproved by `Iff.rfl` in the official audit, with the
    standard axioms only.
- **Owned supplier frontier.** 34 modules. None is a shrinking, reembedding, nullity or standardness module.
- **Full transitive closure.** It has 88061 names and 1032 project modules.

## Commits

| commit | content |
|---|---|
| `2d88c4f8c` / `d584b4e3c` | ACK, environment, frozen raw and literal (`-001`), and the review request |
| (this commit) | The three Core modules, the audit, their receipts, REPORT, MANIFEST and the probe archive |

This is an author compile. Root's `93c98f996` is an independent source review of the raw target, with no independent
rebuild. Source integration and an independent Core compile are root's.

## Not claimed; next

This task does not claim any of the following:
- flatness of `θ₂`;
- an all-depth refined index, or a limit of the refined heights;
- branch survival, contraction or singletons;
- radial identification, hairs, the mapping cylinder, Casson standardness, DET or Poincaré.

The whole first disks are NOT moved, because they may meet the boundary of the coarse depth-zero piece. Only the
strictly nested depth-one pieces are moved.

The original 4D topological Poincaré theorem remains INCOMPLETE.
