# LB-2: bounded assembly review

Task: `CX-ACTUAL-PAIR-LOWER-BLOCK-REVIEW`.

**Disposition: PASS_WITH_SCOPE.** No defect was found in the checked assembly of
`Poincare4D.ActualPairLowerBlockProof.pairLowerBlockTarget_holds` into the exact
frozen `pairLowerBlockTarget`. This accepts the stated conditional lower-block
construction, not actual handle cancellation, its global normalization inputs,
or Freedman's original theorem.

## Pinned evidence and independence

- Author: Claude-Q; proof `a7f85f435997dddd741e5327149d4b5da56f08e0`.
- Freeze `cbeb05a6ad2524436d27ef1c5e45d703b3305d81`.
- Author handoff `6fb72b59f4857dcb45faf1bb0476f84aa4c3900d`.
- Author scope: `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_pair_lower_block/`.
- Reviewer: Codex subagent `original_clearing_milestone_review`.
- The reviewer did not author LB-2. The reviewer previously reviewed T1/rebase
  and whole-three-handle assemblies and contributed earlier task specifications;
  the reviewer also authored other project suppliers. This is a separate check
  of this assembly, not a wholly independent audit of the entire dependency tree.
- No new Lean compilation, supplier rebuild, global file census, or modification
  of Claude's scope was performed. Eight existing final receipts were checked
  against current source, captured source, and proof-commit bytes. Target/raw
  also match the freeze commit. Exact results are in `EVIDENCE.json`.

All source references below are relative to the author scope unless prefixed
by an absolute path.

## Checked interfaces

| Interface | Result | Source evidence and limitation |
|---|---|---|
| Original telescope retained | PASS | `source/PairLowerBlockTarget.lean:61–107`: original `U`, `g`, Morse data, joint handle family, adjacent critical values, chosen index-2/3 points, and the same existential `C₂/C₃/H₂/L/B₃/Φ` remain. |
| Same `H₂` end and deep laws | PASS | Target:98–104; `source/Whole3Retained.lean:62–72` retains fields of the same `strongCompositionTarget_holds` call and derives its end laws from that call's `B₂`. The lower-block proof does not choose an unrelated favorable `H₂`. |
| Actual lower attaching configuration | PASS, conditional | Target:235–261; `source/PairLowerBlock.lean:79–195`. The original only-cell premise `∀ i : Index F c₂, i = Sum.inl p₂` is explicit. The proof uses actual adjunction cover and full-cell incidence to place the slab-side moved three-face in the original lower copy. |
| Actual top level and physical ends | PASS | Proof:297–344. The two-face uses `cut_face_level`; the pulled-back three-face uses the retained end law and `level_eq_of_boundary_pullback`, against the same actual regular `B₃` flow. |
| Additional original lower gap | PASS as explicit premise; not discharged | Target:264; proof:295,357–362. `AdjacentGap U g f₀ f₁ (c₂ - η₂) c₂` is required for the new conjunct and supplies all three regularity conditions for an original band flow. There is no theorem here choosing a global normalization that supplies this premise. |
| Compact block in the literal original lower set | PASS | Target:270–291; proof:353–379; `source/PairLowerBlockTools.lean:193–343`. One original band transport gives compact `Zlow ⊆ C₂.scales.cut.lowerSet`, off both physical ends, with the specified level and flow-coordinate laws. |
| Same `Gl` extension | PASS | Proof:196–293 and376–379 use the same `Q0.trans (Homeomorph.setCongr hrange)` as the exported `Gl` and as the lower-collar input. Target:282–286 fixes the pointwise extension on both complete original pieces. |
| Exact frontier statement | PASS at its stated scope | Target:287–291 and Tools:272–343 identify an open set intersected with the original lower sublevel. This is relative openness in that lower set; it is not a claim that the entire compact block is open in `W`. |
| Moved original `W` | PASS as inherited conditional branch | Target:292–335 preserves the branch from a **given** level isotopy `Ψ`, including joint forward/inverse continuity and one compact support away the ends. The proof does not derive that `Ψ` from `ψ` or confuse it with `Hc`. |
| Frozen raw and standard axioms | PASS on existing author evidence | `source/GatePairLowerBlock.lean:59–65,74–165`; final receipt `build/GatePairLowerBlock-001.json`: exact raw, 61 owned declarations, standard three axioms and owned safety checks. See limits below. |
| Actual `cp3` transfer / cancellation | MISSING | The new theorem does not construct the common placed union of `Zlow` with both whole cells, transport model `cp3`, or extend the resulting map over the rest of the original space. |

The direct regularity predicate is defined at
`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_common_level_pair/source/ActualCommonLevelPairTarget.lean:50–57`.
Its three components exclude critical points of `g`, `f₀`, and `f₁` in the stated
open window. The actual producer used is
`Poincare4D.RegularLevelSmoothTransport.exists_original_morse_smooth_level_transport`
at `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_regular_level_smooth_transport/ActualSmoothLevelTransport.lean:91`.

## Checked construction, rather than an added success input

`PairLowerBlockTools.exists_lower_collar` constructs the strip map by flowing
the top face represented by the supplied `Gl`. It proves the level equation,
injectivity by the inverse flow, and compactness of the boxed source. The
homeomorphism is then the inverse of this actual compact embedding. The open
strip is treated using the existing finite-dimensional invariance-of-domain
theorem, yielding the precise relative frontier law. Neither an existing
`Zlow` homeomorphism nor a regular-neighborhood/collaring theorem is an input to
that construction. The frozen whole theorem still has the original geometric
and regularity inputs enumerated above.

## Exact next consumer: same-placement boxed chart, then relative transfer

The next task should retain **one output** of LB-2 and its given-`Ψ` branch.
Write `Aψ` for the changed attaching map in Target:312. Define, without choosing
new cells or a new realization,

```text
jlow(x)   = (Φψ (adjunctionLower Aψ (C₂.cut.lowerCopy x))).val
jcell₂(q) = (Φψ (adjunctionLower Aψ (C₂.cut.cellCopy ⟨p₂,q⟩))).val
jcell₃(q) = (Φψ (adjunctionCell  Aψ ⟨p₃,q⟩)).val
Z         = jlow '' Zlow ∪ range jcell₂ ∪ range jcell₃
BOX       = slab Base ∩ {p | ‖p.base.1‖ ≤ 2 ∧ ‖p.base.2‖ ≤ 2}
```

Here `jlow` is defined on the original lower subtype; the notation suppresses
only its membership proof. Prove `Z ≃ₜ (BOX ∪ H2 ∪ H3)` with the three full
branch formulas `Ψlow`, `φ2 ∘ Ec₂ ∘ Dtwo.sourceEquiv`, and
`φ3 ∘ Ec₃ ∘ Dthree.sourceEquiv`. The same `Gl` and the retained original
adjunction laws supply candidate seam data, but the actual three-way overlap
fibers and chart construction are **not** proved by LB-2 itself. In particular,
do not replace `jlow '' Zlow` by the literal original `Zlow` without a separate
equality proof. The whole-cell branch at Target:324–335 already uses `Φψ`.

The model theorem is
`Poincare4D.Geometric23Cancellation.ReferencePair.cp3Target_holds`, with its
type at `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/reference_23_pair_model/source/ReferencePairModelTarget.lean:73–83`
and proof at `ReferencePairModel.lean:687–689`. Its map has type
`(slab Base ∪ H2 ∪ H3) ≃ₜ slab Base`, preserves the base coordinate, and is the
identity on height `-1` and where `φstd = 0`.

After the boxed chart is proved, restrict that model map to the boxed union,
and construct a map **from `Z` to the placed lower block**, using the lower-block
chart on the codomain. It is not a `Z` self-homeomorphism formed by blindly
writing `ΨZ.symm ∘ h ∘ ΨZ`. The subsequent task must transport the frontier law
through the same placement, prove agreement with the unchanged outside part,
and prove both directions of the resulting relative gluing. Compatibility
with any unselected pieces of the original adjunction belongs to that actual
extension obligation; this review has not supplied it or proved it impossible.

## Audit limits and residual inputs

The gate strictly rejects owned axioms, unsafe/partial/implemented-by declarations
and nonstandard transitive axioms. Its producer-closure check counts five core
`implemented_by` metadata entries; it does not certify their absence everywhere.
Its name-based regular-neighborhood exclusion is useful provenance data, not
a substitute for mathematical source review. The source check above concerns
the actual lower-block construction and its direct interfaces.

Still explicit or unproved: an admissible `ψ` with the moved singleton, the
given supported isotopy `Ψ` for moved-W realization, the original only-cell
premise, the fresh lower regular gap, actual boxed-union chart and relative
`cp3` extension, cancellation in the original full cobordism, and the global
product. No percentage, canonical integration, or completion of Whitney/DET,
Casson standardness, or the original Poincaré theorem follows from this review.
