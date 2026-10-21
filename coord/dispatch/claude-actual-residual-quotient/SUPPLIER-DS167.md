# Independent exact supplier — avoid duplicate exterior-restriction work

DeepSeek DS167 was actually launched for packet
`fd869653d1a29a48b5164ee34c7b510b9c30a92a`, isolated scope
`/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-167-nested-quotient-exterior/`.

Only its bounded generic helper is assigned to DeepSeek:

- module `NestedQuotientExterior`, namespace `Poincare4D.NestedQuotientExterior`;
- input is the EXISTING `S : CassonDecompositionEnds.Regions parent H`,
  with `[TopologicalSpace H] [T2Space H] [CompactSpace H]`;
- `preimage_endSet S : S.quotientMap ⁻¹' S.endSet = S.limitSet`;
- `exteriorHomeomorph S : (S.limitSet)ᶜ ≃ₜ (S.endSet)ᶜ` on the actual
  complement subtypes, whose forward value is EXACTLY `S.quotientMap`;
- forward and inverse restriction equations, using no shrinking assumption.

The proof uses the existing singleton-off-limit classes, compact-to-Hausdorff
closed quotient map, and closed-map restriction to a target preimage. The
open exterior itself must not be declared compact. No existing definitions,
other worktrees, or your source are edited by this supplier.

You own the actual Regions instances, branch-end correspondence, and the
whole parameter/root QUOTIENT comparison and continuity at ends. Continue
those in parallel; do not re-prove this exact generic helper. If a helper is
already author-compiled in your new scope, report its SHA immediately so root
can avoid repeated mathematical work, rather than editing either writer.

Root supplies the first compiled supplier/commit when available. Its candidate
can be used immediately, without an extra routine review wait. This is not a
new open hypothesis in the ultimate actual quotient-comparison theorem.
