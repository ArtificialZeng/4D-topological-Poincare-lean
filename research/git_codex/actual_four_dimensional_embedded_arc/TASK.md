# Actual four-dimensional regular embedded interval arc

Exclusive scope: `research/git_codex/actual_four_dimensional_embedded_arc/`.
Reference and prior proved source is read-only. No Git/index or Engine actions.

For a genuine smooth boundaryless four-dimensional manifold with the SAME
`I4 : ModelWithCorners ℝ (Fin 4 → ℝ) H`, prove from `IsOpen D`, `p ≠ q`
and `JoinedIn D p q` alone that there exists `γ : ℝ → M` satisfying

```lean
ContMDiff 𝓘(ℝ, ℝ) I4 ∞ γ ∧ γ 0 = p ∧ γ 1 = q ∧
(∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ D) ∧
Set.InjOn γ (Set.Icc (0 : ℝ) 1) ∧
∀ t ∈ Set.Icc (0 : ℝ) 1,
  mfderiv 𝓘(ℝ, ℝ) I4 γ t (1 : ℝ) ≠ 0
```

No given smooth path/loop, regular arc or desired embedding is allowed as a
final input. Conditional checkpoints must state their unresolved inputs.

Reuse fixed-SHA `5ed432110ef05ee85102d3640d3be73f9f5476c3` relative embedded
periodic-loop producer. Extract only the exact needed smooth-loop
approximation proofs from reference GeneralPosition.lean (target at 1769),
with line/source hashes and actual official compiler evidence. Existing
proved engines are not rebuilt. The preferred construction uses the
continuous forward/back loop obtained from the supplied path, free smooth
and embedded approximation, and existing local chart-supported point-motion
proofs to restore endpoints in disjoint subsets of D.

Consumer: the actual protected continuous physical-end paths in the
four-dimensional boundaryless original physical end become regular embedded
boundary arcs for the paper printed441 construction. Neat level feet,
framings/tubes and relative handle exchanges remain later obligations.
The native capped W with boundary is not given an unsupported full-real
endpoint smoothness statement.
