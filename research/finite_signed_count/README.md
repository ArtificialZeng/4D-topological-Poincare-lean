# Actual finite-kink signed count

`FiniteSignedCount.lean` is a new research source using only canonical dependencies and the six explicitly frozen finite normal push-off/germ sources recorded in `source-freeze.json`. It does not modify those sources or the main aggregate.

For arbitrary `n : ℕ`, `sign : Fin n → Bool`, a continuous bounded normal field `f` on the actual source disk, and a nonzero constant whole-hole value `w`, the source proves:

- `Index n f = zeroSet n f ⊕ (Fin n × Bool)` maps injectively onto exactly the actual `fieldPush`/`coreDisk` image intersection. The established geometric zero/crossing separation is used, so the sum counts each image point once.
- `pointFrame` uses the actual ordered outside graph/core derivative at a normal zero and the actual ordered affine crossing frame at a crossing. `pointSign` is the native integer `SignType.sign` of that determinant; signs are not assigned from the kink Boolean.
- `signedCount_eq_normalIndex` derives
  `signedCount = ComplexNormalIndex.normalIndex (outerRadius n) f + 2 * ∑ k, (if sign k then -1 else 1)`.
  Finite zeros are required to split the `finsum`; differentiability identifies the outside derivative with the normal derivative. The determinant computation, rather than a sign hypothesis, supplies each crossing's contribution.
- `signedCount_with_actual_charts` is the geometric endpoint. In addition to the formula it derives the actual open outside/local ambient charts, full-neighborhood formulas for both sheets at every zero, whole-hole affine formulas and actual crossing chart membership, and bijectivity of every ordered frame. Boundary nonvanishing is genuinely consumed by the zero-germ construction; regularity is genuinely consumed by frame nondegeneracy.

The weaker algebraic formula deliberately does not require boundary nonvanishing or nonzero zero determinants. Without those hypotheses it is only the sum of the specified formal derivative signs: a zero on the outer boundary need not lie in the outside ambient open chart. The final geometric endpoint retains the natural hypotheses needed to interpret all summands using actual open charts. It does not add unused geometric hypotheses to the weaker formula.

The `n = 0` case and an empty zero set are allowed. In that case `Index n f` can be empty. Thus `pointSign` selects an inverse parameter only when one exists and is zero off the point range; no `Nonempty (Index n f)` assumption is hidden in its definition. On the actual range injectivity proves the selected parameter is unique.

The counted signs are relative to the explicitly specified actual charts. This batch does not prove positivity of every chart transition, independence from arbitrary ambient charts, invariance under arbitrary ambient perturbation, preferred/zero framing, or an infinite Casson-handle conclusion. The winding consumer is left for a short later source after the arbitrary-phase degree bridge is canonical, avoiding duplicate raw/canonical namespaces in this batch.

Official Lean 4.35.0 verification: run `python3 research/finite_signed_count/verify.py`. It freshly compiles the six raw dependencies and this complete source, queries all 17 public declarations, checks the standard axiom set, and records recursive import-header/configuration/freeze hashes before and after. The final machine result is `evidence/verification.json`. `attempts/algebra-only-16/` preserves the earlier successful weaker formula check before the final genuine-chart endpoint was added; it is not the final frozen batch.
