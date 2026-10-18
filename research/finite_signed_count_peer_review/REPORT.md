# Independent review of FiniteSignedCount

**FINAL PASS.** All seven fresh complete-source checks have empty diagnostics;
all 17 new public queries use only `Classical.choice`, `Quot.sound`, and
`propext`. All 5,386 actual import-header sources and 5,425 tracked hashes
are unchanged. Forbidden tokens and unresolved imports are absent, and all
frozen proof hashes match.

The whole final proof was read independently without edits. The reviewed
source is `research/finite_signed_count/FiniteSignedCount.lean`, SHA256
`aac1d15dab7fb194a176f01aa4a440cf29cf88fd9b98c5a7fcf8233fba83317b`,
with 17 public declarations. The six raw finite-geometry sources are rebuilt
only as dependencies; they were authored by this reviewer and independently
reviewed by the root task earlier, so they are not counted as independently
reviewed new declarations here.

## Mathematical checks

* `Index n f` contains the literal plane-field zero set and the actual
  `Fin n × Bool` crossing labels. `point` is the actual core zero-image map
  or the actual finite push-off at a source center. Full image classification
  proves its range is precisely the intersection of the two actual maps.
* Injectivity uses actual core injectivity on zeros, zero/cross separation,
  and the finite crossing injection. It rules out repeated geometric points
  before the sum is reindexed. These are derived conclusions, not fields
  asserting the desired count.
* The empty case is handled correctly. When `n=0` and the zero set is empty,
  `Index` can be empty; `pointSign` chooses a parameter only if membership in
  the actual range supplies one, and otherwise gives zero. No hidden
  `Nonempty Index` or globally defined inverse of an empty map is required.
  On the range, proved injectivity makes the chosen parameter unique.
* `pointFrame` uses actual outside graph/core derivative frames at zeros and
  the actual affine sheet coproduct at crossings. `zero_frame_sign` requires
  genuine differentiability of the field at that zero; it is not inferred
  from mere continuity. `crossing_frame_sign` uses the proved determinant of
  the actual signed-swap derivatives for that kink and branch.
* The sum is first over the actual geometric point range, then transported
  by its genuine injection-range equivalence. Finite zeros and finite labels
  supply a finite parameter type, so the finite-sum calculation does not use
  the infinite-support junk value of `finsum`. The product `Fin n × Bool`
  gives two actual contributions for each independent kink sign.
* The literal planar zero set is definitionally the complex normal-index
  zero set at `outerRadius n`. The final algebraic formula is therefore the
  native real determinant-index sum plus `2 * ∑ k, epsilon(sign k)`.

## Scope issue identified and resolved before freezing

The weaker `signedCount_eq_normalIndex` formula does not require nonzero
outer-boundary values. Its graph-derivative algebra is valid, but that alone
would not place a boundary zero in the specified ambient outside open chart.
The pre-review identified this distinction before the final proof freeze.

The final `signedCount_with_actual_charts` now genuinely uses the natural
outer-boundary nonvanishing assumption in `exists_zero_outside_germs`. It
returns actual outside/local open embeddings and full positive-radius
neighborhood formulas for both pushed and original sheets at every zero.
It also returns every crossing in its actual local chart, the whole-hole
push/core affine formulas (hence both opposite branches), and nondegenerate
frames under the natural regular-zero determinant assumption. The boundary
hypothesis is consumed to derive geometry, rather than added unused.

No repair is requested for this final source. Its count uses the specified
actual charts. Global finite-atlas orientation compatibility, independence
under arbitrary ambient chart choices, a relative-intersection invariant,
and preferred framing are not conclusions of this batch.

## Independent verification

`verify.py` uses official Lean 4.35.0 and compiles all six raw dependencies
and the entire new source into fresh peer-owned objects. It places those
objects first in the dependency path, then checks all 17 public declarations,
the complete actual import-header source closure, configs, provenance and
freeze hashes. It does not use the author objects for any of these seven
freshly checked modules. The authoritative result and exact query file are
`evidence/verification.json` and `evidence/AxiomAudit.lean`.
