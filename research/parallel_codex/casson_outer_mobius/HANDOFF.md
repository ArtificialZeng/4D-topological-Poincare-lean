# Outer Mobius strip: author verification

The frozen source is `../casson_normal_product/OuterMobius.lean`, SHA-256
`fb4e52e5e23461a3992450ec9c0757c6c188295bf885dd8aa9034e424f7040b9`.

Lean 4.35.0 freshly compiled this source with no diagnostics. Compiled declaration inventory and all nine public axiom queries passed; dependencies use only `propext`, `Classical.choice`, and `Quot.sound`. See `evidence/verification.json`. This is author verification; independent review has been requested from the normal-product worker.

The explicit map `(t + i*a)/(1 - i*a*t)` is jointly continuous, agrees with `t` at `a = 0`, is injective on pairs with `|a| < 1`, stays in the unit disk for `|t|, |a| ≤ 1`, and has the exact boundary phase `Circle.exp (2 * Real.arctan a)` at `t = 1`. These are inputs for the outer-annulus part of the actual disk normal-product construction, not a completed global normal product or Casson standardness theorem.

Two additional pinned Mathlib sources were freshly compiled; their commands and hashes are in `additional-library-builds.json`. The read-only namespace overlay is `prerequisite-objects/`. Those source/object bytes were included in the gate's unchanged-hash check. The additional build-record JSON itself was not among the gate's control-file hash inputs; it is supporting provenance, not an independently verified result.
