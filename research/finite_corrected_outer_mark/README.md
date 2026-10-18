# Actual corrected finite outer marking

This batch has two proof sources and 31 named public declarations (27 + 4), all for arbitrary finite `n`, including `n = 0` and every `sign : Fin n → Bool`.

`FiniteCorrectedOuterMark.lean` derives the rotation integer `(-2) * ∑ k, ε(sign k)` from the already proved native normal index of the explicit corrected field. It precomposes the original actual outer marking by the proved full solid-torus homeomorphism. The resulting marking is a closed embedding, has the same full image, fixes its center pointwise, preserves the entire parameter-torus boundary and its image, and satisfies the full product-twist coordinate formula. When there are zero kinks it is the original marking. The center equality alone is never used as a framing comparison.

The normal trajectory at each positive real parameter `0 < a ≤ normalRadius` has the displayed integer as its actual native winding. Its actual peripheral circle is a closed embedding into the complement of the entire immersed core, with the precise full-marking formula.

`FiniteCorrectedMarkField.lean` consumes the separately frozen actual corrected field boundary calculation. Equality of actual normal winding gives a homotopy of the normal loops, which the proved peripheral construction sends to a homotopy wholly inside the actual core complement. It also composes the established one-way comparison for every admissible regular zero-count field. A field with the same winding is not asserted pointwise equal to the monomial torus twist.

The conclusion is an actual entire-torus representative of the derived zero-count boundary class. It does not establish a preferred longitude, a preferred framing, a parent Kirby zero framing, or ambient/framing isotopy.

All imports are from the verified canonical 417 modules, except the batch’s own first-source import. Only the second source’s import was migrated after canonical 417 passed; its proof body stayed byte-for-byte unchanged. The earlier successful raw-dependency gate is preserved in `evidence_raw_import` and is not the final gate. The final author gate rebuilds both own sources into fresh objects, then checks all 31 public declarations, the standard axiom set, exact source locks, forbidden tokens, and the complete import-header/configuration source-hash closure. Independent review remains a separate gate.
