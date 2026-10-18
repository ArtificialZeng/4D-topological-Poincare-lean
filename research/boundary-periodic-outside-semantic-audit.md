# Independent audit: actual periodic outside family

The root reviewer read the full frozen 400-line source, independently checked its physical formulas and compactness arguments, then ran fresh Lean source checking and eight key axiom queries. No source was edited during this review.

Source: `formal435/Poincare4D/BoundaryPeriodicOutside.lean`, SHA-256 `c332c0db35101dd7ef5056c6e5347739e7d181a1bb7e36eeea4be59daf504341`.

The cubic Bezier identity and quartic transverse correction are actual equalities of the implemented planar family. The projection factorization controls the own-hole distance uniformly near the complete closed left half-arc; compactness supplies a single positive transverse width. Nonnegative real part gives the opposite-hole bound, and the proved reflection supplies the right half. The strict interior-time statement excludes both ports while retaining the full endpoint membership statement. The zero arc is injective by strict monotonicity of its actual real coordinate. Four derivatives are derivatives of the implemented coordinate functions, and the central Jacobian is strictly positive on the entire closed time interval, including both endpoints.

Fresh checks passed under Lean 4.35.0-rc3: direct source exit 0, empty diagnostics; 8/8 axiom queries, only `Classical.choice`, `Quot.sound`, and `propext`; the source and three dependency hashes remained unchanged. Evidence: `research/boundary_periodic_outside_semantic/`.

Scope: this proves the actual planar strip membership, central embedded arc and nondegenerate central Jacobian. It does not assert injectivity of the whole strip, a periodic solid torus, framing, or the original four-dimensional recognition theorem.
