# Independent review: finite complex normal index

Verdict: PASS for the two frozen sources and all 28 public declarations.
The root reviewer read both complete sources and rebuilt them into this
review directory, without using the author's batch objects or editing sources.
The actual compilation, import-closure hashes and complete axiom queries are
recorded in `evidence/verification.json`.

The coordinate map is the real orthonormal equivalence between the complex
plane and Euclidean two-space. It transports the actual closed ball, sphere,
zero set and derivatives. The determinant equality follows by conjugation,
so no unproved choice of orientation is inserted. The sum is over the full
zero subtype, reindexed by a genuine equivalence.

The comparison with local degree uses the reference library's derivative
formula at each nondegenerate zero. Finiteness and nonzero boundary supply
the required isolated-zero neighborhood. Equality on the sphere and an
actual continuous nonvanishing boundary homotopy are then passed to the
reference finite local-degree invariance results. Only the two endpoint
fields are assumed to have finite regular zero sets; no unjustified
regularity of intermediate homotopy fields is used.

The gate reports fresh compilation with no diagnostics, 28 queries using
only `propext`, `Classical.choice`, and `Quot.sound`, no forbidden tokens or
unresolved imports, and unchanged hashes. This verifies a normal-field
index theorem. It does not establish preferred framings, ambient Casson
handle realization, relative Casson standardness, or the original
four-dimensional topological Poincare theorem.
