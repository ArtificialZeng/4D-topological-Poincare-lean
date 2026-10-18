# Independent global proper Morse review

PASS for the two stated boundaryless-manifold theorems. The complete frozen
`GlobalProperMorse.lean` source and all three private helpers were read. It was
freshly compiled into an empty independent output directory using official
Lean 4.35.0, with no diagnostics. The compiled module census gives exactly the
two declared public theorems; both axiom queries contain only `propext`,
`Classical.choice`, and `Quot.sound`.

The initial compact-exhaustion stage is genuinely empty. At each successor,
the accepted compact relative correction is applied outside the preceding
compact set, preserves a real open buffer, and makes the larger compact set
Morse. Dependent natural-number recursion constructs the sequence; it is not
an input certificate. The final value at a point is the value at its first
exhaustion index. Monotonicity and exact stationarity show agreement with each
later stage throughout its compact set. Because the exhaustion sets form
neighborhoods, the limit is locally one of the actual smooth finite stages.
This proves smoothness and transfers the native critical/Hessian predicates.
The latter transfer is justified at full chart neighborhoods under the stated
boundaryless model assumption.

The geometric error estimate is proved for every finite stage and then for
the final pointwise choice. The uniform value bound yields actual global
properness by closed-subset containment inside compact preimages of the
original proper map. The second theorem constructs a nonnegative smooth
proper seed using the previously accepted seed theorem, shifts it by one,
and applies the first theorem. Nonnegativity and compact sublevel sets are
proved; a proper seed is not an additional input to that second theorem.

The exact frozen source SHA-256 is
`4d14c1fa078ca852e4f43c874363fd177a0403da6c9f68a14ee4e85098b1a847`.
The source and 4,581 selected prior objects, including their loader sidecars,
were matched against the author run's recorded versions. All 22 selected
research objects have independent whole-source evidence, including the B9
correction chain and smooth proper seed. The author GlobalProperMorse object
was excluded. The actual header closure contains 4,582 sources including
implicit Init; all 41,910 tracked hashes remained unchanged. This is one
fresh source check, not a fresh rebuild of the entire imported library.

Evidence: `evidence/verification.json`, `compiled-declarations.json`, both
axiom outputs and the recorded commands. Independent session 31013 ended
with exit 0. No proof repair was necessary.

This proves genuine global proper Morse existence on the stated boundaryless
manifolds. It does not impose boundarylessness on the capped W or establish
the same-W boundary extension, handle decomposition, handle cancellation,
Casson standardness, smoothing existence, or the original Poincare theorem.
