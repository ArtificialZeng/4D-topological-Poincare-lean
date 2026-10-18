# Actual formal whole-horn restriction lift — author handoff

Actual endpoint: `LashofFormalHornRestriction.exists_horn_extension` in `FormalHornRestriction.lean`.

```lean
(m : ℕ) (i : Fin (m+2)) (hXK : X ⊆ K) (hXclosed : IsClosed X)
(G : FormalGerm (E := E) (LashofSimplexHornPair.horn m i) M Q K)
(b : FormalGerm (E := E) (LashofSimplexHornPair.Simplex m) M Q X)
(hcompat : restrict hXK G = reparam b (LashofLocalGermRestriction.hornInclusion m i))
⊢ ∃ F : FormalGerm (E := E) (LashofSimplexHornPair.Simplex m) M Q K,
    reparam F (LashofLocalGermRestriction.hornInclusion m i) = G ∧
    restrict hXK F = b
```

Ambient assumptions: topological additive group model E, original charted spaces M/Q, and M metrizable. K is arbitrary; only X is closed. m=0 is included (the one-simplex/two-vertex horn).

The proof chooses actual quotient representatives and their ONE original uniform agreement witness. It invokes the canonical `HornSpatial.exists_horn_representative_extension` on the actual open G domain, with ξ the pullback of ORIGINAL τM along its inclusion. The new `AmbientPullback` helper uses the existing `pullbackCompositionHomeomorph` to add/remove only redundant subtype tags; it never substitutes τ(domain) for τM. The canonical output source/value laws directly give both UniformlyAgree relations, hence both exact original quotient equalities. The last module transports the native standard-simplex/horn pair through the actual existing coordinate homeomorphism to the SAME coordinate simplex and horn of the current simplicial germ carrier.

Official Lean 4.35 compiled all three new modules separately, and `TerminalCheck.lean` compiled the literal exact endpoint type, four terminal transitive-axiom queries (standard three only), plus an actual original-ℝ identity-data example with nonempty X={0}, K=univ and m=0. No old library was rebuilt/re-audited. This is author compile + terminal-query evidence, not a new all-owned or independent gate. Intermediate elaboration failures are retained in build/.

Usable new prefix: `formal_horn_restriction/build/objects`, followed by the exact old LEAN_PATH in `build/environment.json`. Root can import `FormalHornRestriction`; no temporary module aliases are used. Source/objects/final successful run hashes: `SOURCE_FREEZE.json`. No Git or state changes were made.

This discharges the stated whole-horn restriction extension. Finite formal-face representative assembly and categorical Kan/fibration assembly are separate concurrent scopes; formal realization, homotopy equivalence, S2/globalization and Poincaré are not claimed here.
