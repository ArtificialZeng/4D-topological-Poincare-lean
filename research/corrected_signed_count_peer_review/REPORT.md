# Independent review: actual corrected finite signed count

**FINAL PASS.** The entire final source, including the combined terminal theorem, was read against the actual intersection parametrization and coordinate-germ definitions. No author source was edited. Final SHA-256: `8dab9f582c367ad7c014f16ee365cdeeb010f84cc4afc4338294c866db467327`.

The parameter convention is consistent throughout: the first boolean selects old crossing versus new outside zero, and the second boolean selects the corresponding actual source point. `pointFrame` uses the same convention as `CorrectedPlumbingPushOff.intersectionPoint`. Its outside derivatives are the actual cutoff graph derivatives transferred through the proved polynomial germ. Its crossing derivatives are those of the actual affine source expressions on whole source-hole charts. The original core occupies the second derivative factor in both cases.

Every frame is proved bijective when the normal parameter is nonzero. The outside determinant has sign opposite to the plumbing sign, independently of the phase of the complex parameter, because its positive magnitude is `norm(w)^2/9`. Each of the two original crossings retains the plumbing sign. The four resulting signs are computed from these genuine derivatives; they are not assigned to the geometric points as desired values.

The finite set is literally the image of the proved injective four-point map. Membership is identified with the complete intersection of the two actual image ranges. `pointSign` uses an inverse function only on that injective image; the left-inverse theorem makes the used parameter unique. The finite-image sum therefore counts each actual intersection point once. The zero sum is not a cancellation on an unrelated parameter space with unidentified or duplicated image points.

The transition lemmas preserve this finite sign calculation under all previously proved positive physical chart-transition linear parts. They concern those concrete affine coordinate changes; they do not assert invariance under changing the surfaces, boundary values, or an arbitrary ambient chart outside the proved physical atlas.

`four_intersections_with_zero_count_and_boundary` combines the actual four-point cardinality, nondegenerate ordered frames, the signed sum zero, and the exact boundary equation for the same constructed corrected map. The boundary equation is transported from the whole product-twist parameter identity, rather than inferred from its winding alone.

The final count-change equality is for this specific explicit correction and its actual positive-reference boundary normal loop. The raw expression is the sum of the two specified constant-normal crossing frame signs, whose actual two-point interpretation applies for the nonzero parameter used in the theorem. The displayed equality is then the calculation `0 - 2*epsilon = -2*epsilon`, together with the independently proved actual boundary winding. It is **not** a general index/invariance theorem, a definition or identification of a preferred longitude, a parent Kirby framing comparison, or a zero-framed Casson-handle standardness result. None of those missing conclusions is assumed.

Independent official Lean 4.35.0 gate:

- All 13 frozen raw dependencies were freshly compiled in manifest order into this review's independent objects; the reviewed whole source was compiled next. All 14 complete source logs are empty.
- All 19 public declarations passed axiom queries. Only `propext`, `Classical.choice`, and `Quot.sound` occurred.
- All 5003 actual import-header sources and 5042 tracked source/configuration/provenance hashes remained unchanged. Frozen source/dependency hashes match; forbidden tokens and unresolved imports are zero.
- Reviewer-authored zero lemmas were rebuilt only as dependencies, not newly self-peer certified. Their independent review remains the separate `normal_section_zeros_peer_review` batch. The actual-germ batch likewise has its separate independent review by `supported_avoidance`.

Machine evidence: `evidence/verification.json`, `evidence/AxiomAudit.lean`, all complete source logs, fresh-object hashes, and before/after source manifests.
