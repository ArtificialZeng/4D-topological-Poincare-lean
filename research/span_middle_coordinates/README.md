# Actual middle coordinates of a double mapping cylinder

`SpanMiddleCoordinates.lean` proves that the actual intersection of the height stars is homeomorphic to `A × MiddleTime`, where `MiddleTime` is the subtype of the unit interval with real coordinate strictly between 1/3 and 2/3. Neither attaching map is assumed injective.

The proof first embeds the product into the complement of the zero-time attaching trace of the inner mapping cylinder, using the complete off-trace quotient calculation. It then embeds this region into the low-height part and through the outer quotient, avoiding its time-one trace. Two literal quotient inductions prove that the image is exactly the intersection. The resulting homeomorphism has the actual product-point formula and preserves cylinder height. Convexity of the real interval proves path connectivity of MiddleTime, and hence of the actual overlap when A is path connected.

Author verification: `evidence/verification.json`, PASS on Lean 4.35.0; fresh compilation of both raw dependencies and the complete source, 24 public declaration axiom queries, only propext/Classical.choice/Quot.sound, no diagnostics, 4,101 source headers and 4,139 source/config/provenance hashes unchanged. Source SHA256: `80b10a478e5b1e661c504ae1600b3e0d503c20d5b584f6945ed28aaa041b2727`.

The initial gate correctly compiled all sources and all queries but rejected its own stale run-count metadata; its evidence is preserved in `evidence_initial_gate_count_error`. The corrected gate was run afresh. The proof source was unchanged.

Independent semantic and fresh-compilation review passed: `../span_middle_coordinates_peer_review/REPORT.md`, with fresh base2 + source1 and all24 queries. This is a geometric input to the actual finite-family fundamental-group gluing proof; it is not a proof of the original 4D topological Poincare endpoint.
