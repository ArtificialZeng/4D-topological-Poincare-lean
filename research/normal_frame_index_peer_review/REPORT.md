# Independent review: frame sign and normal derivative index

**FINAL PASS.** Both public proof bodies in the frozen source were read; no author source was edited. Source SHA-256: `199f38709b13d1acc18a7934f2dc07c175902b79d48b1fc589130a7a57a79b4b`.

The first lemma identifies the previously used integer determinant-sign function with the actual native `SignType.sign` coerced to integers. The proof checks all sign branches, including zero; it does not add a nondegeneracy condition or change either definition.

The second lemma combines this identity with the already proved determinant of the ordered graph/core frame. Thus the frame's sign is exactly the sign of the actual supplied real normal-derivative map. The graph-source factor remains first and the core-source factor second. When this is used for a physical normal field, its identification with the actual chart germ is a separate geometric fact, supplied by the general push-off-germ module; it is not assumed or proved by this small algebraic compatibility module.

This is not a planar boundary-degree theorem, a global relative intersection invariant, a preferred-framing identification, or a new arbitrary-manifold orientation structure.

Independent official Lean 4.35.0 gate: complete source freshly compiled into independent review objects with empty diagnostics; both public declarations passed axiom queries using only `propext`, `Classical.choice`, and `Quot.sound`. All 4956 actual import-header sources and 4995 tracked source/configuration/provenance hashes remained unchanged. Frozen hashes match, forbidden tokens and unresolved imports are both zero. Machine evidence: `evidence/verification.json`, complete query source/logs and before/after source manifests.
