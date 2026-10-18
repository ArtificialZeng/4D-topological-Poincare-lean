# Actual joined-ball ambient boundary — author verification

FINAL author PASS; independent peer review and canonical integration pending. Baseline463 is unchanged by this raw batch.

DumbbellBoundary.lean proves actual sphereBall interior membership iff its closed-ball parameter lies in the Euclidean open ball. It compares this same embedding with footBall using the reference invariance-of-domain theorem in both directions. The comparison foot is the existing complete ambient chart restriction, so no desired interior equivalence is an assumption. The S3 chart model is 𝓡 3; Brouwer and HasInvarianceOfDomain are inferred from proved reference instances. The actual ambient frontier is then exactly the image of the source S2 by closedness and the closed-ball norm inequality. sphereBoundary is the original complete boundary parameterization, a closed embedding, and boundaryHomeomorph maps S2 onto this actual ambient frontier with its same pointwise marking.

DumbbellBoundaryPieces.lean reads the same ball boundary on the literal long cylinder and then on all original tube and foot parameters. It proves for every original tube time (including 0 and1) that frontier membership is exactly norm(w)=δ and interior membership exactly norm(w)<δ. It also proves the complete co-core boundary criterion in the already proved marked normalization. No transverse component is suppressed and no endpoint disk or corner circle is dropped.

Scope: these are ambient interior/frontier identities and full parameter criteria. They do not imply local flatness, an exterior collar, a complementary ball, a standard ambient Kirby pair or zero framing. The original 4D theorem remains incomplete and unsubmitted.

The final sources are frozen in source-freeze.json. verify.py recursively follows actual import headers and hashes all reached sources plus configuration; each source is compiled afresh into a new own object, in dependency order, without developer objects. All public theorem/def declarations are queried transitively; the private comparison helper is compiled with the whole source and lies in queried downstream dependencies.

Evidence: official Lean4.35.0, 2 whole sources, zero diagnostics, 13 public queries (9+4), only propext/Classical.choice/Quot.sound, no forbidden tokens or unresolved imports; 5728 actual header sources and5764 tracked hashes unchanged. See evidence/verification.json and whole-source/all-public logs. Proof sources are now frozen pending independent review.
