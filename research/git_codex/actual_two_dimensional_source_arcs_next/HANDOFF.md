# CX-ACTUAL-TWO-DIMENSIONAL-SOURCE-ARCS handoff

Proof commit: `7f62f22f477de1b52043e755930bd527aa7e280b`.
Author and committer: Codex proof engineer. Scope: `research/git_codex/actual_two_dimensional_source_arcs_next/`. The proof commit contains exactly the 57 paths in HOST_COMMIT_FILES.txt; this handoff is a separate subsequent commit. Supplier sources were checked unchanged, and no supplier was rebuilt.

Import `TwoDimensionalSourceArcsMain`. Public API:
`Poincare4D.ActualTwoDimensionalSourceArcs.twoDimensionalSourceArcsTarget_holds`.
Frozen target SHA256: `09bacf9d4685aff6d6883406eb5849a1f7ffbc92d72590c748871572418e2da8`.

From finite injective endpoints on the actual source sphere, a retained point p outside them, the original injective normal disk σ with center p and its literal normal formula for the SAME ambient chart c and SAME dual map, the theorem actually produces smooth regular injective disjoint source arcs. It then produces a positive `a' : Radius r` with `a'.val ≤ a.val` and σ' whose pointwise formula is exactly σ composed with the closed-disk inclusion. The center and the formula `dual (σ' w) = c (0,w)` are preserved. The whole image of σ' is compact/closed and avoids every compact source arc. This does NOT assert avoidance of the unchanged larger original σ.

Tuple order:
`⟨γ,hsm,hreg,hinj,hzero,hone,hdisj,hpavoid,a',hle,σ',hrestrict,hσ',hcenter',hpatch',hcompact,hσcompact,hσclosed,hprotected,hclockConsumer⟩`.
`hclockConsumer b hclock` returns exact sourceArc equality, pairwise sourceArc disjointness, and avoidance of the WHOLE range σ'. It requires the true target membership and the SAME closed-axis clock.

Import `TwoDimensionalSourceArcsConsumer` for
`Poincare4D.ActualTwoDimensionalSourceArcs.protected_source_neighborhoods_of_same_clock`.
A fixed source homeomorphism H transports the geometry to the actual chosen source (e.g. original `cellBoundary3Sphere.symm`). The theorem retains `sourceArc b_i = H '' (γ_i '' Icc 0 1)` and constructs actual pairwise disjoint open neighborhoods P_i avoiding the whole `H '' A`. With `A = range σ'`, these supply the a355 source-family hypotheses and B's fixed-cleared source-control input directly.

All nine final modules passed official Lean 4.35 with zero warnings. Exact Target/Main/expanded-Raw definitional equality and byte-for-byte proposition matching pass. ALL18 / private0 / generated3; transitive standard-three axioms and unsafe/partial/axiom/implementedBy safety pass. The resident builds nonempty Unit endpoints on the actual sphere, a radius-one disk, and a genuine stereographic-product ambient partial chart, and applies this producer. Three failed diagnostic attempts remain recorded but are not acceptance evidence.

The existing producer `smooth_sphere_network` at `bc2efac516665fcafdade8b31a98cf18fc8fecfc` is reused once with a dummy pair containing p. No planar point-moving geometry or dimension-four arc theorem is recreated. Existing finite compact neighborhood separation is reused by the consumer.

Use this upstream before choosing TubeArcData, its actual gammaR, and source charts; do not replace an already fixed original arc/chart witness with the newly selected network. Original signed pairing/endpoint enumeration, the original normal-disk existence, common-cleared FamilyPosition and boundary agreement, the final retained-point hlast condition, embedded Whitney/DET, and the full theorem remain separate obligations. Independent semantic acceptance is pending.
