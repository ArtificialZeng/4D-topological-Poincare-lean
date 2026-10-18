Round 5 frozen author PASS: the actual unmarked-product adapter is proved and consumed at the original endpoint.

The target remains the exact topological four-dimensional Poincare theorem for the original Hausdorff charted M with h : M ≃ₕ Sphere4. This round removes the additional end-matching requirement from round four. It does not prove smoothing, the deep proper product theorem, Casson standardness or DET. full_original_theorem_proved=false; submitted=false.

New proof sources (all within round5/):

- BoundaryEndAdapter.lean:53, capped_homeomorph_boundary. Every topological homeomorphism from the literal CappedCylinder U to P × unitInterval carries the union of the ACTUAL bottom and top ranges exactly onto the union of the two product faces. Only the existing topological charted-space assumption is used; the homeomorphism is not assumed differentiable.
- BoundaryEndAdapter.lean:81, capped_homeomorph_end_permutation. When P and U are connected, the two exact end-image range equations hold in one order or the other. These are equality statements onto ENTIRE faces.
- BoundaryEndAdapter.lean:146, endRespectingProduct_of_unmarked. The ordinary homeomorphism yields round four's EndRespectingProduct U, composing with id × unitInterval.symmHomeomorph when the two faces were interchanged.
- ActualBareProductConsumer.lean:22, poincare_of_actual_smoothing_and_bare_proper_product. This single original endpoint obtains U and W from the SAME exists_actual_W_package h p, supplies all already-proved geometric hypotheses to the bare proper-product function, applies the new adapter, restricts the top range to obtain U ≃ₜ P, composes with the actual U ≃ₜ Euclidean4, and applies the canonical compactification endpoint to get Nonempty (M ≃ₜ Sphere4).

Boundary proof details:

The private boundary_iff_homeomorph composes a target chart with the arbitrary homeomorphism. Both are OpenPartialHomeomorphs into the SAME ModelProd Euclidean4 (EuclideanHalfSpace 1), so the reference isBoundaryPoint_iff_any_chart theorem identifies their boundary predicates. The product ambient space carries a product norm, so the real-inner-product convenience wrapper is not directly applicable. The private proof derives a LOCAL HasInvarianceOfDomain instance for any finite-dimensional real normed ambient space using the reference invariance_of_domain_isOpen_image_of_finrank_eq. The latter transfers to Euclidean space through a continuous linear equivalence. No additional topological invariance or local-homology input is assumed. The existing CappedBoundary.boundary_eq_ends and native boundary_of_boundaryless_left/boundary_Icc compute the two boundary unions exactly.

The private preconnected_closed_pair applies the native isPreconnected_closed_iff theorem to the two disjoint closed product faces. The images of the actual bottom and top are preconnected as continuous images of P and U. Therefore each image lies in one face. Exact boundary surjectivity plus nonemptiness of both faces rules out sending both source images to the same face. If they occupy opposite faces, boundary surjectivity supplies the reverse inclusions, hence the full range equations. This avoids the invalid inference from connectedness alone to surjectivity onto a face. No connected-component API or extra generic topology module is introduced.

The endpoint derives ConnectedSpace P from canonical original-puncture contractibility and ConnectedSpace U from the already-constructed U ≃ₜ Euclidean4. These are conclusions on the actual original spaces, not fields or hypotheses added to the original problem. It selects a ChartedSpace Euclidean4 P on the UNCHANGED puncture topology from the explicit smoothing argument, inherits the induced smooth structures on U and W, and supplies the native exact boundary, disjointness, empty side, dimension-five, second-countability, SCI, simple connectivity, and BOTH whole-cylinder proper end equivalences just as in round four.

The product output argument now has only the unmarked form:

  Nonempty (CappedCylinder (U : Set P) ≃ₜ P × unitInterval)

There is no end-matching premise and no unproved adapter function argument. The sole open function inputs of the original endpoint are (1) compatible smoothing existence on the same P topology, and (2) the bare proper five-dimensional h-cobordism product theorem specialized to this actual capped construction. Its structural premises are all supplied from the actual W package and conditional induced smooth atlases.

Source scope:

research/sources/freedman1982.txt lines 399–402 (printed p.365) give the short unmarked Theorem 10.3 statement. Lines 3271–3276 (printed p.435) include the side-boundary product extension clause. Here the native side boundary is empty, so that clause introduces no extra datum. Corollary 1.2, printed p.366, constructs the same capped cobordism after smoothing. This round mathematically proves the previously missing implication from the unmarked total-space product output to the needed setwise end matching. It does not formalize the deep theorem or its handle/Casson proof (printed pp.440–451).

Verification and provenance:

- Reproduce from the worker directory with python3 round5/verify.py. The official tool is toolchains/lean-4.35.0-darwin_aarch64/bin/lean; pinned Mathlib and differential-geometry caches are retained.
- Author fresh2/all4 PASS: both COMPLETE new sources compiled, zero diagnostic bytes and zero warnings. AxiomAudit.lean queried every one of the four public declarations; each depends only on propext, Classical.choice, Quot.sound.
- evidence/verification.json records exact compilation commands and successful results. evidence/AxiomAudit.log contains all four axiom queries. source-freeze.json records both source SHA256 hashes. evidence/new-object-provenance.json links each new object hash to its source, compile command, source log, tool and axiom-audit log.
- No old source was recompiled and no full transitive rebuild occurred. The gate reused 6,021 selected old objects while traversing 6,023 header sources for provenance. evidence/old-cache-reuse.json records every selected source/object path and hash. There are 20 independently reviewed research objects plus the TWO frozen round-four AUTHOR objects. All other reuse is pinned library/canonical/reference/toolchain cache reuse.
- Round-four reuse is explicitly temporary AUTHOR provenance: its fresh2/all6 verification record is PASS and its source hashes match its frozen sources. Its independent review was pending at task issuance; this round does not claim that review has passed. The two reused author modules are ActualWPackage and ActualProductConsumer. evidence/reviewed-prerequisite-provenance.json separates these from the 20 independently reviewed objects and records the old review controls.
- All selected cache hashes and all source/config/control hashes were unchanged across the gate. The 158 preceding proof/evidence/output files in frozen-earlier-artifacts.json were unchanged. Old rounds remain frozen.

Frozen sources:

  BoundaryEndAdapter.lean
  95e7dfd586153cffbb0b0b3457d17e06b764e811a883faee6d02f22f95e86c67

  ActualBareProductConsumer.lean
  fb81b242d5f5e1a62d884d11f283b3883583d7a7c8254b10036f9d0ed4f23e75

Integration checkpoint: import ActualBareProductConsumer and use Poincare4D.ActualProductConsumer.poincare_of_actual_smoothing_and_bare_proper_product. Root need no longer supply the round-four EndRespectingProduct output. The precise next deep inputs are compatible smoothing of the actual contractible puncture and the bare proper 5D product theorem. Casson standardness and DET remain unproved along that deep route. Independent review of these two new sources is for root to coordinate. No child agents, extra terminals, background workers, configuration changes, commits or publication were used. All compilation has finished; this run stops for synchronization.
