# Actual puncture smoothing: assembled-semantic milestone review

Status: **direct semantic prerequisites checked; final unconditional endpoint and fresh axiom audit pending**. This is not yet a PASS for an assembled unconditional theorem.

Reviewer: Codex subagent `actual_boundary_rlp`. I authored several direct dependencies (local model comparison/transport, initial representative rebasing, finite shell extension, carrier-interior globalization and local-homeomorphism endgame). This inspection can challenge root's new assembly and check its precise premises, but is not a fully independent audit of my own dependencies or human mathematical approval.

## Exact candidate target and fixed sources

The intended endpoint, for `{M : Type}`, its original `[TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]`, a genuine `h : M ≃ₕ Sphere4`, and `p : M`, is existence of `atlas : ChartedSpace Euclidean4 ({p}ᶜ : Set M)` for which `IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M)` holds. The underlying subtype topology must remain fixed. The candidate chain currently has universe-zero M; no all-universe generalization is inferred.

Reviewed commits:

- Global formal seed: `9849c4aba33022e1a625456d0eb9377e0792b250`.
- Actual infinite annular stages: `5006f4bfefdc4362b12aebb14532b88be49b72c2`.
- Original puncture instantiation: `71f3944464bd5a2b95e690cb17c0cf013abba1f0`.
- DS060 grouping consumer: `3177b092817e0a6fa5d30f3ed3cf3646d37eb521`.
- Shifted grouped-cover consumer: `53d05b28a81b1d9bec4049d62d41b3f30147dbb5`.
- At initial read DS061 was only `22b8b0154059b61ad0e560d707826c9fc8dc8514`: three single-step ledger identities. Its EnumerationCheckpoint and PrefixPlacementCheckpoint were definitions, not yet proved endpoints. They are not counted as discharged in this report.

This bounded audit follows the necessary direct consumers and definitions. It does not recompile existing dependencies or census the repository.

## 1. Original puncture, topology and formal seed

`ActualMilnorConsumer.actualPunctureTangent_isTrivial` installs `ContractibleSpace ({p}ᶜ : Set M)`, using `contractibleSpace_compl_singleton_of_homotopyEquiv_sphere4 h p`. It does not install `ContractibleSpace M`. `BasicTopology` uses manifold homology for compactness; it does not assert arbitrary homotopy equivalence preserves compactness. The puncture-contractibility producer retains the actual chart-disk core and puncture, not a substitute Euclidean model.

`TangentMicrobundle.lean` defines the total space as the actual `M × M`, section `(x,x)`, and first projection. Its local coordinates are `(x,y) ↦ (x,e y - e x)`. `GermEquiv` is an actual open partial homeomorphism on a neighborhood of the entire section, preserving section and projection. `IsTrivial` means existence of that germ equivalence with the product microbundle; it is not a renamed smoothing or immersion proposition.

`MicrobundleHomotopy.isTrivial_of_contractibleSpace` uses the constructed whole-interval microbundle lift, with Hausdorff/paracompact/contractible hypotheses. In `GlobalIntervalLift` the locally trivial cylinders, subordinate functions, and locally finite composition are produced from the microbundle data. The final lift has no lift-existence hypothesis. This review reads this direct endpoint and its producer; it does not re-audit every earlier interval-lift proof.

`FormalImmersionSeed` composes that genuine tangent-germ trivialization with `(b,v) ↦ (f b,f b+v)`. The formal representative has an open source containing the whole section, continuity, projection equality and fibrewise injectivity. It is not required to be regular on the base, and a constant prescribed base map is permitted. `ActualGlobalFormalSeed.ofOriginalBundleMap` adds a parameter by actual pullback/rebase: its application equals the original F on the same physical pair; its source is precisely the inverse image of F.source. The whole spatial domain is univ, but the tangent source remains a genuine neighborhood, not all of the total space by fiat.

`actual_puncture_metrizable` and later `metri[z]ableSpaceMetric` select a compatible metric for the given topology. The puncture charted-space instance is the existing Opens instance for the original open subtype. There is no replaced/coarser/discrete topology.

## 2. Finite geometry uses genuine low-index handles

`FiniteOrderedCellComparison.original_low_index_step` derives `k = s.card - 1 ≤ 3` from nonempty selected faces and `s.card ≤ 4`, then calls `derived_low_index_union_relative_comparison`. That theorem explicitly splits k=0,1,2,3 and uses the corresponding actual whole-attaching model comparisons, transported through the actual model-to-derived-cell chart and the original manifold chart. No `p+3≤4` antecedent appears in this consumer.

The PL complex lives only in Euclidean chart coordinates. The original M has a topological atlas, not a global PL structure. `BufferedFiniteManifoldComparison` produces its R/S/L/order from DS055 using the actual compact buffer and the common representative neighborhood V. The initial carrier is `D ∪ image(L-cells)`, contained in V. It is not silently identified with D. The representatives are re-carried inside V without changing their domains/base/maps; after extension the retained original neighborhood still contains D.

The precise prefix ends at faces of at most four vertices. Faces with five vertices are not claimed covered by it. They are handled separately by the actual top-cell closed shells of radius 1/4, supplied by the original single-shell and finite-shell producers. `ExactPerforatedGeometry` gives the actual full finite carrier minus the same open holes and coverage of the requested compact piece outside the same closed holes. The chosen whole-cell charts are retained.

The scalar normalization in `OriginalHoleFamily` is exactly `χ(c_s((1/4) • x))`. Radius-one and radius-two images equal the original radius-1/4 and radius-1/2 images. It does not reselect geometric holes while making them more convenient.

## 3. Actual stage construction and whole-old agreement

`RecurrenceState` stores actual finite charts/radii, a closed carrier, real regular and formal-interval representatives, and both original endpoint germ equations. Its shell/source/separation properties are real geometric fields constructed by the finite extension, not a desired global realization input.

`exists_batch_step` calls the proved annular representative producer. `BatchStep.result` literally retains old charts/radii on `Sum.inl` and adds original new charts with radius 1/4 on `Sum.inr`. The recorded g/d and full finite history are retained. Calling the DS058 discarded-collar inclusion a second time uses only the same deterministic remainder; it does not replace the DS059-produced batch.

`exists_next_exhaustion_stage` produces an actual finite list of compact chart pieces covering K(n+2) and runs the finite construction over every one. Previous coverage is retained through monotonicity of carriers and old-hole inclusion. `constructedStages` is Nat.rec with classical choice of this already-proved successor. There is no successor-existence or infinite-sequence-existence premise. The initial state has genuinely empty spatial germs and Fin 0 holes; two empty sets are prepended to the exhaustion so K(1)=empty, establishing initial coverage without an assumption.

`WholeOldRepresentativeAgreement` gives literal evaluation equality on a common open neighborhood of the full old carrier, and formal-map equality on an open neighborhood of its entire I-parameter section. It retains all t∈I, not just endpoints. Consequently the restricted regular families agree on every old carrier interior. `InteriorCarrierRegularGluing` glues these actual maps on Ω=union interior(D_n), using the existing open-cover regular-family gluer. No extra common-neighborhood-stationarity assertion is needed or assumed. This alone does not globalize the formal homotopies; the intended existence-only smoothing endpoint does not claim that stronger result.

## 4. Exact infinite-hole interface still to inspect at final assembly

DS060's input `GroupedOriginalBatches.Placement` requires each original batch buffer to avoid K(n) and every lexicographically earlier doubled closed hole. From this it really proves global pairwise separation. Global local finiteness follows from avoidance of K(n) and finiteness of each layer's batches/faces, not from countability alone.

The remaining bridge must enumerate the literal stored finite histories and establish both Placement and the exact identity

    stateClosed(s(n+1)) = union_{m < n+1} union_j batch(m,j).closedHoles.

Single-step identities alone do not prove that bridge. No positive verdict for the final unconditional theorem is made until it is compiled and consumed. The final audit must check the same original charts/radii and that no Placement/ledger/stage hypothesis remains.

`shifted_grouped_closed_cover` is correctly indexed: state n+1 covers K(n+2) outside its open holes, hence K(n+1) outside its closed holes. The grouped prefix includes layers through n. No boundary point is incorrectly discarded in passing from open-hole to closed-hole coverage.

The finite closed-hole prefix lets every point outside all global holes acquire an actual open neighborhood contained in some D_n. It does not assert the complement of an arbitrary union of closed holes is open. `OriginalPunctureWholeHoles` then supplies a genuine open-embedding isotopy omitting the same whole closed holes; it does not merely move their centers. Conjugation retains the original holes. The endpoint map therefore corestricts to Ω and pulling back the glued regular family is valid.

## 5. Endgame is the required smooth structure, not a renamed certificate

`RegularFamily` means the actual total map `(a,x) ↦ (a,F(a,x))` is a local homeomorphism. `isLocalHomeomorph_eval_slice` uses the proved actual base-change theorem to PUnit and its product homeomorphisms, yielding a genuine local homeomorphism of the original puncture into Euclidean4.

`ActualPunctureOpenImmersionInput` is existence-only: the resulting g need not equal the prescribed formal base f. The consumer may ignore that base once it has actually constructed g from the original seed/stages. It must not be reported as realization of every formal class or the full parametric immersion h-principle. `LocalHomeomorphSmoothing.exists_euclidean_smooth_structure` pulls back the Euclidean smooth atlas on the fixed source topology. This is the intended existence of a smooth atlas, without asserting compatibility with the original merely topological atlas.

The smooth puncture is not Euclidean recognition. It does not close Casson standardness, DET, the proper five-dimensional product theorem, or the original topological Poincare theorem.

## Literature correspondence

The actual microbundle endpoint names Milnor, *Microbundles I*, Theorem 3.1 and Corollary 3.2, with the whole interval lift corresponding to Lemma 6.9. The original tangent microbundle and germ definitions match the neighborhood-of-section formulation; no Kister-Mazur or smoothing theorem is smuggled into the meaning of triviality.

The locally stored Lashof Aarhus text `research/parallel_codex/open_smoothing_source/sources/lashof_aarhus1970_pp282_355.txt`, printed pp.305–309, describes small original Euclidean neighborhoods, ordered handles below top dimension, omission of small top-handle disks, full relative homotopy comparison, and a simultaneous locally finite push-off. Its printed p.306 commuting-fibration lemma retains the whole prior homotopy. These are the consumer-level steps checked above. The present puncture specialization uses the already-proved original puncture whole-hole push-off rather than claiming the general relative end construction is proved here.

## Verification status

No new Lean audit has yet been run in this review scope. Existing author receipts are reused; final endpoint compile/axioms will be inspected once root supplies the completed module and its exact dependency environment. Human semantic approval remains false.
