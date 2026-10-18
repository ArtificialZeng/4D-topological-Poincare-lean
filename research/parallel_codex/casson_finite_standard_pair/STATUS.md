# Actual finite pair: direct compilation, acceptance pending

Official Lean 4.35.0 complete-source compilations, exit 0 and empty diagnostics:

- `FinitePairFromSphere.lean`: actual original finite filling plus a precisely stated sphere-normalization input implies the full setwise standard attaching pair.
- `ActualFiniteStandardPair.lean`: discharges that input using the actual whole-torus producer; only the original `sign : Fin 1 → Bool` remains.
- `StandardNormalComparison.lean`: the explicit marked-ball inverse normal coordinate is an actual homeomorphism from the complete radius-sqrt(1/2) closed disk onto the unit closed disk, including the rim. Formula `w / height(w)` is proved, with continuity, injectivity and surjectivity.
- `ActualFiniteMarkedPair.lean`: the actual same original `Filled sign` admits a homeomorphism to the bidisk with original radii, sending every `correctedInclusion sign p` to `(p.1,p.2)` with the first component included in its closed disk. The only input is `sign : Fin 1 → Bool`; all normal rim and longitude parameters are included. Full direct compile exit 0, empty diagnostics.

These are direct builds, not yet a completed fresh all-public author gate or independent acceptance. The four proof sources are now frozen and the fresh author gate is running. The environment has been updated to the complete author-verified torus overlay, excluding its development objects. The entire torus producer has author fresh9/all41 PASS; its independent gate is running in the assigned CLI at `casson_torus_pair_peer_review/`. Dependency acceptance remains explicit until that review completes. No original theorem or arbitrary Casson theorem is claimed.

The parallel `casson_general_consumer` worker owns finite-family adjunction/consumer work and the exact raw-versus-corrected obligations. Root has completed the pointwise marking construction by composing the genuine normal disk homeomorphism with radius scaling and the actual sphere extension. Existing raw-model CandidateFiniteCancellation is not automatically proved by the CorrectedNext result.

The user explicitly requested known-theorem Lean formalization rather than open-problem research workflows. Allocation follows published statements, Lean interfaces, implementation and kernel acceptance. Intermediate specification checks do not challenge the established original topological theorem.
