# Refreeze merge recommendation

## Row 4 R2

Canonical freeze is `R4XStatements.lean` (D1 reuse and D2 one-way containment through selected seam collars).
- Port `actualSubTower_block_interior_smooth`, `refutation1_resolved` and `row4_of_remaining_leaves` from `R4AInhabit.lean:57,72,82`.
- Port `Graft.compressed_range_sub` and `Graft.upper_sub` from `R4AAssembly.lean:42,48`, expressed through R4X’s `ChildCollar.childMap`.
- Port `actualGraftOfCollars_agrees` from `R4AInhabit.lean:207` with the generalized constructor at line 184. Retain its actual spine and boundary proofs as local facts.
- R4X already has `ChildCollar.childMap_embedding`, `actualUpper_image` and `actualGraft_agrees`. The reverse inclusion stays in the actual-placement theorem.

## Retained geometry R4

Canonical freeze is `RGXStatements.lean`. Use `ActualStableStage.definingData` for existential presentations and keep `CertifiedOffLimitCompatibility` for the literal-certified reduction.
- Port `exists_actualSBDefiningData_with_retainedGeometryR4` from `RGAActualRetained.lean:68`, reusing RGX’s explicit witness.
- Port `RetainedGeometryR4.nonempty_regular` and `RetainedGeometryR4.regular_subset_intrinsic` from `RGASanity.lean:108,114`.
- Port `certOffChart_compat` from `RGACertifiedCompat.lean:97` with its stage-germ predicate outside the freeze. The review probe gives the converse.
- For R1 beta clients, port `r3ToR1_K_eq`, `r3ToR1_retained_eq`, `r3ToR1_positiveFrontier_eq`, `r3ToR1_closedAttaching_eq`, and `r3ToR1_openAttaching_eq` from `RGAAdapters.lean:126–139`, with the pullback adapter at line 78 as dependency.
- On that adapter port `beta_geometry_iff_interiorConditions_r3` and `beta_recognition_of_compact_core_r3` from `RGAConsumerExamples.lean:35,48`.
- Keep the full R2 consumer examples available as conditional references. The R2 intrinsic equality in their signatures leaves the D7 obstacle in place.
