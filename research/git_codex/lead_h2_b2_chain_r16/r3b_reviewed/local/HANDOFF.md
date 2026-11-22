# B2 R3b carrier-local handoff

Open B2 leaves **5 → 5**. No frozen leaf closed in this run. B2S4, B2S5 and B2S7 remain proved non-vacuously. B2S1, B2S2, B2S3, B2S6 and B2S8 remain open in general.

## T1 — supported 0/1 cancellation

`HalfBirth.not_supported_zero_one_isolation` and `HalfBirth.not_prepared_zero_one_supply` refute the two precise producers on a compact admissible box with `Pi1Data`.
The tilt puts the minimum at positive physical depth and the saddle outside the cylinder across an unmarked physical end. The resulting ordered state has positive index-zero count and zero index-one count.
A count-preserving preparation cannot supply the saddle. `exists_signed_count_obstruction` also rules out a route of interior adjacent births and cancellations preserving the higher counts.
`unpaired_example_has_leaf_output` constructs the frozen output by returning to the reference state, so the counterexample targets the prescribed route.
The lead can exclude physical ends from `interior Z.carrier \ closure D.N` or allow a supported physical-end move. The incidence condition excludes this example without requiring an ambient compact band.
The roots use only the three permitted axioms. [Proof and witness](source/B2CUnpairedMinimum.lean) · [Official receipt](build/B2CUnpairedMinimum-001.json)

## T2 — ordered one-trade

`B2COrderedBandedTradeSupplyR3b` is open. The integrated `exists_originalMarkedStripContinuation` supplies the fixed newborn circle at a lower regular slice after the compact cleared `OriginalOldStrip` and `OriginalMarkedStripAdmission` have been supplied.
`Pi1Data` supplies homotopies in the carrier. The missing argument must turn them into a cleared strip and the smooth protected `DiskInput` in the selected four-dimensional slice required by B2S5.
The supported movie must take the newborn index-two attachment to exactly one transverse crossing with the chosen old index-one point, retain the newborn index-three point, and return an ordered state. The frozen B2S5 ambient isotopy has no such crossing conclusion.
`ordered_banded_trade_of_crossingR3b` does the count accounting from `B2CTradeCrossingSupplyR3b` and B2S2. Directly keeping the survivor in order would also suffice.

## T3 — reflected low-index supplies

`HalfBirth.reversed_unpaired_minimum_obstructs_low_supplies` gives an admissible reflected input with `Pi1Data` and a genuine index-five point, and refutes `B2CReversedLowSuppliesR3b` there.
The first conjunct becomes count-preserving preparation of a minimum after the second reflection, where no index-one point exists. The abstract B2S8 output remains open.
This is a non-vacuous obstruction. [Reflected witness](source/B2CReversedUnpairedMinimum.lean) · [Official receipt](build/B2CReversedUnpairedMinimum-001.json)

## T4 — seed and intrinsic ordering

`HalfBirth.exists_seed_without_interior_working_support` gives a non-vacuous seed on an admissible input for which `B2CBandedSeedHeightR3b` is empty.
The reference field stalls at an unmarked physical point. The old support cannot contain it, so `descent_off` demands strict descent at a zero vector.
`exists_banded_state_of_physical_seed_height` glues the field when the support may reach physical ends and only critical points must be physically interior. The general relative scalar Morse height in the middle band is open. `DifferentialGeometry.Morse.exists_relative_morse_perturbation_on_isCompact` handles compact physically interior patches. Its hypothesis `hKI` leaves untreated the active physical ends allowed by the frozen input.
For B2S2, the first open geometric step is `B2CIntrinsicNoCoreOrbitSupplyR3b`. The native Sard step `RelativeGradientFlow.exists_sard_z` already supplies the dimension argument for a landing map. `B2CIntrinsicFlowR3b.projection_smooth` supplies the smooth projection formula. What remains is the landing-height identity on the relevant regular carrier orbits and the carrier-local version of `exists_native_gradient_generalPosition`, which supplies the transverse perturbation and smaller disjoint cores in the ambient setting.
`B2CPhysicalEndGermSupplyR3b` remains a named layout input. `HalfBirth.admissible_does_not_mark_physical_end` witnesses why its incidence clause does not follow from the frozen admissibility.
[Seed witness](source/B2CSeedSupportAtPhysicalEnd.lean) · [Official receipt](build/B2CSeedSupportAtPhysicalEnd-001.json)

## Build evidence

Each source has a successful official receipt matching the current `environment/environment.json`. `PROGRESS.md` records build times. The two sources rebuilt after path normalization and the corrected 0/1 bound use their second receipts.

`B2CLocalAuditR3b` imported all 17 proof modules together and checked seven roots. Its official build passed. All 18 sources and objects match an exit-zero receipt under the current environment, and the R3b statement freeze hash verified. [Audit receipt](build/B2CLocalAuditR3b-001.json)
