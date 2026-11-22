# B2 R3b leaf status after continuation 7

The general open count was **5** before this run and is **5** after it. The compact product gives
independent non-vacuity tests. The exact R3b statements and their freeze digest are in
[source/B2CStatementsR3b.lean](source/B2CStatementsR3b.lean) and [STATEMENT_FREEZE_R3b.sha256](STATEMENT_FREEZE_R3b.sha256).

| Leaf | General status | Compiled theorem or remaining supplier |
| --- | --- | --- |
| B2S1 | Open in general. PROVED NON-VACUOUSLY on the compact product. | `product_b2s1R3b_witness`. `b2s1R3b_of_banded_seed_height` builds the smooth descending field and exact normal charts from `B2CBandedSeedHeightR3b`. |
| B2S2 | Open in general. PROVED NON-VACUOUSLY on the compact product, with a genuine adjacent inversion. | `product_b2s2R3b_holds`, `product_ordering_exercisedR3b`. `intrinsic_separation_of_chart_orbit_supplyR3b` reduces separated footprints to `B2CIntrinsicNoCoreOrbitSupplyR3b`. |
| B2S3 | Open in general. NON-VACUOUS 0/1 exercise on the compact product. | `exists_product_exercised_zero_oneR3b` removes exactly the two born points. `b2s3R3b_of_separated_supported_height` uses `B2CSeparatedZeroOneIsolationSupplyR3b`. |
| B2S4 | PROVED NON-VACUOUSLY. | `literal_b2s4`, exercised by `local_birth_b2s4_exercisedR3b`. |
| B2S5 | PROVED NON-VACUOUSLY. | `b2s5_holds`, exercised by `disk_and_ambient_b2s5_exercisedR3b`. |
| B2S6 | Open in general. | `b2s6R3b_of_ordered_banded_trade` takes exactly `B2COrderedBandedTradeSupplyR3b`. With ordering, `ordered_banded_trade_of_crossingR3b` derives that step from `B2CTradeCrossingSupplyR3b`. |
| B2S7 | PROVED NON-VACUOUSLY for admissible inputs. | `b2s7R3b_holds`. The accepted 2/3 exercise and the new 0/1 exercise both give genuine crossings and exact pair removal. |
| B2S8 | Open in general. NON-VACUOUS reflected 4/5 exercise on the compact product. | `b2s8R3b_of_reversed_low_supplies` takes exactly `B2CReversedLowSuppliesR3b`. `reverseInputR3b` is the literal reflected collar, and `b2s2R3b_reversed` transports the available ordering theorem. |

## Exact outstanding geometry

- **B2S1.** Construct the relative height with compact support, all its carrier critical points
  finite and nondegenerate in the middle band, and reference descent off the working compact set.
  If the reference is already a banded Morse height with marked physical ends,
  `bandedSeedHeight_of_reference_morseR3b` chooses the compact set where reference descent fails.
  `exists_product_banded_seed_height_with_critical_pointsR3b` supplies an actual two-critical
  height for the seed reconstruction.
- **B2S2.** Produce the intrinsic field perturbation that separates the two closed Morse cores in
  orbit space. The projection keeps its starting active band and preserves room membership.
  The proof then constructs open zones and separates their projected closed footprints.
  The A3 residue is `B2CPhysicalEndGermSupplyR3b`. It gives marked physical-end incidence
  and zero exterior normal speed near the active physical frontier. Product differentiation
  and the unit side fibers supply tangential regularity on the marked physical ends.
  `b2c_ambient_sigmaCompactR3b` combines charted local compactness and inherited second countability.
- **B2S3.** Produce the compactly supported 0/1 height isolation and aligned native strip on
  an ordered state after tie splitting. A frozen ambient `NativePair` forces a compact full
  ambient height band. `no_prepared_zero_one_supply_with_noncompact_exteriorR3b` gives
  the exact obstruction when every middle exterior band escapes all compact sets.
  `ExteriorModel.exterior_model_no_prepared_zero_oneR3b` realizes it. The carrier is the
  compact left component of the full cylinder on `Sphere4 ⊕ Euclidean4`. The exterior right
  slice is unbounded at every middle level. The left slab has the required `Pi1Data`, an ordered
  0/1 state and positive minimum count. A carrier-local cancellation strip would avoid this
  requirement. An ambient route needs a compact regular exterior working band from the named extension.
- **B2S6.** The missing producer realizes the framed attaching-loop move between the born 2
  and the selected original 1 on a supported active strip, keeping the born 3 and old indices.
  Existing literal birth, disk isotopy and cancellation are available as consumers.
- **B2S8.** Use the same low-index suppliers on `reverseInputR3b A`. Count preservation rules out
  reflected indices 4 and 5 on the final return, and the original support witness transfers.
  `exists_product_exercised_four_fiveR3b` exercises that reflection with positive counts at
  both high indices and an empty critical set after the supported move.

## Composition

`b2R3b_of_remaining_supplies` discharges B2S4, B2S5 and B2S7. The stronger reduction
`b2R3b_of_local_geometric_supplies` takes exactly the fields of `B2CLocalGeometricSuppliesR3b`.
The corrected-slab theorem `b2R3b_on_joint_layout_of_local_geometric_supplies` uses
`H2J.jointLayoutFrom J` and the owner's `JointMarkSupply J` for both Y and Q at every index.
Its hypotheses remain open on the canonical slabs.

The [continuation audit](isolation/build/B2CContinuation7AuditR3b-001.log) checked the frozen bytes and
342 proof roots. The [0/1 exercise receipt](isolation/build/B2CProductZeroOneExerciseR3b-001.json)
records its separate axiom check.
