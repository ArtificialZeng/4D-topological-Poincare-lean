# LEAD-R16-H2-B2 continuation 6

The active handoff is [r3b_reviewed/HANDOFF.md](r3b_reviewed/HANDOFF.md).
It records the standalone freeze, full product cancellation, nonempty
protected-side witness, and exact zero/one and intrinsic-ordering residuals.

---

# LEAD-R16-H2-B2 continuation 5 handoff

## T1 and T2

[B2CStatementsR3b](active_window/source/B2CStatementsR3b.lean) and its
[freeze](active_window/STATEMENT_FREEZE_R3b.sha256) compile with official
exit 0. The scope `active_window/proof` imports the statement objects by
absolute path. It uses the accepted R3 closed-collar and state definitions.
The exact change and review checks are in [CHANGES_R3b.md](CHANGES_R3b.md)
and [REFREEZE_NOTE_R3b.md](REFREEZE_NOTE_R3b.md).

`b2s7R3b_holds` in
[B2CClearanceR3b](active_window/proof/source/B2CClearanceR3b.lean) has the
frozen general type. It derives crossing, swept-defect and survivor
clearance, and proves the cutoff room germ by transport in the same
active strip.

The compact product has a real birth with exactly two critical points,
indices 2 and 3. `exists_product_active_native_pairR3b` checks the active
strip premise. The [cubic strip](active_window/proof/source/B2CProductCubicStripR3b.lean)
preserves the signs of the five coordinate components after normal-chart
gluing and height-rate normalization. The resulting
[connecting orbit](active_window/proof/source/B2CProductAxisLimitsR3b.lean)
lies in the tube and tends to both actual endpoints.
[Uniqueness](active_window/proof/source/B2CProductConnectingUniquenessR3b.lean)
controls a second candidate by the cubic box boundary and the expanding
and contracting coordinate signs. The
[native tangent split](active_window/proof/source/B2CProductMidlevelTangentR3b.lean)
computes the kernel at the actual midpoint.

The open product input is the two same-level sections and their
signed orbit limits, exactly `B2CProductCrossingSectionsR3b G`.
[The exercise adapter](active_window/proof/source/B2CProductCrossingSectionsR3b.lean)
packages `OneCrossing` from these sections and applies `b2s7R3b_holds`,
giving the empty critical set on the same compact product. The active
strip and unique connection have inhabitants. Full crossing
non-vacuity remains uncertified. The
[middle-level graph germs](active_window/proof/source/B2CBirthMiddleGraphsR3b.lean)
solve the exact cubic level equation on the two signed planes. The
remaining work is to turn these germs into the required native
parametrizations and prove both sheet limits by confinement and descent.

## T3

`product_b2s2R3b_holds` is exercised by genuine product inversions.
[Ambient ordering](active_window/proof/source/B2COrderingAmbientR3b.lean)
uses `ChartedSpace.locallyCompactSpace` and
`sigmaCompactSpace_of_locallyCompact_secondCountable`, with the
second-countable topology of the subtype of `P × unitInterval`.
The generic formal inputs still need `SecondCountableTopology P`
or an equivalent ambient countability argument.

[Exterior obstruction](active_window/proof/source/B2CExteriorReferenceR3b.lean)
preserves the admissibility data and all reference germs on any admissible
carrier while installing a middle-height critical germ at a given outside
point. Thus the reference regular-end condition cannot be recovered from
those collar fields in the presence of an exterior point. The separate
[A3 adapter](active_window/proof/a3/source/B2CA3OrderingR3b.lean) checks
`B2CA3OrderingExtensionR3b B hLower hUpper` against the actual
`A3ProtectedBands.admissibleR3` from `lead_h2_e1_a1_r16/a3_marked`.
The producer for that ambient extension remains open. The intrinsic
route would supply `B2CActivePairWindowSupply A` on the actual chunk.

## T4

[Zero-one iteration](active_window/proof/source/B2CZeroOneIterationR3b.lean)
reduces `B2S3R3b` to `B2CZeroOneCrossingSupplyR3b A`. After the geometric
selection it applies active cancellation, preserves every surviving index
and height, and iterates on the index-zero count. The actual producer must
select an active 0/1 crossing from an ordered state with a minimum, using
the same-chunk `Pi1Data`.

## Verification

[Final B2CAuditR3b](active_window/proof/a3/build/B2CAuditR3b-002.log)
has official exit 0 and checks 472 roots and 70,989 transitive declarations.
Its only axioms are `propext`, `Classical.choice` and `Quot.sound`.
All 35 R3b modules have latest official exit 0. The 38 receipts have
source-identical successful prior probes and matching snapshot, log and
environment hashes. Final sources and object hashes were checked.

The lead needs the two product sheet-limit proofs for the full cancellation
exercise. For general ordering, the open choices are the named exterior
A3 extension and a strip constructed intrinsically on the chunk.

---

# LEAD-R16-H2-B2 continuation 4 handoff

The corrected R3 scope is [collar_band](collar_band). Its
[statements](collar_band/source/B2CStatementsR3.lean) and
[freeze digest](collar_band/STATEMENT_FREEZE_R3.sha256) are independent of the
continuation 3 freeze. The [review note](REFREEZE_NOTE_R3.md) maps the exact
new clauses to the H2 design and records the open A3 producer.

**R1.** Corrected input carries the closed low, high and side fibers and
frontier incidence. State outputs carry the same critical-value band. The
strict closed window margins are used at both ends of a finite sweep.
`b2R3_of_leaves` compiled. Local B2S4 and B2S5 are unchanged.

**R2.** [Band flow](collar_band/source/B2CBandFlowR3.lean) proves room
invariance for signed active trajectories. [Cancellation](collar_band/source/B2CCancellationBandR3.lean)
proves the three R2 premises. [Cutoff germs](collar_band/source/B2CBandCutoffGermR3.lean)
propagates the protected side-slice germ, and [state orbit avoidance](collar_band/source/B2CStateOrbitBandR3.lean)
checks the positive flow argument independently. [Active-band alignment](collar_band/source/B2CActiveStripBandR3.lean)
also yields these room invariance and [cancellation](collar_band/source/B2CActiveCancellationR3.lean)
conclusions with equality only in the closed working band.

**R3.** [Product geometry](collar_band/source/B2CProductBandGeometry.lean)
gives actual admissibility and a seed on a compact product with empty marked side. The [old two-band example](collar_band/source/B2CProtectedBandCorrectedR3.lean)
has empty corrected admissibility. [Actual product counterexamples](collar_band/source/B2CProductBandCounterexamplesR3.lean)
supply a low critical value, a banded adjacent inversion, and a refutation of
the literal cutoff supply on the latter. The [physical-mark obstruction](collar_band/source/B2CStripBoundaryObstructionR3.lean)
proves why the complete native strip cannot agree with the state on a
relatively open horizontal physical mark. It additionally checks the below-lip
path obstruction in the review. The reviewed numerical heights are excluded
at δ = 1/4. The cross-band path would meet the old fixed region by
`old_cross_band_path_hits_protectedR3`. The review's asserted existence of
such a connecting orbit was not used and remains unverified. The older global `OriginalMorseData`
restriction fails independently in [B2COriginalOrderingObstructionR3](source/B2COriginalOrderingObstructionR3.lean).

**R4.** `b2s7R3_holds` compiles with the exact corrected signature and keeps
the surviving critical heights. That signature has empty strip data on
the product example. An actual H2 crossing producer is open.
`product_b2s2R3_holds` is unconditional for the actual compact four-sphere
product collar. General ordering is reduced by
[b2s2R3_of_reference_regular_ends_band](collar_band/source/B2CReferenceRegularEndsR3.lean)
to `B2CReferenceRegularEndsBand A` and `SigmaCompactSpace (W U)`. The former
asks for a compact reference middle band, exterior regularity, marked
carrier points at the physical ends, regular end restrictions in the
working band, and reference-field tangency near the active collar at those
ends. The [compact product witness](collar_band/source/B2CProductAmbientPairR3.lean)
exercises both this condition and a normalized native strip on an actual
admissible inversion. The theorem selects a two-point window from any
admissible state, constructs the field, performs general position, and
builds the relative cutoff before sorting. The ambient-window fallback
is [B2CAmbientPairBandSupply](collar_band/source/B2CAmbientPairBandR3.lean).
An exterior critical point with a height between the pair obstructs
that fallback on the same height.

The lead must decide whether to adopt active-band equality at physical marks
and whether to construct the working strip intrinsic to the actual chunk or
verify the reference regular-end condition for the A3 extension. The actual
A3 producers for the normalized closed fibers and the seed band remain open.
`H2FData.Windows.Ylower` and `Yupper` include native physical end pieces.
Where such a piece has a relatively open patch, the whole-collar
obstruction applies directly.
The actual H2 crossing producer remains open for either strip convention.

[Final audit](collar_band/build/B2CAuditR3-003.log) passed with 531 roots and
74,146 transitive declarations. The only axioms are `propext`, `Classical.choice`
and `Quot.sound`. All 33 corrected modules have latest official exit 0.
The 44 receipts have matching prior successful probes and verified logs,
snapshots and environments. The final source and object hashes and both
corrected digests were checked. The earlier statement freezes also verify.

---

# LEAD-R16-H2-B2 continuation 2 handoff

## R1–R3

[The R2 source](source/B2CStatementsR2.lean) compiled and was frozen with
[`STATEMENT_FREEZE_R2.sha256`](STATEMENT_FREEZE_R2.sha256). The new endpoint is
`b2R2_of_leaves`. It returns the original `RelativeMorse23 D` under
`AdmissibleInput Z D` and the original `Pi1Data Z`.

[B2CSanityR2](source/B2CSanityR2.lean) proves `productNonvacuityR2` on the
compact four-sphere cylinder, `singletonSeed_not_admissibleR2`, and the
unconditional ambient-manifold theorem `b2s7R2_holds`. Its old-leaf adapters
retain the stronger original cancellation premise where the original low
producer consumes it. [B2CCollarRegularR2](source/B2CCollarRegularR2.lean)
proves that admissibility supplies `hmark`. Only the orbit and the actual old
unit-rate defect clearance remain for each admissible cancellation call.

[B2CAdmissibilityFromCollar](source/B2CAdmissibilityFromCollar.lean) constructs
the fixed buffer from a descending A3 collar containing the frontier, together
with the resident faces. `exists_buffered_admissible_boundary_avoiding` also
keeps the closure of the chosen collar clear of a supplied closed working set
disjoint from the frontier and marks. `H1Output.chunk_between` provides the original
level sandwich. The A3 realization of the descending collar is still open.
[B2CDualR2](source/B2CDualR2.lean) transports admissibility, B1 and the original
states through the same reversed collar, reducing full B2S8R2 to the
reversed B2S2, B2S3R2 and B2S6R2.

[REFREEZE_NOTE.md](REFREEZE_NOTE.md) gives the clause-by-clause consumer map.
[B2CAuditR2](source/B2CAuditR2.lean) verifies the exact types. Its
[final official build](build/B2CAuditR2-003.json) exited 0. The audit checked
352 roots and 73,481 transitive declarations and found only the three standard
axioms. The independent ordering audit checked 111 roots and 54,243
declarations with the same axiom set.

## R4

The unchanged B2S2 is false even with R2 admissibility. The counterexample
[exists_admissible_not_b2s2_R2](order_example/combined/source/B2CAdmissibleOrderCounterexample.lean)
uses two actual local births on the compact product. The fixed regular gap
lies between the early index 3 and late index 2. Every compatible height
with the same critical points and indices stays at most `7/16` at the former
and at least `9/16` at the latter. A violation would have an interior local
extremum in one of the two compact bounding slabs, where all critical points
are saddles. This is an obstruction to preserving the whole critical set on
an arbitrary fixed collar. The actual H2 A3 choice has a separate clearance
obligation. [Counterexample audit](order_example/combined/build/B2COrderingAuditR2-002.log)

The positive finite sorting proof measures the number of inversions.
[B2COrderSorting](source/B2COrderSorting.lean) removes exactly one inversion
per adjacent swap and composes the joint supports. [B2CCriticalHeightSplit](source/B2CCriticalHeightSplit.lean)
separates tied values with the same critical points and indices. Compact
extrema control the range even when the old critical value is 0 or 1.
[B2CRebuildState](source/B2CRebuildState.lean) reconstructs the normalized
descending field on the exact modified height. The field agrees with the
old one off a single compact allowed set.

The exact positive result for admissible σ-compact cylinders is
`b2s2_of_relative_height_supply` in [B2COrderFromHeightMoves](source/B2COrderFromHeightMoves.lean).
The remaining geometric statement is `B2CRelativeAdjacentHeightSupply D`.
For a single adjacent inversion with separated heights it asks for a height
with the current critical and index identities, the exchanged comparison and
no other comparison changes, and actual compact support in the native interior
off the closed marked collar. No separate field or sorting supplier remains.

The accepted native swap is called and the state rebuilt in
`adjacent_swap_in_admissible_window` from [B2CNativeWindowOrderR2](source/B2CNativeWindowOrderR2.lean).
Its full-strip clearance is a sufficient condition for that direct call.
`no_full_strip_window_with_side` proves why it cannot serve the sided case.
[B2CRelativeTrajectorySwap](source/B2CRelativeTrajectorySwap.lean) gives
`b2s2_of_marked_trajectory_cutoffs` from `B2CMarkedTrajectoryCutoffSupply D`.
The supplied original two-point strip carries the actual trajectory cutoff.
The proven normal form shift and joint state reconstruction handle the rest.
The cutoff must have zero germ off the allowed carrier room in the active band.
`exists_native_pair_trajectory_cutoff` in
`native_relative_critical_swap/ActualNativePairCutoff.lean` establishes such
germs at the physical ends. The corresponding marked-room control and the
same-height `OriginalMorseData` for actual H2 inputs remain open.
The exact residual sources are pinned in [ORDERING_RESIDUAL_R2.sha256](ORDERING_RESIDUAL_R2.sha256).

The lead must choose how ordering clearance is guaranteed for the actual H2
collar, or revise the ordering premise. The R2 freeze and the original
`B2S2` definition are unchanged.

---

# LEAD-R16-H2-B2 handoff

Integration base `32ca0c1273`. The per-leaf status and author-worktree inventory are in [LANE_STATUS.md](LANE_STATUS.md). All R16 proofs are in this scope under `source/`.

## Frozen results and reductions

**T1.** The lane inventory covers B2S1–B2S8, their exact status, and the H2 author scopes and task records. The integration inventory includes the original dual return and the later survivor chart localization.

**T2.** The expected producer was already proved in integration. `Poincare4D.B2S.b2s5_holds : B2S5` is in `B2S5LiteralAssembly` at `05b65c45f0`. Its literal disk producer is `literal_b2s5_disk`, and its ambient extension is `b2s5Extend_holds`. The R16 audit checks the exact frozen type of each and of `literal_b2s4 : B2S4`.

**T3.** The B2S7 cancellation path and B2S6 trade path have compiled reductions. Neither leaf has an unconditional producer.

- [B2CCancellationReduction](source/B2CCancellationReduction.lean) proves `b2s7_of_clearance` from `B2CCancellationClearance D`. Its remaining conditions are `hclear` for the closed crossing orbit, `hOld` for the finite sweep of the actual old rate defect restricted to the open strip, and `hmark` for the surviving critical centers. The definitions and formulae are in the Lean module and lane inventory.
- On the same frozen triad, `universal_b2s7_iff_no_crossing` proves that `∀ D : BoundaryData Z, B2S7 D` is equivalent to emptiness of `OneCrossing C` for every `D, S, C` on that triad. It uses the accepted rebase to produce a collar with the original endpoint in its closure and the original orbit retained. A concrete native crossing is sufficient to refute the universal cancellation assertion. Its construction, including the original strip and flow, remains open.
- [B2CTradeGeometry](source/B2CTradeGeometry.lean) proves `b2s6_of_ordering_and_crossing_supply`. The exact remaining premises are `B2S2 D` and `B2CTradeCrossingSupply D`. With the proved birth and ambient disk isotopy and the original `Pi1Data Z`, the latter must construct `Nonempty (B2CTradeCrossing S p)` for a selected original index-1 critical point `p` of the ordered state. It supplies the changed state, its literal crossing from the born index-2 point to `p`, the new index-3 point, and critical set and old-index identities. The frozen B2S6 cancellation input removes that very pair. [B2CTradeIteration](source/B2CTradeIteration.lean) proves exact finite counts and composed joint support by induction.
- [B2CDualReduction](source/B2CDualReduction.lean) proves `b2s8_of_reversed_leaves` and `b2s8_of_universal_leaves` with conclusion `B2S8 D`. The only remaining inputs are the four smaller frozen leaves B2S2, B2S3, B2S6 and B2S7 at the actual reversed collar, or their producers universally quantified on the same ambient open cap.

**T4.** The all-leaf condition is unsatisfied. The frozen reduction remains `b2_of_leaves`.

## Concrete seed counterexample

[B2CSeedObstruction](source/B2CSeedObstruction.lean) proves `exists_not_b2s1` on the native cylinder over the full Euclidean four-space cap. The frozen `RelTriad` permits a singleton compact carrier with all marked faces empty, and `BoundaryData` permits the constant-zero reference and empty open set. A seed's compact support must lie in the carrier interior. At its frontier, compactness forces the seed height to have the germ of the reference height. The reference has zero derivative there, contradicting `MorseState.critical_interior`. The theorem refutes a supplier quantified over every frozen triad and boundary data. The actual H2 carrier must be examined separately for a seed witness.

## Verification

All six R16 modules have source-identical successful probes and a first official build with exit 0. [B2CAudit](source/B2CAudit.lean) type-checks the accepted inputs, the seed counterexample and the R16 reductions against the original frozen propositions. Its [official log](build/B2CAudit-001.log) checks 104 roots and 72,024 transitive declarations under exactly `propext`, `Classical.choice` and `Quot.sound`. The selected frozen statement and reduction objects are byte-identical to their copies in the author's B2 spike scope.

The lead's route decision is whether the actual H2 inputs already supply the frontier regularity and closed-collar clearance absent from the universal frozen interfaces. For a direct test of universal B2S7, the missing witness is one genuine `(S, C, X)` on a frozen triad. For the positive trade route, the exact missing producers are `B2S2 D` and `B2CTradeCrossingSupply D`.
