# R3.2 geometry and A9 refreeze

The public geometry name is `Poincare4D.A9X.Row3GeometryR32 Q S B` in `source/A9XStatementsR32.lean`. The data are indexed by the exact stage `S` and prescribed closed source neighbourhoods `B`. Selecting an actual inhabitant chooses the entire record once. `CapInteriorSmoothingTargetR32 R E`, `ParallelCapWhitneyPairingTargetR32 R E`, `torusCompressionBridgeTargetR32 R E`, and `a9TargetR32 R E` all use that same `E` and the same `R`. The compatible geometry supplier is the closed record term itself. The assembly neither chooses a new geometry nor changes its stage or support data.

`A9XStatementsR32-001.json` is the official exit-0 receipt. `STATEMENT_FREEZE_R32.sha256` fixes its source. The assembly `a9TargetR32_of_parts` uses the accepted unfolded-from-compression homotopy. `torusCompressionBridgeTargetR32_of_parts` then uses `Row3WhitneyDualR32.toOutput`. These are conditional interfaces. A complete actual `E` still needs a producer on each of the two pinned towers.

## Locality and chart coverage

`B` is supplied before the geometry and may run towards infinity along the literal cylinder. Every time slice of the proper track is equal to the literal core off `B a`. If `B a = ∅`, `core_track_stationary` gives a constant literal track at the port. The support is not required to be compact in the plane. Lean verifies that prescribing empty support by positive sign is impossible. `positivePinned_empty_bend_R32` exhibits the empty instance on the actual positive pin. In the required right-port disk chart the inner branch has constant first real coordinate. The outside branch has increments `6d²-4d³` in the first real coordinate and `3 portRadius d(1-d)` in the first imaginary coordinate. The stable first jet and unequal second jets rule out any compatible smooth rank-two literal parametrization. The fixed-outside rule therefore uses explicitly prescribed bend neighbourhoods, including the positive port joins where needed. This is the precise revision to the requested sign-based stationary rule.

R3.1 is addressed by both `compatible` and `interior_covered`: every point of the stage off `physicalBoundary Q 2` belongs to the ambient regular chart locus. The independently reviewed restriction to a small aspherical neighbourhood is not a permitted input unless it gives this coverage. The revised cap and bridge are pointwise on the same record. This resolves the domain defect in the type, while the cap, bridge, and full geometry producers remain separate proof obligations.

## Field consumers

The following map is keyed to `LEAVES_R3.md` and `R3CAssembly.lean` in the R3 contract scope.

| Field | Consumer |
|---|---|
| `charts` | Ambient of A9 cap smoothing, common general position and Whitney output. B4 and B5 use this same ambient. |
| `compatible` | B5 `towerNeighbourhoodTarget` receives this witness in `theorem41Strong_of`. A9 cap/bridge and B4a have the stage compatibility discussed by R3.1. |
| `interior_covered` | R3.1 protection for cap and bridge and the B4a rebasing. |
| `base` | Base of the sphere/core group rings in A9 and the weak Whitney cancellation in B4a. |
| `core` | All A9 incidence enumerations, B4 initial configuration, and the input cores of the moves whose terminal carriers enter B5. |
| `core_proper` | Compact preimages in the common A9 incidence windows and B4's initial `proper` field. |
| `core_off_boundary` | Replaces the old exact-carrier proof of B4 `off_boundary`. |
| `core_disjoint` | Replaces the old exact-carrier proof of B4 `disjoint`. |
| `core_track` | Proper provenance from the literal Row 3 extended core. This is also the comparison to check wherever B4 or B5 still needs information from that carrier. |
| `core_track_proper` | Proper provenance through the entire track, needed to retain end control in a carrier comparison. |
| `core_track_zero` | Identifies the reference as `actualExtendedCore` and hence the literal lower-spine-deleted image. |
| `core_track_one` | Identifies the terminal map used by A9, B4 and B5. |
| `bend_closed` | Closed source-support datum for locality and restriction to open complements of the bends. |
| `core_track_fixed` | Literal incidence reads off the bending neighbourhoods at every time, and stationarity on any empty neighbourhood. |
| `core_immersion` | A9 signed finite intersections, B4 initial immersion and later Whitney configurations. |
| `core_regular` | Whole-core regular locus for A9 finite windows and B4 regular initial state. |
| `crossings` | B4a `NormalCrossings` input consumed in `theorem41Strong_of`; B5 uses the resulting moved-core crossing counts. |
| `core_based` | Labels in `groupRingPairing` and `WhitneyPaired`; the B4 group-labelled cancellation reads the same basing. |
| `torus_radius` | The literal inward torus identity and the Row 3 incidence tested in A9. |
| `torus_radius_mem` | Supplies the lower and upper radius bounds in that identity. |
| `torus` | A9 own- and other-core geometric incidences. |
| `torus_eq` | Identifies the torus in that incidence with the prescribed inward push. |
| `torus_immersion` | Tangent-plane read for the signed transverse torus/core incidence. |
| `torus_regular` | Full regularity for the actual torus. |
| `single` | The complete parameter-level own-core incidence, formerly part of `torusTransverseOnceTarget`. |
| `other_core` | Disjointness for the off-diagonal torus/core incidence in the same leaf. |

## Exact-image rechecks

- `R3CB4Initial.b4InitialConfigurationTarget_holds` reads `E.core_image` to infer both off-boundary and pairwise disjointness. Port its initializer to `E.core_off_boundary` and `E.core_disjoint`. A proper homotopy alone cannot supply these two facts.
- `R3CB4Moves.B4Configuration.ofOriginal`, `R3CB4B5Pipeline.movedCores_of_supplied_row3_and_whitney`, and `R3CAssembly.theorem41Strong_of` must thread the same chosen geometry and output pair. Any uses of the original carrier beyond the initializer need a separate transport or the fixed-track rule.
- `ReviewRow34Counter.restrictRow3Geometry` copied the frozen exact image into its restricted record. Under R3.2 it also needs the new interior coverage field. Any negative-corner refutation using `E.core_image` is a result on the earlier exact-image contract.
- `A9XNegativeA93.negativePort_no_compatible_inward` uses `core_image` twice, to find the retained corner and to confine the local sheet to it. For R3.2 the corresponding obstruction applies only when the entire neighbourhood remains literal. The new track is intended to move that locus.

## Actual locality check

The negative pin has a closed proper track with the two strict bend profiles. The motion is fixed outside the closed tapered support `negativeBendTaperSupport` and preserves all parameters of the original inward-torus incidences. The terminal map has smooth rank two on both bend neighbourhoods and adds a point outside the literal carrier. These are NON-VACUOUS results on `negativePinnedR32`. The ordinary right-port join lies outside even the larger two-band support. `negativePinned_bend_only_R32_empty` proves that this support still cannot produce a full record. Both signs need a support covering ordinary port joins as well.
