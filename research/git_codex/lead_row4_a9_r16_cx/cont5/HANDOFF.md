# A9 continuation 5

The frozen record is still `Poincare4D.A9X.Row3GeometryR32` in `cont4/source/A9XStatementsR32.lean`. The current scope uses the continuation 4 environment and objects. Both `positivePinnedR32_pin` and `negativePinnedR32_pin` are actual pins with their displayed ports. The `Row3GeometryR32` inhabitance gate remains open for both pins.

## T1 · Join track

**NON-VACUOUS.** `joinSupport` in `A9XJoinSupport5` is closed, and `A9XJoinNeighborhood5` proves that the two ordinary join curves and both signed bends for the negative pin lie in its interior, including the finite ends. The radial neighbourhood extends into the attaching disk. The change is supported in `joinTaperSupport`, a smaller closed set, and fixes the attaching circle in this construction.

`joinTrack_spec` in `A9XOrdinaryRoot5` checks properness of the entire motion and its terminal core, exact literal and smoothed endpoints, the taper support, avoidance of the physical boundary, and preservation of incidences on both parameter spaces for every allowed inward radius. `positivePinnedJoinTrack` and `negativePinnedJoinTrack` are closed terms. `pinnedOrdinaryWindows_actual` verifies an actual point in each of the four ordinary windows.

The rank proof uses the smoothly integrated symmetric hinge and a positive longitudinal derivative in `A9XOrdinaryRank5`, including across the taper cutoff. `joinedCore_regular_at_ordinary` and `joinedCore_regular_at_negative_bends` give stage rank two on the original plane for strict cylinder time. `joinedCore_ordinary_in_compatible_atlas` transports the former proof to any covering compatible oriented atlas, conditional on that atlas. Regularity across the finite attaching circle is part of the outstanding full-core claim.

## T2 · Common atlas

**NON-VACUOUS.** `interiorHandleChart_mem` and `interiorHandleChart_smooth` give actual open root charts covering the full stage interior on both pins. `interiorHandleChart_determinant_ne_zero` proves nonsingular overlap derivatives. `interiorOrientedCharts_compatible` and `interiorOrientedCharts_cover` give the exact two record clauses conditional on `interiorOrientationTarget`.

The outstanding atlas input is positive transition determinants for one consistent choice of orientation on all overlap components. The supplier has LocalDegree source for `ChartParity` and `EmbeddingParity`, and their compiled objects and ten dependencies are absent in the frozen environment. A route is to restrict the smooth charts to connected ball targets, compare each with the single topological coordinate chart on the stage interior by local degree, and normalize the parity by reflection. `A9XInteriorBalls5` now compiles the connected restrictions `interiorBallChart_preconnected` and the common topological reference `stageInteriorReference` with source exactly `stageInteriorInHandle`. Use `chartOrientationParity_eq_of_isPreconnected` on the source of each ball chart to make its parity relative to the reference constant. Reflect the target when the parity is one. The identity `chartOrientationParity_add` then gives zero parity on every overlap. The available `euclideanLocalDegree_eq_sign_det_fderiv` converts this to positive determinants after conjugating with `fourEuclideanEquiv`. This normalization is open in the frozen environment. The unadjusted candidate `interiorOrientationTarget` would also suffice, but the connected restrictions avoid needing a sign to work across disconnected chart sources.

## T3 · Core and torus

**NON-VACUOUS.** `joinedCoreContact_existsUnique` in `A9XRightArmContact5` gives exactly one pair of torus and core parameters at radius 3/4, for each pin. It excludes the depth-two disk and outside return, then uses the two literal radial equations on the right arm. `joinedCore_eq_literal_near_contact` gives an open neighbourhood in the core parameter plane where the track is fixed. `rightArmContact_actual` names the point for both signs, and `joinedCore_regular_at_contact` proves smoothness and rank two there in the pinned stage.

`compatibleInwardTorusImmersion` and `compatibleInwardTorusImmersion_regular` produce the full inward torus immersion in any covering compatible atlas. `joinedCoreImmersionOfStage` likewise produces a full core immersion with standard source charts from the open `JoinedCoreStageRegular` input. That input is known on the ordinary joins, negative bends and actual contact. The work still needs the rest of the cylinder, the finite attaching circle and the depth-two disk. Global self-intersection classification for `NormalCrossings` is also open. It must enumerate all unordered distinct-parameter coincidences, prove a nonzero determinant at each pair, and rule out any second pair at the same image point.

`rightArmNative_determinant_ne_zero` applies the two radial norm equations at the actual meeting. The radial derivative kills the torus tangent and is bijective on the two core directions. `joinedCore_rootContact_determinant` transports this through any covering compatible chart and the local inverse of the source gauge, with the core read in the original plane. Thus T3's local determinant is proved even though the two full immersions still lack an actual common atlas and the core has only local regularity.

## T4 · Canonical closed terms

Neither requested geometry term is closed. `positivePinnedGeometryR32OfStage` and `negativePinnedGeometryR32OfStage` in `A9XGeometryStageReduction5` assemble exactly the fixed maps on `joinSupport`. Their three inputs are `interiorOrientationTarget S`, `∀ a, JoinedCoreStageRegular S a`, and `∀ a, NormalCrossings (joinedCoreOrientedImmersion S hC a (hI a))`. The alternative named route through `unaryGeometryR32OfParts` can consume any covering compatible atlas. The `joinedSingleOfStage` producer removes the local transversality premise for either atlas route when the core uses the standard source charts. The `core_disjoint` and `other_core` clauses have no distinct-port cases on either unary pin, by `unaryPort_unique` and `negativeUnaryPort_unique`. This is vacuity of those implications only. No leaf over an assumed `Row3GeometryR32` is credited.

Open fields are `charts` (specifically `positive_transition`), `compatible` and `interior_covered` for that actual oriented atlas, `core_immersion`, `core_regular`, `crossings`, `torus_immersion` and `torus_regular` on that same atlas, and `single` on the two actual immersions, as supplied by `joinedSingleOfStage` once the atlas and full core are available. All track, properness, support, based-surface and literal torus fields are supplied by the constructions above.

`A9XAudit5` officially compiled. It throws on missing or mis-owned bindings, forbidden declaration forms, and unexpected closure axioms. It checked the displayed pinned instances, equality and properness specs, the track incidence identity, uniqueness and the exact conditional assembly on both pins. `A9XAudit5Addendum` also officially compiled. It checks the actual contact parameters, the actual interior points, the exact `TransverseSingle` reduction and the latest geometry constructors. Both audits reported exactly `propext`, `Classical.choice` and `Quot.sound`. The frozen statement source digest matches its continuation 4 receipt.

## T5 · Cap interiors

Open. The canonical inhabitance prerequisite remains open.

## Receipt check

All 47 delivered Lean source modules have successful official receipts for this scope’s current environment. The extra transport proof for the connected ball restrictions hit the 240-second probe cap. Its source is archived as `dev/probe/uncompiled/A9XBallCompatible5.lean`.
