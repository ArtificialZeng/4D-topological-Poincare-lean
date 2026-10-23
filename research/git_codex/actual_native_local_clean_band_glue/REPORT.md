# Native local clean band glue

Task CX-NATIVE-LOCAL-CLEAN-BAND-GLUE. Owner: Codex `relative_three_stage_next`.

## Exact result

`Poincare4D.ActualNativeLocalCleanBandGlue.nativeLocalCleanBandGlueTarget_holds`
proves the frozen target in `source/NativeLocalCleanBandTarget.lean`.

The target is an arbitrary type X with a topology. The source remains the actual FourSpace model and the existing movingZero/stationaryZero/stationaryModel sets. The two actual functions Fm and Fs need be continuous only on their respective supplied open domains Om and Os, which contain the complete corresponding zero arcs. The zero-section equations are likewise required only inside those domains. S is a closed subset of X. Fs has the complete stationary membership equivalence on Os; the interior moving diameter avoids S; and the actual full FourSpace germs agree at both corners.

The result supplies open U contained in Om and V contained in Os, retaining the entire respective zero arcs, and one continuous map on U union V. It retains BOTH full branch values: F = Fm at every point of U and F = Fs at every point of V. It also proves the literal original zero formula and the complete equivalence F(p) in S iff p in stationaryModel on the whole union.

No vector-space structure on X, global continuity, chart-inverse closedness, movingBoundaryMap, or moving-sheet success equation is needed. Any already-proved moving or stationary formula can be consumed through the corresponding full branch equality.

## Reuse and genuinely strengthened interface

The older `actual_local_native_open_band` package already proved genuine-domain continuity and full stationary membership. It is not newly credited here. Its result retained only the moving formula on one source hyperplane, and did not expose equality to the two entire branch functions. The new consumer needs those values for the same actual boundary-band pair.

This proof therefore reuses `ActualNativeOpenBandGluing.exists_native_exact_open_band_glue` from `actual_native_open_band_gluing/source/NativeOpenBandHelpers.lean` (proof f2d5dea7e598d1ccb1e03401d3454258525842fe), rather than reimplementing that generic theorem. It retains the two branch equalities already produced by its construction. The local clean-domain construction follows `actual_local_native_open_band/source/LocalNativeBandCore.lean` (proof 12243a63c783b8925e33f96d3d6cbbd5763c56b5; handoff 502b51e11b58fc915cb3a351e339af74d81eeea1), with the irrelevant M and hMplane input removed. No old source was modified.

The reference mathematical construction is the existing `research/whitney_boundary_realization/{OpenBandGluing,CleanOpenBandMap}.lean`: normal separation restricts the neighborhoods so that every overlap lies in the actual equality-germ region. Away from the corners, openness of the complement of S supplies a moving neighborhood with no stationary points. Near the corners, the original stationary iff transfers via the full equality germ. The source compactness and closed stationaryModel are reused exactly.

## Validation and scope

The target is frozen before Core compilation; Raw repeats its telescope literally. The official Lean 4.35.0 build, exact raw/frozen type equality and all-owned std3/safety audit are recorded in VERIFICATION.json. Source-bound receipts and logs are retained. No supplier source was edited or rebuilt. The existing task wrapper keeps a finite time/memory guard.

The actual original-input instantiation belongs to root's original boundary-band assembly. This generic consumer does not construct the original pair or eliminate its hypotheses. It does not assert immersion, embedding, a prescribed framed disk, Whitney moves, DET, infinite Casson standardness or Poincare. Independent mathematical acceptance of the assembled original milestone remains separate.
