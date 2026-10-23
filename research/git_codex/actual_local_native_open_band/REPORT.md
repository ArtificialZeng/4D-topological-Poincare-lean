# Actual local native open-band assembly

Task CX-ACTUAL-LOCAL-NATIVE-OPEN-BAND, integration `c39bfa819`.
Author Codex `/root/relative_three_stage_next`. Only this scope is written.

## Exact improvement

The prior native theorem f2d5dea7e retained the old global `Continuous Fm` premise.
The new exact consumer
`Poincare4D.ActualLocalNativeOpenBand.actual_local_native_clean_open_band_map`
requires only an actual open Om0 containing movingZero, `ContinuousOn Fm Om0`,
and the zero/moving-plane equations on Om0. The stationary assumptions remain
on their actual open O. All actual full four-dimensional corner germs remain.

The resulting open bands satisfy `movingZero subset U`, `stationaryZero subset V`,
**`U subset Om0` and `V subset O`**. One genuine continuous F on their union satisfies
the unchanged zero, stationary membership iff, and actual moving-map formulas.
The moving membership iff is derived, not assumed.

This removes the precise global-continuity interface defect for partial-chart
applications. No map or smooth structure is extended outside its actual domain.
The full maps in the Lean signatures are only representatives; their values
outside the retained open domains are not required to be continuous or to satisfy
the zero/moving equations.

## Actual proof

The original source geometry, two compact zero sections, stationaryModel,
exact open-band gluing and corners-to-overlap lemma are imported from f2d5dea7e.
No geometric identities or helper theories are re-proved.

Let W be the interior of the full map equality set. The actual overlap region is
C = (Om0 intersect W) intersect O. The clean moving region is
A = (Om0 intersect Fm preimage S-complement) intersect stationaryModel-complement.
A is proved open using `ContinuousOn.isOpen_inter_preimage` on the actual open
Om0, not from a nonexistent global continuity proof. Then Om = A union C is open,
contains movingZero, and is contained in Om0. Full corner germs handle the two
corners; local zero identities and diameter avoidance handle the remaining axis.
The native exact gluing theorem runs on Om and O with the genuinely restricted
continuity. Both final inclusions are retained when deriving the three formulas.

## Exact old-statement recovery

`nativeGlobalBandRecoveredTarget_holds` proves the previously frozen
`ActualNativeOpenBandGluing.nativeOpenBandGluingTarget` by setting Om0 = univ
in the new local theorem and dropping only the additional inclusion outputs.
Its expanded raw form is `actual_native_global_band_from_local`.
The audit checks exact definitional equality against that old target; it does
not call or reuse the old theorem proof to establish this recovery.

## Remaining obligations

Actual original moving/stationary band maps, their true same-sheet parameter
identities, stationary membership on O, and both full corner germs still need
to be supplied by native geometric producers. The actual stationary chart
consumer 60cf09e52 is relevant, but its geometric premises are not silently
discharged by this gluing result. Corner equality is a full neighborhood statement,
not pointwise equality at two zero points.

This module does not prove full original BoundaryData, an embedded Whitney disk,
ambient isotopy, DET, relative three-stage reembedding, arbitrary Casson
standardness or the original Poincaré theorem.

## Validation

Target source compiled and hash-frozen before Core was written. Official Lean
4.35.0; Target/Core/Raw/Audit all first-attempt successful with zero warnings.
Audit covers every owned declaration, allows only propext/Classical.choice/Quot.sound,
rejects owned axioms/unsafe/partial/implementedBy, and checks frozen/main/raw exact
local equality plus exact old-global-target recovery. Both raw #print axioms
outputs are the standard three axioms.

Reproduce with environment/build.py and modules LocalNativeBandTarget,
LocalNativeBandCore, LocalNativeBandRaw, AuditLocalNativeBand, in order.
Current supplier objects/environment are reused without rebuilding old banks.
Receipts, logs, original source snapshots and VERIFICATION.json are retained.
Independent semantic acceptance is separate from author verification.
