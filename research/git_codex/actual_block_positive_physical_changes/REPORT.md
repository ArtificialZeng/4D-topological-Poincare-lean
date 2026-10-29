# Actual CP3 block positive physical changes

**Author result complete at the exact frozen type.** Import `BlockPositivePhysicalCore`; use

`Poincare4D.ActualBlockPositivePhysicalChanges.actualBlockPositivePhysicalChangesTarget_holds : positiveBlockFamilyTarget`.

The target, frozen before producers at `ad0c0a4493852a63e922ecd17771f318aeb376bb`, is exactly `∀ n (sign : Fin n → Bool), ActualLocalFamilyNativeOrientation.PositivePhysicalChanges (ThreeStageSmoothAtlas.blockMap sign)`. Its source is the original CP3 `blockSrc : Option (FiniteKinkPorts.Label n) → Set Ambient`, inferred from the same block maps. No successful determinant or orientation premise is added. The proof applies also when `n=0`.

## Actual affine derivatives

For a kink `k`, put `L = KinkyPlumbing.signedSwap (sign k)`, with the original complex port centers `cL = center (k,false)` and `cR = center (k,true)`. The exact physical changes satisfy

`plumbSwap sign k p = L p + (cR, -planeTwist (sign k) cL)`

`plumbSwapInv sign k p = L p + (cL, -planeTwist (sign k) cR)`.

`BlockSignedSwapDerivativeCore` proves both equations pointwise using the actual native `signedSwap_apply` equation and linearity of `planeTwist`. It then differentiates these affine maps directly. Both `HasFDerivAt` derivatives are exactly `L.toContinuousLinearMap` at every physical point. The native `PlumbingPushOffLocalSigns.det_signedSwap` theorem gives both real derivatives determinant **one**, for either plumbing sign. The native theorem uses the positive interchange of two real two-planes and the product of the two conjugation signs. Smoothness or invertibility alone is not used as a substitute for determinant positivity.

## The SAME original block transition cases

`BlockPositivePhysicalCore` retains the actual CP3 point-equality arguments of `BlockAtlas.blockFamily.trans`, with the original maps and sources:

| Ordered chart cases | Actual physical witness |
| --- | --- |
| Outside/outside | Identity, using actual outside-chart injectivity |
| Outside/port, either direction | Identity, using actual disk/outside coordinate equality |
| Same kink, same port side | Identity, using actual disk-chart injectivity |
| Same kink, left to right | Actual `plumbSwap sign k`, using actual `plumbing_overlap` |
| Same kink, right to left | Actual `plumbSwapInv sign k`, using reverse overlap and actual left-inverse law |
| Different kinks | Actual chart images are disjoint; identity supplies the vacuous overlap witness |

Each selected map is smooth on the actual `overlapDom` and satisfies the required point equation for every equal pair of actual chart values. Identity has determinant one. The two nontrivial maps have the globally proved determinant-one derivatives, hence are positive on every actual overlap. The proof does not replace CP3's `Option Label` family by `FiniteOrientationTransitions.ChartIndex` or its maps.

## Verification and preserved attempts

All builds use the official Lean 4.35.0 binary and the inherited root environment at `360752c3dc209f766b9ded50829755a67b4d23c1`, with only this scope's unique object directory prefixed. The parent's exact environment bytes, module aliases and provider order are preserved. The official inherited watchdog is unchanged: 240 seconds, 8 GiB RSS and 8 million heartbeats per build. Source/environment snapshots and all attempt receipts/logs are retained.

The raw Target001 passed before any producer body. The first derivative proof compiled with two unused-simp-argument warnings; those arguments were removed. The first strict gate then rejected the required named `signedSwap_apply` dependency because simplification had elided its definitional equation. The proof was strengthened to use that exact native equation explicitly; **the gate source and its 25 required edges were not weakened**. The final accepted builds are Target001, DerivativeCore003, PositiveCore002 and Audit002, all exit zero with zero warnings.

The final gate checks every owned declaration, including private/generated declarations, for only `propext`, `Classical.choice`, `Quot.sound`, no new axiom, unsafe/partial declaration or implementedBy substitution. It traverses the actual producer's complete proof closure, fails on missing or unsafe constants, requires all 25 actual supplier edges and the exact frozen raw producer type, and excludes three explicit alternate-atlas symbols. Result:

**ALL9/private0/generated0/closure31853/std3; 25 actual suppliers; one literal raw; three different-atlas exclusions.**

`environment/verify.py` passed for all four clean active modules: current source, pre/post source hash, source snapshot, log, current object, archived/current environment and wrapper bindings. It confirms unchanged frozen raw bytes and binds the actual existing root raw plus `LocalAtlas`, `BlockAtlas`, `KinkCharts`, and `SmoothAtlasTarget` source/snapshot/log/objects. The two native determinant primitives are reused from the validated 4.35 library and their exact effective objects/source bytes are recorded. No unchanged library is rebuilt.

## Source credits and remaining scope

The point-transition case analysis is adapted from the existing Claude CP3 `actual_three_stage_smooth_atlas/source/BlockAtlas.lean`, lines 475–503. Its actual coordinate equalities, disjointness and smooth plumbing maps come from `KinkCharts` and `SmoothAtlasTarget`. Native signed swaps and determinant suppliers come from `Poincare4D.KinkyPlumbing` and `Poincare4D.PlumbingPushOffLocalSigns`. Those sources are read-only; all new proof, environment, receipt and report writes are confined to this fresh scope.

This is an actual physical base-case contributor. Root owns physical-to-native LocalFamily transport; other authors own exp/log analytic positivity and incoming child/seam/junction cases. This leaf does not claim full original incoming-family orientation, a prescribed whole Whitney frame, DET, Casson/shrinking, marked cancellation, SAME-W product or the full Poincare theorem. Its checks are author validation; independent semantic acceptance is not claimed.
