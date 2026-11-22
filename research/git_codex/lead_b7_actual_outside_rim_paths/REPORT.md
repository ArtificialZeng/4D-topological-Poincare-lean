# Original B7 outside-rim paths

The original `B7PositiveRoot.OutsideRim n` is path connected for every `n`. The two original port marks on either end of the same signed cylinder are connected through the actual outside piece. At a common normal phase, the connector keeps that phase fixed at every parameter. The opposite marks are the literal `attachOutside` points, and the induced path in the positive face has its entire range in `range (outsideToPositive s)`.

## Source and proof

- `B7OutsidePuncturedDisk.lean` proves path connectedness of the original closed outer disk after deleting the original centers `4k ± 1`. A nonreal point joins the origin by a straight segment. A real noncenter joins the origin through the imaginary unit. The segment remains in the convex disk and meets the real axis only at its real endpoint.
- `B7OutsideRadialPush.lean` uses a finite sum of radial corrections. Each correction vanishes on and beyond its original port circle. Inside one port disk, every other summand vanishes by original center separation. The resulting point lies on that port circle, remains in the outer disk and avoids every original open hole. This gives a continuous surjection onto the original outside that fixes that outside pointwise.
- `B7OutsideMarkedPaths.lean` proves `outsideRim_pathConnected`, gives `outsideMarkedPath` and `outsideSamePhasePath`, and transports the latter by the actual `outsideToPositive` map for `positiveOutsidePhaseConnector`. Its range statement is `positiveOutsidePhaseConnector_in_outside`.
- `environment/supplier-bindings.json` verifies the exact Lean binary, first resolved objects, upstream successful source-bound receipts, and original Git source hashes. The actual adjunction dependency is integration `a134b0dcbccc8e5d50dbeab752b2fb70f743e482`.

The two-object groupoid comparison still needs to consume these connectors together with the cylinder connector and the two marked overlap components. This change supplies the outside paths only.

## Verification

Official Lean 4.35.0 compiled all three proof modules and the audit within 240 seconds, 8 GiB RSS and eight million heartbeats per module. The final four receipts are source bound and have no warnings. The audit checked eight exact declaration types, seven supplier origins in the actual proof closure, 31 owned declarations and a closure of 39,718 declarations. The closure uses `Classical.choice`, `Quot.sound` and `propext`. It contains no disallowed axiom, unsafe declaration or partial declaration. See `EXIT.json` for the final receipts and hashes. Earlier attempts remain under `build/`.
