# Same radial chart in the actual native stationary band

This is author work under the explicit root assignment CX-ACTUAL-SAME-RADIAL-NATIVE-STATIONARY-BAND. It is not an independent review.

The frozen target `Poincare4D.ActualSameRadialNativeStationaryBand.sameRadialNativeStationaryBandTarget` is proved by `sameRadialNativeStationaryBandTarget_holds`. The literal raw consumer is `actual_same_radial_native_stationary_band`. All are in `source/`; actual final build receipts and safety results are listed in `VERIFICATION.json`.

The inputs are exactly the given native ambient space `X`, set `S`, disk map `δ`, partial diffeomorphism `D`, its closed-axis containment, its radial zero-section identity and complete stationary preimage identity, together with the **specified** radial chart `E`, the literal equality of its map with `UpperArc.radial`, and closed-real-interval containment in `E.source`.

The construction is `P := (inverseBoundaryChart E).trans D`. Its entire map is definitionally `D ∘ inverseBoundary E`; its entire source is definitionally `{p | p.1 ∈ E.target ∧ inverseBoundary E p ∈ D.source}`. The closed upper-circle zero section lies in that source by the same `E` inverse laws. On its entire source, `P (z,0) = δ z` and `P p ∈ S ↔ p ∈ stationaryModel`. Compactness supplies a positive closed-thickening radius contained in this actual open source.

No radial chart is reselected. The only reuse is the existing `inverseBoundaryChart` and the already established proof pattern pinned in `SUPPLIER.json`; no supplier was modified or rebuilt. In particular this packet does not invoke `UpperArc.exists_chart` in the new proof.

The immediate consumer is root's original circular patched pair: its full four-dimensional corner germ already uses one selected `Er`, and this theorem now constructs the native physical stationary band with precisely that `Er`. Thus the germ is consumed without assuming it survives a second choice.

The existing hypotheses on `D` remain hypotheses of this local producer. This packet does not construct the full original `BoundaryData`, its moving source patch, an embedded Whitney disk, DET, actual handle cancellation, or the original Poincaré theorem. Those require their own original-input producers and assembly.
