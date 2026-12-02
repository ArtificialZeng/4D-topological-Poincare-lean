# Original H3 corner charts for the native lens

Author base `d13fbfca8356eb81f4a8ae184aed2ac65568fcd3`. The middle room and tube packet is pinned at `f9f61cf38508e53032bbe9b28e99f32ab3d4977c`.

## Exact output

- `actual_native_corner` gives the supplier's `OriginalPairCornerData` on a genuine smaller polydisk for either given `ActualCorner`. If the old corner map is `c` and the real-plane coordinates are `E`, the read is `x ↦ (E ((c.symm x).2), E ((c.symm x).1))`. The inverse is `(a,d) ↦ c (E.symm d, E.symm a)`. The exact open source and target are respectively the old image and the swapped linear image of the same restricted polydisk.
- The two full-sheet axes come from `ActualCorner.selected_sheets`. The ascending axis is also exactly the selected closed disk image on the retained room. Compact exclusion uses the complement of the open disk in the original ascending sphere and injectivity of that same embedded sphere. The disk radius is shared with the middle room.
- `signed_corner_edges` uses the full real germs on both sides of zero. The old source reads evaluate the exact nonlinear source curves in their original puncture charts. The ascending global boundary parameter is reversed, so the outward parameters on the original descending and ascending arcs are `(t,1-t)` at the first hit and `(1-t,t)` at the second hit. The native real-axis derivatives are both `E 1 ≠ 0` on the retained interval. The full complex source reads are those of the supplied `ActualCorner` and retain the original rotated endpoint velocities. The new corner map evaluates pointwise as `(s,t) ↦ c (s,t)` on its entire real square.
- `original_native_corner_pair` first restricts the two corners, then takes `η = min (1/64) (min r₀ r₁ / 8)` and trims at `δ = η/4`. Its radius inputs can be any two original disks containing their respective arcs on the unit interval. `original_native_corner_pair_exists` chooses such radii by compactness. `native_lens_boundary_read` identifies the two boundary reads pointwise with the diameter and upper-edge formulas in `originalLensFillingTarget` at `f01b048d777371688243ed88bfceca4e7e6ed2b0`.
- `lower_edge_jet_from_original_tube` consumes an actual `OriginalTubes` value with `lower < δ` and `1-δ < upper`. It invokes the pinned `nativeWhitneyOriginalPairEdgeJetTarget_holds` on the actual descending tube. The constructed strip carries `OriginalPairEdgeJetRead` and agrees with each original corner map after the seam read on the corresponding open overlap. These are equalities of the constructed strip with the old full corner maps on open sets. `original_native_lens_lower_edge` supplies both middle tubes and the lower jet from the two whole-disk admissions.

## Remaining inputs and work

The exact endpoint `ActualCorner` maps are inputs. Their original same-level smooth sheet germs and complementary derivatives are the endpoint admissions from the preceding corner construction. Building the middle tubes requires the two `DiskAdmission` hypotheses for smoothness, rank and interiority on their actual puncture disks. The upper edge jet, whole collar, and comparison with the prescribed Whitney framing remain separate. The same lens interiorization is in its separately assigned scope.

## Official verification

All seven local modules compiled using the official Lean 4.35.0 binary with the inherited 240 s, 8 GiB and 8M heartbeat limits. The full audit completed in 225.7 s and peaked at 5,351,178,240 bytes. It prints the exact types of the seven entry theorems and the literal output structures. Each entry theorem has precisely `propext`, `Classical.choice` and `Quot.sound`. The declaration audit covered 111 owned declarations and 63,992 reachable constants, checking types and bodies. Its only compiler implementation exemptions are the six inherited core entries printed in the audit log.

The source and object verifier bound 46 input modules to their Git and receipt evidence, matched the seven local objects to their source snapshots, and checked 12,552 import resolutions for conflicting objects. The canonical cell-boundary transport uses the historical successful `CanonicalCellSphere` source receipt and the audited object hash in the `7d69231c31` sphere-puncture manifest. The corner data and edge jet suppliers are bound to their own official receipts and first resolved Lean objects.

See [verification manifest](VERIFICATION.json), [exact types and dependency audit](build/H3NativeLensSafety-001.log), and [audit receipt](build/H3NativeLensSafety-001.json).

The proof packet and its verification are on disk in this exclusive scope. Author work on this packet is complete.
