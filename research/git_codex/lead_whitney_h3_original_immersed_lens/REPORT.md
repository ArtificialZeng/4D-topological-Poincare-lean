# Actual original H3 immersed lens

Author base `d13fbfca8356eb81f4a8ae184aed2ac65568fcd3`. The four-patch collar is pinned at `2331bce9eb`, the whole-selected-sheet contact at `34239ac779`, and the interior filling at `8dadf7041f`.

## Native immersion and contact

`immerse_same_contact_collar` applies the literal `nativeWhitneyCollarToImmersionTarget_holds` to the caller's actual `D'`, open room `W`, and pasted map `H` in `T.N i 7`. All manifold hypotheses and derivatives use `(T.Nsmooth i 7).charts` and its smooth-manifold instance. The returned ambient map is smooth on the plane, takes values in the ambient interior, and has injective derivative at every point of the closed polynomial lens. It agrees pointwise with `H` on the returned open neighborhood `V ⊆ W`, which contains the whole frontier and on which the map is an embedding.

For each point of `V`, the immersed map belongs to the whole selected descending sphere exactly on the horizontal axis and to the whole selected ascending sphere exactly on the upper parabola. On `V ∩ lens`, union contact is equivalent to frontier membership. The image of `V ∩ interior lens` is disjoint from the two whole selected sphere ranges. These statements use the retained pointwise equality. The exact marked traces are `B.d C.pair.k (C.pair.dArc t)` and `B.a C.pair.j (C.pair.aArc (unitInterval.symm t))`, including both vertices. The native homotopy starts at the same `D'`, stays in the ambient interior, and fixes the entire frontier.

`immersed_lens_from_four_patches` installs the accepted contact theorem for a supplied `CornerPair`, `OriginalTubes`, pasted map, and interiorized filling. The downstream `OriginalRawMiddleImmersedLensTarget` keeps the native closed lens in its real plane. `original_complex_lens_read` supplies the linear ambient complex-coordinate read of the same domain and both marked traces.

`original_rawMiddle_immersed_lens` takes the original endpoint `ActualCorner` data through the supplied `CornerPair`, the whole-arc ascending radius condition at `Q.rooms.ra`, and the two `DiskAdmission` hypotheses at the original radii. It returns the original four-patch map, its interiorized filling, the exact contact neighborhood, the immersion and its retained collar, and the concatenated homotopy from the caller's marked filling. The concatenation fixes the whole frontier. Its native immersion leg has the ambient-interior conclusion. The `ClosedDisk` homeomorphism occurs only in the input filling certificate.

## Frozen next obligation

`OriginalProtectedFiniteSelfTarget` freezes the relative finite self-pair step on the very same immersed lens. It asks for a compact protected source collar inside `V`, both full selected-sheet reads on that collar, the exact marked arcs, compact perturbation support inside the lens interior away from the protected collar, complementary tangent ranges at actual self-pairs, finite self-pairs and finite double-point images, and a relative ambient-interior homotopy. The next producer to specialize is `nativeWhitneyInteriorSelfTransTarget_holds`. The self-pair perturbation, mixed intersections, prescribed obstruction and embedded Whitney disk remain separate obligations.

## Verification

All five source modules compiled with official Lean 4.35.0 under the 240 s, 8 GiB and 8M heartbeat limits. The audit ran for 21.0 s and peaked at 5,355,634,688 bytes. It checked the exact supplier target, direct proof uses, 45 owned declarations, and 65,436 reachable constants including recursor rules. The only kernel axioms are `propext`, `Classical.choice`, and `Quot.sound`. The inherited Init runtime overrides are recorded separately and their implementations are outside the kernel closure.

The source binding matched 71 pinned input modules and five local builds to their sources, receipts, and resolved objects, with 12,583 checked import resolutions. [Verification manifest](VERIFICATION.json) · [Exact types and audit log](build/H3OriginalImmersedLensAudit-001.log) · [Audit receipt](build/H3OriginalImmersedLensAudit-001.json)
