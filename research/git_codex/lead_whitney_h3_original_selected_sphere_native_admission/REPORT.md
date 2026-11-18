# Native admission of the original selected spheres

Author base `d13fbfca8356eb81f4a8ae184aed2ac65568fcd3`. The mixed consumer is the integrated `2771a773c54d3dc8c4b110a013dfc6fbb6b57f0e`. All statements concern the fixed original `B : BSystem T i` and the indicated original handle indices.

## Full-sphere interiority

The literal `B.a_eq` factors the ascending sphere through the old middle level, `T.N i 1`, and `T.N i 7`, without any source change. The literal `B.d_eq` uses the same inclusions with the restriction of `B.casson.map 1` to `T.N i 1` inserted. That restriction uses `B.casson_level 1`. The inclusions use `T.Nfirst` and the actual `T.Nnested` fields.

At every original sphere source point, `Relative23.ascending_core` and `descending_core` identify the corresponding sphere value with the center of an actual embedded normal tube. Restricting the tube to the open unit disk gives a continuous injection of a boundaryless four-manifold into the actual half-space charted level. Euclidean invariance of domain, applied in the source and target extended charts, places the core point in the native manifold interior. The same argument maps interior points of `N i 1` into the interior of `N i 7` under the literal inclusion, and shows that the restricted Casson endpoint preserves the interior of `N i 1`. This proves the entire interiority conjunct of `SelectedSphereAdmission` without an interior nesting premise.

## Smoothness actually available

`SmoothFourPiece.inclusion_smooth` gives the ambient `W U` smooth read of the inclusion from `N i 1`. The frozen data supplies no chart compatibility for the relative lift with target the chosen `N i 7` atlas. Each `DiskAdmission` does give smooth germs of the actual sheet at the preimages of its closed disc, and smoothness on the literal open stereographic disc. The native transition is the forward chart, with the exact inverse relation on its source.

`Relative23` records continuous sphere and tube maps with topological embedding certificates. `B.casson.map 1` is the fixed ambient homeomorphism. Its restriction to the first level has no supplied smooth germs along the descending sphere. The separately supplied R2 oriented atlas uses its own maps and ambient atlas. A same-map identification and a native smooth chart comparison would be needed to use it here. The H2 export's smooth realization concerns its final map and does not through the frozen `BlueprintCore` identify the charted lift of these exact marked sphere maps. No new Casson endpoint, sphere map, or BSystem was chosen.

The direct remaining input is smooth native germs at every source point of `B.a j` and `B.d k`. The factorized sufficient input names the original handle-sphere germs, the middle-to-first chart comparisons along the images of both original spheres, the fixed Casson time-one germs along the descending sphere, and the first-to-seventh chart comparisons on both literal output images. Either supplies the missing part of `SelectedSphereAdmission` and invokes the integrated mixed theorem.

## Compact contact window

The no-triple read supplies an open protected buffer with exact full-sheet contact. The compact residual lens is the complement of this buffer in the closed lens and lies in the lens interior. The initial sheet preimages of its image are compact. Any open source windows containing those preimages give one explicit open target constraint by subtracting the two compact images of the source-window complements. For a map fixed on the whole buffer and satisfying that target constraint on the compact residual, every interior mixed incidence lies over the specified source windows. This permits a future local solver to use native disk charts if they cover these preimages. The integrated solver currently requires full-source smoothness and the packet uses that theorem directly for its mixed conclusions.

## Verification

Official Lean 4.35.0 passed the four proof modules and the audit under the 240-second, 8 GiB, and 8-million-heartbeat guards. The longest successful final run took 48.77 seconds, and the largest peak RSS was 5.00 GiB. The safety audit checked 51 owned declarations and 72,057 constants in the transitive kernel closure. The axiom set is exactly `propext`, `Classical.choice`, and `Quot.sound`. The audit checks the literal handle, sheet and mixed solver providers, and verifies that alternate Init runtime implementations occur only in compiler metadata outside the kernel closure. See [the audit receipt](build/H3SelectedSphereAudit-003.json).

The binding verifier passed 13 pinned inputs, five local source/object pairs, and 12,600 import resolutions. The inputs include the integrated `2771a773c5` proof and audit, the frozen H3 and handle definitions, the original native disk admission, and the stable library's source and Lake trace for invariance of domain. See [VERIFICATION.json](VERIFICATION.json).
