# Actual original H3 protected finite self-pairs

Author base `d13fbfca8356eb81f4a8ae184aed2ac65568fcd3`. The exact immersed lens and frozen target are pinned at `87e808a45d`. The original whole-selected-sheet contact is pinned at `34239ac779`.

## Frozen target

`original_protected_finite_self_holds` proves `OriginalProtectedFiniteSelfTarget C h` for the supplied `ImmersedLensRead C D' H W d V`. It calls `nativeWhitneyInteriorSelfTransTarget_holds` on that same `d` and its embedded open frontier neighborhood `V`, in `(T.Nsmooth i 7).charts` and its manifold instance. The perturbed map `β` is smooth and has rank two on the literal complex-coordinate preimage of the closed polynomial lens. At every actual off-diagonal self-pair, the two tangent ranges in the common ambient tangent space are disjoint and their sum is the whole space. The ordered self-pair set and its physical image are finite, and the actual pair swap is a fixed-point-free involution.

The native supplier takes the closure `K` of an open neighborhood of the compact frontier with compact closure inside `V`. The entire frontier is in `interior K`. On `K`, the returned map agrees with the exact original immersion in the same coordinates, hence with the original pasted map `H`. Both full selected-sphere incidence tests transfer there by equality. The image of `K ∩ interior lens` avoids both selected sphere ranges. The diameter and upper traces keep the exact original marked arcs, with the ascending parameter still reversed.

The returned support `J` is compact and lies in the complex-coordinate preimage of the lens interior minus the preimage of `K`. The native homotopy from `d ∘ planeCoordinates` to `β` stays in the same ambient interior. Its fixed-source equation holds on the entire complement of the permitted region, including `K` and the frontier.

## Open buffers and pair coverage

`original_protected_collar_open_buffer` applies to the same `K`, support and map witnesses. The open set `V ∩ planeCoordinates.symm ⁻¹' Jᶜ` contains all of `K). On this open set the final map equals the original pasted map and is embedded, and both original whole-sheet incidence tests hold. At each homotopy time `interior K` is an open fixed neighborhood of the entire frontier. This distinguishes the final map's open agreement around all of `K` from the all-time fixed neighborhood guaranteed directly by the relative homotopy.

The upstream cover derives protected injectivity because every closed-lens source point outside the permitted open region belongs to `K`. The pair cover then orients an actual coincidence so its moving endpoint lies in the permitted region. The other endpoint can lie in the protected collar. `exists_local_relative_buffers` obtains one common native chart at the coincident value containing both endpoint projections of the pair buffer. The bump has compact support in the permitted region, equals one at the oriented moving endpoint, and equals zero at the other endpoint throughout the pair buffer. `exists_finite_transverse_master_parameter` passes these chart and bump conditions to `rankTransverseStepTarget_holds`, preserving transversality in the prior compact regions and obtaining it on each new pair region. The uniform separation scale and the union of the residual with the pair cores cover every final off-diagonal coincidence. The checked dependency chain runs through these actual producers. The separate `lens_self_pair_has_movable_endpoint` proves that any final distinct self-pair has a parameter in the permitted lens-interior region.

Triple-point control, mixed intersections with the selected sheets away from the protected collar, the prescribed framing obstruction, and an embedded Whitney disk remain separate obligations.

## Verification

All three local modules compiled with official Lean 4.35.0 under 240 s, 8 GiB, and 8M heartbeats. The audit took 16.8 s and peaked at 5,321,277,440 bytes. It checked the literal frozen target, the native producer's exact target, the direct solver chain, four owned declarations, and 63,622 reachable constants including recursor rules. The kernel axioms are `propext`, `Classical.choice`, and `Quot.sound`. The inherited Init runtime implementations are outside the kernel closure.

The source binding matched 86 pinned input modules and three local builds to their sources, receipts and resolved objects, and checked 12,588 import resolutions. [Verification manifest](VERIFICATION.json) · [Exact types and audit log](build/H3OriginalProtectedFiniteSelfAudit-001.log) · [Audit receipt](build/H3OriginalProtectedFiniteSelfAudit-001.json)
