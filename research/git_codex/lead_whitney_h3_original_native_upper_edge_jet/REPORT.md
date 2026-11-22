# Original H3 native upper edge and four-patch collar

The work uses author base `d13fbfca8356eb81f4a8ae184aed2ac65568fcd3`, the accepted corner pair and lower edge jet at `ee5ceda732`, the original middle tubes at `f9f61cf385`, and the interior filling at `8dadf7041f`.

## Upper seam

`ascending_tube_disk_read` converts the original ascending tube's full-sheet read to the selected closed disk read required by the native edge-jet theorem. The conversion is on the actual tube target inside the ascending room. It uses the original room capture and the tube extension's agreement on the selected disk. The resulting read uses the literal tube and chart from `F.ascending`.

`upper_edge_jet_from_original_tube` takes the same `CornerPair` and `OriginalTubes`. The parameter on the actual ascending puncture chart is `C.ascending.curve (1-t)`. The native disk-side branch uses the upper corner parameter as longitudinal, with `nativeStripCoords true (t,h) = (h,t-h)` in the corner seam read. The pinned jet theorem supplies the nonzero normal field, both pure end windows, and full off-axis equality on the actual open overlaps. `upper_patch_open_overlaps` proves openness and gives the two points at upper times `3η/4` and `1-3η/4`.

The upper chart is the involution `(t,h) ↦ (t,t(1-t)-h)`. Its derivative sends `(v₁,v₂)` to `(v₁,(1-2t)v₁-v₂)`. In the physical lens, the upper inward vector is `(0,-1)`. The second component of the tube inverse applied to the physical collar has derivative `ν(t) ≠ 0` in that direction throughout the native jet window. The normal component uses the same ascending sheet tangent kernel as the original tube.

## Exact collar and filling read

`four_patches_from_original_edge_jets` pastes the two literal old real-square maps and the supplied lower and upper strips on the original lens. It uses the physical circle's once-only read to prove that the two arc traces meet exactly at the two identified ends. The common width is `min (min r_lower r_upper) (η/8)`. Both `OriginalPairEdgeJetRead` records retain their pure windows at that width. The resulting map is smooth of rank two on the patch union and has an embedded frontier collar with a compact closed buffer.

`four_patch_agrees_with_chosen_filling` compares that map with a caller's fixed interiorization pointwise on the full frontier. `four_patch_collar_with_original_interior_filling` supplies the two tubes, the four-patch collar, and the pinned interiorization of the caller's chosen filling. The interiorization and its homotopy retain the original filling on the same open frontier neighborhood. The diameter and upper reads are the original marked arcs, including the upper reversal.

The endpoint `ActualCorner` data and both original whole-disk `DiskAdmission` hypotheses remain explicit. Embedding is proved on the frontier collar and its compact buffer. An embedded Whitney disk and the comparison with the prescribed Whitney framing remain separate obligations.

## Verification

The six local modules compiled with official Lean 4.35.0 under the 240 s, 8 GiB and 8M heartbeat limits. The audit completed in 221.7 s and peaked at 5,356,732,416 bytes. Its four entry theorems use exactly `propext`, `Classical.choice` and `Quot.sound`. The full type-and-body check passed for 36 owned proof declarations and 64,071 reachable constants, with the inherited six core runtime exemptions recorded in the log. The upper chart build emitted tactic-style lint diagnostics.

The source binding matched 59 pinned input modules and all six local source snapshots to their receipts and resolved objects. It checked 12,569 import resolutions for source-provider conflicts. [Verification manifest](VERIFICATION.json) · [Exact types and closure audit](build/H3NativeUpperAudit-001.log) · [Audit receipt](build/H3NativeUpperAudit-001.json)
