# Original signed Whitehead core annular crossings

For each original signed tube, project its normal-zero curve to the annulus by `(θ, z) ↦ (θ, Re z + Im z/2)` in the unmirrored normal coordinate. For `b = true`, first conjugate the complex coordinate in this projection only. The physical depth is always the original `Im z`.

Put `r* = 15/128 + spanCap(1/2)`. There are exactly two multiple points, `(r*, 1/8)` and `(r*, -1/8)` modulo the angular period. For `u = 1` or `u = -1`, the full capsule-edge fiber of `(r*, u/8)` is `(r*, u)` and `(r*+2π, u/2)`. The exact native tube phases are `annularStraightPhase u r*` and `annularHookPhase (u π/6)`. The respective physical depths are `(if b then -u else u)/4` and `0`. The strict original increasing phase order is straight `+`, hook `+`, hook `−`, straight `−`.

- `original_annular_edge_eq_iff` proves the exhaustive equality criterion directly from `spanEdge` and the actual function `WI`. One-period collisions force the right cap and a straight side. Equal real angles force equal source heights.
- `original_annular_core_double_points` transfers that classification to `signedTubeParam₀` at normal zero using its original pointwise marking and injectivity.
- `original_annular_core_exact_cross_fiber` and `original_annular_core_exact_cross_depths` give both literal source phases and the physical over/under depths for each mirror. `original_annular_cross_preimage_order` places those phases between the original walls.
- `original_annular_real_cross_derivatives` proves the derivatives of the actual projected curve in a common real angular lift and the displayed local affine reparametrizations. The straight tangent is `(1, 0)`, and the hook tangent is `(-spanD sin w, cos w/4)` at `w = u π/6`. Their determinant is `cos w/4 > 0` in those local parametrizations.

## Verification

Five source-bound Lean 4.35.0 author compilations finished with exit 0 and zero warnings. The official limits were 240 seconds, 8 GiB, and 8,000,000 heartbeats. The final audit checked eight exact target types, eight actual supplier declaration uses, all 83 owned declarations, and 29,328 dependency declarations. The closure uses `propext`, `Classical.choice`, and `Quot.sound`.

| Module | Time | Peak RSS | Live RSS samples |
| --- | ---: | ---: | ---: |
| `ActualWhiteheadAnnularProjection` | 8.82s | 3.69 GiB | 81 |
| `ActualWhiteheadAnnularCore` | 5.47s | 3.66 GiB | 51 |
| `ActualWhiteheadAnnularBranches` | 6.16s | 3.69 GiB | 57 |
| `ActualWhiteheadAnnularMarkedCrossings` | 6.59s | 3.67 GiB | 61 |
| `ActualWhiteheadAnnularAudit` | 9.86s | 4.02 GiB | 91 |

The [verification record](VERIFICATION.json) pins the author source receipts for `ActualWhiteheadLiftedClasp` at `541b17ae78` and `DesignDatum` at `e64e7886a7`. The legacy chart sources `WhiteheadSpanningDisk`, `WhiteheadTube` and `ActualBoundaryPsi` are pinned at `6ec4caa309`, `aa2e4042b3` and `850a67dc0d` with the established R3 object selection at `d70cd3e83e`. The verification script checks source snapshots, effective object digests, and direct compiler bindings in the bounded author environment. Independent source review and independent compilation remain open.

The crossings supply the native diagram data for a marked tangle calculation. The group calculation still needs a geometric decomposition of the actual exterior and a peripheral comparison with its actual based torus maps. The original outer-meridian infinite-order result and Casson shrinking remain open in Lean.
