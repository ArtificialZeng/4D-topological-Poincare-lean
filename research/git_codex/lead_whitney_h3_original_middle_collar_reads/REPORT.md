# Original H3 middle-collar overlap

Status on 2026-11-19. Author compiled, source binding verified, and ready for integration and independent source review.

## Lean result

- `Poincare4D.H3.OriginalMiddleEdge.convex_physical_seam` in `source/H3MiddleCollarConvexCore.lean` constructs a genuine overlap strip in one selected physical sheet tube. It takes two actual smooth maps on an open source band with image in the tube target, identical reads along the original central arc, and inward derivatives positive under the same real normal probe. The derivatives may differ.
- `Poincare4D.H3.OriginalMiddleEdge.original_middle_convex_strips` in `source/H3OriginalMiddleCollarReads.lean` applies the construction to the original selected `Tubes.d_read` and `Tubes.a_read` on `B.d k` and `B.a j` from the same `BPairCertificate`. It takes the previously chosen lens parameterization `χ`, original disk map `D`, original extension `F`, and the chosen interior-adjusted `F'` whose values are fixed on the frontier. It proves the exact pointwise reads of that `F'` on the whole diameter and upper edge. The upper read uses the original reversed ascending parameterization.

## Proof and scope

The seam is the actual coordinate interpolation of the two input maps through the selected tube inverse. The cutoff depends only on the tangential parameter, so the transverse derivative is the convex combination of the two actual derivatives. Continuity and compactness give one narrower open band with positive transverse derivative around the entire compact overlap. The native physical seam theorem supplies an embedding and injective manifold derivative for this exact blend. On the band, the inverse chart reads the blend, the physical strip meets the complete original sheet exactly on its axis, and the probe of the normal component is strictly increasing with the sign of the source normal coordinate. The output agrees pointwise with each supplied physical map on its entire pure-cutoff region.

The geometric input still needed for a whole lens collar is to place actual corner and middle maps in each common native tube on an open overlap and choose a common positive derivative direction there. Axis agreement only gives the central value. The overlap input records the additional smoothness, chart admission and transverse sign. Each neighboring seam needs its cutoff identically pure on the actual open pasting regions so that the resulting maps agree pointwise there. The selected common probe is a transverse test in the tube. The prescribed Whitney framing and its obstruction, global embedded Whitney disk, DET and the final theorem remain separate proof obligations.

## Build and audit

Lean 4.35.0, with per-module bounds 240 s, 8 GiB peak RSS, and 8,000,000 heartbeats. The four final builds returned exit 0 with zero warnings.

| Final source-bound receipt | Elapsed | Peak RSS |
|---|---:|---:|
| `build/H3MiddleCollarConvexRaw-002.json` | 15.34 s | 4.65 GiB |
| `build/H3MiddleCollarConvexCore-002.json` | 9.87 s | 4.69 GiB |
| `build/H3OriginalMiddleCollarReads-002.json` | 7.07 s | 4.65 GiB |
| `build/H3MiddleCollarConvexAudit-002.json` | 12.42 s | 4.97 GiB |

The audit verifies both exact theorem types and their direct use of the native physical seam, the two selected original chart reads, and the retained original lens half-edge formulas. It traversed 34 owned declarations and an actual dependency closure of 61,947. Kernel axioms were `propext`, `Classical.choice`, and `Quot.sound`. The audit found no owned unsafe or partial replacement, admitted result or extra axiom. The reported Lean Init runtime overrides are outside the kernel dependency closure.

`VERIFICATION.json` binds four final builds and all eight immediate source suppliers to their recorded sources, object files, resolved imports and receipts. Raw and Core attempt 001 retain their diagnostics. The earlier successful pair and audit receipts precede the explicit `F'` specialization. The 002 receipts are final.
