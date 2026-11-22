# Exact signs of the original lower Whitney seams

The proof keeps the selected original descending sphere, puncture chart, pair, two corner records, and pasted map throughout.

## Result

`Poincare4D.H3.OriginalNativeLens.original_pasted_lower_seam_sign` consumes the actual `FourPatchCollar Q Tubes H` and the two original lower-end reads of the tangent and quotient packet integrated at `7aa8d2d4ed`. On each nonempty open pure lower seam it proves that the same H equals the same physical corner as a germ. In the normal quotient of H, the class of the literal `originalNativeCornerColumn` equals a real scalar times the previously proved nonzero class of the same lower horizontal quarter turn. The scalar is computed in the actual inverse tube chart at the original marked arc parameter. It is strictly positive at corner zero and strictly negative at corner one.

The proof uses the exact nonlinear transition `χd.e ∘ N.descSource.chart = sourceMap`. At a real local time `s`, its first derivative column is the middle-arc velocity at the corresponding original time, with the exact reversal sign. Its imaginary column is the fixed quarter turn of the endpoint velocity. On the whole admitted interval `[0,4η]`, the actual ambient corner derivative along its first complex axis is injective. The chain rule with the literal original sheet read then forces the nonlinear source derivative to be injective there. Its determinant is continuous and begins at the positive squared endpoint speed. The intermediate value theorem gives positivity on the whole interval. Both pure windows lie within it, so the proof retains their full existing width and parameters.

The required descending admission is differentiability on the original chosen disk. The full descending trace lies in that open disk by a geometric radius bound supplied by `original_corner_pair_with_both_literal_disks`, which retains both bounds from the existing original constructor. The terminal formula works for caller-fixed `Q`, `Tubes` and `H` under this actual admission and bound. The upper sign comparison, the ambient orientation link for the original intersection labels, the prescribed full boundary section, and its winding correction remain subsequent proof obligations.

## Build and audit

Lean 4.35.0 with per-module caps of 240 seconds, 8 GiB peak RSS, and 8,000,000 heartbeats. All five final builds returned exit 0 with zero warnings.

| Final receipt | Elapsed | Peak RSS |
|---|---:|---:|
| `build/H3LowerSourceTransition-001.json` | 17.72 s | 4.68 GiB |
| `build/H3LowerCornerColumn-001.json` | 16.98 s | 4.70 GiB |
| `build/H3ActualLowerAxis-001.json` | 17.65 s | 4.67 GiB |
| `build/H3OriginalLowerSeamSign-001.json` | 22.41 s | 4.74 GiB |
| `build/H3OriginalLowerSeamAudit-001.json` | 25.92 s | 4.98 GiB |

The audit checks the exact terminal theorem type, the upstream geometric declarations and their direct use, and all 22 owned declarations and 63,189 kernel dependencies. The only kernel axioms are `propext`, `Classical.choice`, and `Quot.sound`. The listed runtime overrides belong to Lean Init and lie outside the kernel closure. `VERIFICATION.json` binds the five final builds and thirteen upstream suppliers to their recorded sources, objects, and resolved imports.
