# Actual outer split-cut marked product

## Result

`Poincare4D.ActualBoundaryPsi.TargetWindowOuterCut.outerCutProduct s : (leftLiftEdge × unitInterval) ≃ₜ realOuterCut s`.

The source is the literal original half-band lift edge `Re w = 0`; the target is the literal original positive-quadrant cell cut `Re q = 0` on the outer B-radius component `1 + grooveRadius ≤ archBRadius`. The only input is the original Boolean side `s`. No desired boundary homeomorphism, disk certificate, product existence or image conclusion is an input.

All four required laws are proved for the same homeomorphism:

- `outerCutProduct_floor`: the original `(floorSurfHomeo (xor s true)).symm (quarterMap w)`.
- `outerCutProduct_ceiling`: the original `windowR s (floorSurfHomeo ...).symm (rhoSurf s (quarterMap w))`.
- `outerCutProduct_outer`: at the literal source point `w = -I/40`, the whole line is `(thF' + t/2, 8*I)`.
- `outerCutProduct_central`: at the literal source point `w = -I/2`, the whole line equals the original `axisEdge s 0 t`.

The first actual terminal success was reported immediately to the marked-cell consumer. Negative-side and time-reversed shared cuts must be derived from this one selected product, rather than independently chosen extensions.

## Construction and semantic correspondence

1. Prove the exact original cut membership equivalent to `θ ∈ windowInterval`, `g(θ) ≤ y ≤ 8`, with `q = i*y`, where `g(θ) = sqrt(max((1+r)^2 - max(128*(2π+θB-θ),0)^2,0))`. The A-outside condition is proved automatically from this outer B component.
2. Construct explicit graph coordinates and a genuine rectangle homeomorphism. This alone is not claimed to satisfy the boundary markings.
3. Prove the entire original left floor edge is a homeomorphism onto the physical interval `[0,8]`, using the original page chart.
4. Prove the entire original rho-ceiling edge is an embedded arc onto exactly the curved/top-flat ceiling boundary. This uses the original mirror/swap formula, both directions of the original positive-real outer floor branch image, and literal band parameter formulas.
5. Prove the graph floor splits exactly at `axisBOuter`. In normalized rectangle coordinates the original ceiling has the precise L-shaped image `x=1 ∨ (y=0 ∧ centralFraction≤x)`; the central endpoint lies in the interior of the geometric rectangle bottom, and is not mistaken for its geometric corner.
6. Supply all four original corner equations, then construct and prove bijective the actual four-edge boundary map. Explicit separation into left, top, lower-short and remaining ceiling portions proves injectivity; each actual image supplies surjectivity.
7. Apply the existing differential-geometry sphere extension in the sup-norm real plane. The square-to-ball and boundary-to-sphere maps are explicitly constructed affine maps, and `extend_boundary` proves the extension keeps the prescribed map. Conjugating back gives the actual product and the four laws above.

## Sources and attribution

The local marked-product contract is the current actual Casson target-window consumer, with original coordinates unchanged. The mathematical extension mechanism is the standard sphere radial extension already proved in `DifferentialGeometry.Topology.Homeomorph.SphereExtension`; this work does not reprove or assume a new Schoenflies theorem. Existing Claude chart sources and Codex quarter image commit `7ec9a582a5113a9e1a7d2c2fd5f41c92e4a07ba0` are read-only inputs. DeepSeek DS161 (`ae342af0c6aaaa945efc1687e96881528c98a0cc`) supplies the actual inner-circle-to-outer-floor mark; DS162 (`994796beade38db6b86762ed3e5cd2451c9f102d`) supplies original corner values. Their files and worktrees were not edited or rebuilt.

## Verification

Twelve mathematical modules compiled successfully on official Lean 4.35.0, with all final primary logs empty and source-before/source-after bindings checked. One final all-owned gate `Audit-001` includes generated and private declarations, rejects owned axioms, unsafe, partial and implementedBy declarations, and allows only transitive `propext`, `Classical.choice`, `Quot.sound`. Twenty-two explicit `#print axioms` calls and the exact final five terminal types are printed. See REPORT.json for declaration counts, exact final receipt paths and source hashes. Earlier failed receipts remain as history; their provisional compiler errors are not accepted proof evidence.

## Scope

This closes the actual 2D outer split-cut product and all four original markings. It does not claim the inner split cut, full 3D marked product Φ, global ψ, arbitrary Casson standardness, DET, proper five-dimensional product, or original Poincare theorem. No global percentage has been changed.
