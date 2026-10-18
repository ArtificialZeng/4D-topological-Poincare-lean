# Actual circle–complex cylinder half-space coordinates

**FINAL author PASS**, one frozen complete source with official Lean 4.35.0, empty diagnostics and zero warnings, all **21** public declarations using only `Classical.choice`, `Quot.sound`, and `propext`. The actual recursive closure contains **4,957** import-header sources; all **4,994** tracked source/configuration records are unchanged before/after. No forbidden proof tokens or unresolved imports. Source SHA-256: `2ea2abc8499147c6cd9d0636bf41173f8492f0c966386925d31637785596ee5d`. Independent review is separate.

## Exact proved interface

Namespace `Poincare4D.PeriodicCylinderHalfSpace`; `Base := AddCircle (1:ℝ)`, the normalized periodic circle; `Spatial := ((ℝ×ℝ)×ℝ)`.

`exists_cylinder_halfSpace_chart δ hδ z w` applies to **any** positive real radius, **any** circle coordinate `z`, and **any** `w:sphere(0:ℂ)δ`. It constructs a genuine `OpenPartialHomeomorph (Base×ℂ) Spatial` such that `(z,w)` is in its source and maps to zero, and for **every** `p` in that source,

`norm p.2 ≤ δ ↔ 0 ≤ (e p).1.2`.

The radius is supplied as an arbitrary positive number; this theorem does not choose a new radius, shrink an actual tube, or compare different choices of a public radius.

## Actual coordinates and whole-source proof

The circle coordinate is the actual translated angular window

`z + (AddCircle.homeomorphCircle one_ne_zero).symm(exp(i*a))`,

where `a∈(-π,π)`. It is an open embedding by the proved native phase window, the actual circle homeomorphism, and translation. At `a=0`, the value is precisely `z`; no based-loop or positive-real assumption is needed.

The normal coordinate reuses the proved `CutSeamCornerFlat.radialMap`:

`w = (δ−κ) • exp(i*(c+θ))`, with `κ<δ` and `θ∈(-π,π)`.

Thus the normal radius is strictly positive. The norm formula is genuinely `δ−κ`, making the closed-disk predicate equivalent to `κ≥0`. The two actual open maps on the shared source `(AngleWindow×Iio δ)×AngleWindow` are the circle–normal product parameterization and the real flat coordinate `((a,κ),θ)`. `OpenCoordinateComparison.comparison` produces the actual open partial chart. Its source is exactly the first map's range, and its pointwise map is the second one.

The entire source member predicate is proved by reconstructing a shared-source parameter from this range membership. This is not a statement only at transverse zero or along a selected radial line. The center uses zero in all three local coordinates; `PlumbingCorner.exists_radiusWindow_center` places **every** complex boundary-circle parameter at such a center. Consequently the statement covers all normal phases, including any points formerly lying on a principal-argument cut.

The chart excludes normal zero in its source, as appropriate for a neighborhood of a positive-radius cylinder boundary. It does not claim to be a global angular chart on the whole circle.

## Reproduction

```sh
python3 research/periodic_cylinder_halfspace/verify.py
```

The checker clears stale own objects, rebuilds the full source into `objects/`, scans all public declarations, and performs all 21 `#print axioms` queries. It uses normal canonical/library objects, with no alternative replacement of `ExplicitPeriodicTube` in the import path. Commands, environment, source log, public audit, hashes, and final JSON are under `evidence/`; `source-freeze.json` and `read-source-hashes.json` fix the proof and the actual coordinate APIs read.

## Remaining actual consumer and scope

The separate candidate `research/periodic_tube_side_halfspace/PeriodicTubeSideHalfSpace.lean` is **not yet compiled**. It awaits normal canonical publication of the independently proved strengthened `ExplicitPeriodicTube.normalNeighborhood`, `ambientTube`, and `ambientTube_restrict` contract, plus this helper. No raw replacement overlay has been used. Its intended tube member predicate is to be derived from actual ambient-extension injectivity and its exact complete closed-disk restriction, not added as a premise.

This completed source is the genuine local cylinder parameter model. It does not yet claim an actual BoundarySpace or S3 tube-side chart, an off-cut boundary homeomorphism, global bicollar, ambient standardness, framing, or completion of the four-dimensional theorem. No canonical/reference/configuration source or delivered archive was edited.
