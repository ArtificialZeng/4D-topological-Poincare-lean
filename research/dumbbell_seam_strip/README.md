# Uniform actual strip across a whole joining circle

This batch supplies one real piece of the global dumbbell bicollar construction. It does **not** assert that a collar of the complete boundary has been assembled.

The three frozen sources contain 53 public declarations:

| Source | Public declarations | Actual content |
| --- | ---: | --- |
| `UnifiedSeamMap.lean` | 27 | One literal center-independent seam formula, actual local inverses, and one open embedded neighborhood of the entire original closed attaching disk, with the complete joining-union membership predicate. |
| `SeamAnnulusCoordinates.lean` | 16 | Full unit-circle polar coordinates and a single actual annular partial homeomorphism containing the entire joining circle. It preserves the literal map formula and the common transverse coordinate for both branches. |
| `UniformSeamStrip.lean` | 10 | A uniform positive width and an actual closed embedding of a closed annulus times a closed transverse interval. Whole-image union membership is exactly nonnegative time, and ambient frontier membership is exactly zero time; the strictly open product maps openly into S3. |

The namespace is `Poincare4D.DumbbellSeamStrip`. Dependencies are only canonical modules and the two preceding sources of this batch; there is no raw dependency overlay.

## Coordinates and exact compatibility

The first source defines one actual map on the open radial source:

`F(s,u,v) = CocoreSphereChart.chart (slope(gamma(s,u)), (r/L) * exp(i*(pi/2 + phaseShift(s,u) + v)))`.

At `(1/2, Re w, Im w)` its value is exactly the original `sphereCocore (tubeCutDisk w)` for every point of the whole original closed normal disk. The existing local charts are restrictions of this same `F`. Injectivity of the original closed disk and its actual local inverses, together with compactness, yield a single open embedded neighborhood. The whole joining union on that neighborhood is exactly `s >= 1/2 OR norm(u+iv) <= delta`.

The corner variables are `a = (1/2-s)/2`, `kappa = delta-norm w`, and the whole unit-circle phase of `w`. The existing flattening is

`(a,kappa) -> (a+kappa, max(-a,kappa))`.

`flatten_translate` proves the complete equality: `(a,kappa) -> (a-h,kappa+h)` keeps the first flat coordinate fixed and increases the second by exactly `h`. This is one coordinate identity for both branches, not an assumed equality of independent collars. The annular chart retains the actual `F` formula on its whole source.

## Consumer endpoints

- `exists_disk_neighborhood` gives the actual open embedding around the complete original closed disk, with the whole union predicate.
- `exists_disk_chart` gives an ambient open partial homeomorphism on the original three real parameters, including complete source-level identification with `F`.
- `exists_annular_chart` gives one circle-valued annular chart containing every phase of the original joining circle, preserving both whole-source membership and the actual formula.
- `exists_uniform_annular_chart` derives a common positive width for both closed real directions around the compact phase circle.
- `exists_closed_seam_strip` returns the actual closed strip, its closed embedding, its exact chart formula, the whole-image union and frontier criteria, exact original joining-circle marking, and the open embedding on the open product.

The radius and both signs are the original canonical ones. No replacement attaching disk, assumed local flatness, prescribed collar, or assumed global injectivity is supplied.

## Verification and remaining scope

`source-freeze.json` locks all three proof hashes. `verify.py` performs complete fresh source compilation, all 53 public axiom queries, forbidden-token and unresolved-import checks, and recursive actual import-header source/configuration/checker hashes before and after. The terminal result is `evidence/verification.json`.

The annular strip is uniform and global around one complete seam circle, for either seam index. Matching it to collars on the complete remaining foot-boundary and tube-side pieces, then proving a single globally injective strip on the whole marked S2, remains a separate obligation. No ambient standardness, Kirby framing, or final original theorem is asserted.
