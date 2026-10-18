# Actual half-disk BoundaryData: independent proof review

FINAL PASS, official Lean 4.35.0. All three complete new sources were read,
including their private helpers, and freshly compiled into reviewer-owned
objects with zero diagnostics. All eight public declarations (including
definitions) were queried; their axiom union is exactly `propext`,
`Classical.choice`, and `Quot.sound`. All 20 explicitly tracked source,
cached direct-object, configuration, and evidence hashes remain unchanged.
No author source, configuration, or old boundary source was edited.

Evidence: `evidence/verification.json`. Reproduction: `verify.py`.

| Reviewed source | Public declarations | SHA256 |
| --- | --- | --- |
| `HalfDiskCollarDomain.lean` | 2 | `044f1126739657d10f2289f8af1f2f39302b882bb5c2f1690fc221de60629417` |
| `MovingSourcePatch.lean` | 5 | `230f90c72bd3079396db353f2f8586cdc80ac6b07992daaf1b00fb99573a0a82` |
| `ActualHalfDiskBoundaryData.lean` | 1 | `b70dea93c786bffb91a33558e6b5097e3cc507350143046da3cbf532fec3325a` |

## 1. The complete base domain and its outer continuations

The new geometric `halfBoundary` is proved equivalent to the union of both
actual parameterized boundary zero sections. The rational upper-circle
parameter is explicitly inverted; the endpoints are included. Compactness
is then proved from closedness and the unit closed ball.

The fixed collar base is selected using the actual open band union and the
original open neighborhood `J`, not merely postulated. The tube lemma gives
one product normal margin. The separate compact defect argument proves that
`Base η \ B` lies in the strict half-disk for every sufficiently small
positive `η`. Its compact bad set includes both the outward rim and the
negative-imaginary strip; the positive minimum of
`max (‖z‖ - 1) (-z.im)` excludes them. The proof also handles an empty bad set.
Thus no outside-half-disk avoidance assumption has been silently added.
The full `fixedArc` and extended real `movingArc` of `Base η` lie in `B`.

## 2. The actual whole moving patch

The model patch has free real coordinates 0 and 2; coordinates 1 and 3 are
proved zero. `patchHomeomorph` explicitly identifies it with the open plane
rectangle `re² < (1+η)²`, `|im| < η`, including a continuous inverse and both
inverse identities. It is not a one-dimensional real-axis parameterization.

The uniform shrinking lemma handles parameters beyond `[-1,1]` by comparing
with the nearest endpoint and bounding the complex norm by the sum of its
coordinate errors. It constructs one threshold ensuring simultaneously:
membership in the genuine moving chart target, the open shared real interval,
and the physical moving **band** `Uₘ`. The last condition is stronger than
membership in the union of both bands and is the condition used by the
moving-plane formula.

The actual patch is `j y = b.symm ⟨y₀,y₂⟩`. Its open embedding is proved by
composition through the chart target subtype and the genuine restricted
inverse chart; no global homeomorphism property of the total `b.symm` is
assumed. All source membership, coordinate, inverse-value, and band formulas
hold on the entire patch, including its short extended-end portions.

## 3. Every BoundaryData field and its actual consumption

The final proof calls `exists_actual_boundary_band_map` on the raw stationary
surface and source/germ data. It takes one positive minimum of the separately
constructed collar-domain and source-patch thresholds.

The data's disk is exactly the **original continuous `d` restricted to
`Base η`**; the conclusion exposes this equality pointwise. It does not replace
the disk interior by the smooth boundary extension `σ`. The collar is the
actual existing band map restricted by the proved full product containment.
At zero it equals `d` because the entire collar base lies in `J`, where
`d = σ`. Equality just on the boundary curve would not have sufficed; the
source uses the stated open-neighborhood agreement.

The collar's stationary field is the existing band equation for the entire
`range f`, for every complex normal parameter in the selected ball. It is not
an equation only for zero normal values or a stationary source patch.
Outside the collar base the actual base point has both strict inequalities
`‖z‖ < 1` and `0 < z.im`; the supplied whole-source clean-interior condition
therefore proves the interior field for the same original disk.

For the moving field, the source explicitly reads the model point as
`((y₀ : ℂ),(y₂ : ℂ))`, proves it lies in `Uₘ` and has zero imaginary normal
coordinate, applies the complete moving-plane equation, and uses the shared
curve equality at the selected parameter in the open `Jb`. The original
moving map is then recovered through the actual source-chart formula.

All fields of `D : BoundaryData (range f) g` are supplied by these constructions.
The final term is explicitly `D.exists_move`. The returned global continuous
move therefore has its compact support, initial map, time-one stabilization,
and exact final stationary-intersection equation from that same constructed
data; this is not only a theorem returning an unused structure.

## Scope and remaining geometric inputs

The input retains actual smooth boundary parametrizations, both clean tangent
conditions, the two corner covector inequalities, a stationary source chart
and its complete central fibers, stationary closed-map exclusion, an actual
moving source chart containing the whole axis segment, both open shared-curve
intervals, and a continuous disk clean in its strict interior. No desired
collar, neighborhood stationary equation, or open moving patch is an input.
No hidden contradiction or defect was found in this contract or its proof.

The terminal operation is a continuous weak Whitney move, not a regular
homotopy or an ambient isotopy. It removes the moving source's intersections
inside this patch and retains the old intersections outside it exactly; it
does not itself account for extra remote moving preimages or construct these
raw boundary data from every original Whitney pair. It is not a complete disk
embedding theorem or full original Lemma 3.1.

The supplied legacy environment order is preserved. The review explicitly
resolved `RelativeSmoothGerm` to the old boundary-realization module, not the
homonymous Mathlib foundation candidate. The author consumer directory was
removed from the import search path and replaced by the fresh reviewer
objects. The old boundary dependency tree and normal Mathlib/reference caches
were reused in the recorded explicit scope; the review does not claim a fresh
rebuild or hash audit of the entire old 22-source tree or its full closure.
