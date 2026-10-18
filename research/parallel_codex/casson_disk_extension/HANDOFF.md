# Actual enlarged compression disk in the same S3

This batch constructs an entire larger closed disk, rather than only an added annulus. All points lie in the SAME `S3 = Metric.sphere (0 : StandardKirbyReference.E4) 1` and retain the SAME old `GeneratorFiniteSpanningDisk.finiteSpanningDisk sign` and fixed cancellation coordinates. The three proof sources are frozen in `source-freeze.json`. No old proof, cache, configuration, or canonical/reference file is changed.

## Actual construction and exact formulas

Namespace: `Poincare4D.CassonDiskExtension`. Write `r0 = GlobalSelfPlumbing.normalRadius`, `T = Round7FiniteOuterDiskRead.finiteOuter sign`, and `phase(z) = GeneratorOutsideSurface.surfacePhase (sign 0) (GeneratorOutsideSurface.outerBase z)`. Here `z` has norm 3, and every annulus time `t` is in the WHOLE closed interval `[0,1]`.

* `negativeAnnulus sign (z,t) = T(z, (−t*r0/8) • phase(z))`. Its entire closed source is embedded. The actual whole closed-torus disk read proves its intersection with the ENTIRE old disk is exactly `t=0`; `disk_eq_negativeAnnulus_iff` additionally recovers the complete original old-disk parameter `(1/3) • z`. Thus injectivity of the glued larger disk does not rely on injectivity of either piece alone.
* `ExpandedDisk = closedBall (0 : Plane) (33/32)` is a literal larger Euclidean D2. `expandedDisk sign` is a continuous map made using a finite closed cover. On `norm d ≤ 1` it is precisely the old disk. On `norm d ≥ 1` it is the negative annulus with direction `(3/norm d) • d` and time `32*(norm d−1)`. Both expressions agree on the entire common circle.
* `oldInclusion d` keeps the original complex value. `expandedDisk_old sign d` fixes EVERY original parameter, including the original edge. `old_base_inside` proves its norm is strictly below `33/32`, so the old closed base is inside the enlarged base's interior. `isClosedEmbedding_expandedDisk` proves injectivity in all four inner/outer cases and uses compact-to-Hausdorff for a genuine closed embedding. `range_expandedDisk` is the exact union of the entire old disk and entire negative annulus.
* `annulusBase (z,t)` has complex value `((1+t/32)/3) • z`. `expandedDisk_annulus` gives its exact negative-annulus value. This includes the new outer boundary at `t=1` and the old seam at `t=0`.
* `oldAnnulusBase (z,t)` has complex value `((1−t/4)/3) • z`. `finiteSpanningDisk_oldAnnulus` gives the exact old positive annulus value `T(z,t • (r0 • phase(z)))`. This is proved through the old `diskPlane_originalPieces` and the ACTUAL recognized compression homeomorphism, rather than treating an arbitrary intrinsic boundary-circle map as radial on the disk. It retains all closed annulus parameters.

All these maps keep the old `smallRadius (FiniteSingleCancellation.tubeRadius sign)` in the compression model. The added negative annulus uses the original retained outer torus and its original normal coordinate; there is no shrink or replacement of the attaching tube.

## Complete set equations and actual edge charts

`finiteOuter_mem_expandedDisk_iff` reads the ENTIRE original CLOSED solid torus, including its full normal-disk edge:

```
T(z,w) ∈ range (expandedDisk sign)
  ↔ ∃ s : Icc (−1/8 : R) 1, w = s • (r0 • phase(z)).
```

The forward proof uses the exact union and full torus injectivity; the reverse proof constructs either the old positive annulus or the added negative annulus. This is not merely a containment or a center-circle statement.

In the original A7 outer chart, `outerChart_expandedDisk_iff` proves throughout its actual open source that disk membership is exactly `y[2]=0 ∧ −r0/8 ≤ y[1]`. The chart source bounds in the original construction supply the upper bound on the signed coefficient; this does not assert one outer chart contains the whole solid torus.

`old_seam_plane_chart` restricts that genuine ambient S3 chart to the open inequality `−r0/8 < y[1]`. It contains every original seam point and makes ENTIRE enlarged-disk membership exactly `y[2]=0` on its full source. `new_boundary_halfplane_chart` uses the SAME original chart followed by translation by `(0,r0/8,0)`. It contains every new outer edge point, gives its boundary coordinate zero, and proves membership exactly `y[2]=0 ∧ 0≤y[1]` throughout its full source. No local-flatness, desired neighborhood, whole-image equation, or chart existence is supplied as a hypothesis.

## Scope and next consumer

This proves the actual whole enlarged embedded D2, its pointwise old-disk preservation, full retained-torus intersection, and the edge/seam chart equations needed by a subsequent normal-neighborhood construction. The old disk's boundary is now internal in the enlarged base. It avoids the invalid claim that a free-boundary closed D2 times an open interval is itself an ambient open neighborhood in a boundaryless S3.

This batch does NOT construct a coherent global normal product, a global bicollar, a standard unknot comparison, an ambient homeomorphism of the full original retained solid torus to a standard marking, corrected zero framing, disk embedding theorem, or the original Poincare result. The old `every_disk_point_flat` plane/half-plane chart cover is not silently identified with any stronger native collar predicate or intrinsic boundary trace theorem. No generic collaring theorem is invoked here.

## Verification and provenance

`verify.py` compiles all THREE complete new sources in dependency order into an EMPTY `evidence/objects`, excluding the development `objects` directory and every same-module fallback. It queries every public declaration (13 + 11 + 5 = 29), including abbreviations and maps; all 19 private helpers are included in the full-source compilation and inventory. Axioms are required to be a subset of `propext`, `Classical.choice`, `Quot.sound` (some elementary definitions require fewer).

The selected old research objects are accepted independent A7/A6/old39 objects and the exact frozen old12 prerequisite aliases. The actual recursive import resolver, selected cache provenance, neighboring loader/build artifact hashes, source/configuration/toolchain hashes, and before/after equality are recorded. The environment also contains accepted WholeCover/Port peer directories for future consumers, but this proof batch does not import those modules and does not count unused directories as dependencies. No old library was rebuilt. This is the author's integration gate; independent review of these THREE new sources is separate.

## Final frozen author result

Official Lean **4.35.0**, fresh session **31353**, completed with exit **0**. All THREE full source logs are empty, zero warnings, and all **29** public queries use only the three standard logical axioms (with exact per-declaration lists in the evidence). All **19** private helpers are included in the freshly compiled whole sources. Actual closure: **6292** source headers including Init; **6289** selected reused old objects, including **47** accepted independent research objects and **12** inherited exact frozen prerequisites. All **70147** tracked actual source/cache-artifact/configuration/toolchain/control hashes are unchanged. No new-source author/development object fallback was used.

Frozen source SHA256:

* `NegativeOuterAnnulus.lean`: `efbb88eab54618c94b322939d3434336bfa6645a969407378337dcf30b04dda3`.
* `ExpandedDisk.lean`: `f629b8c92cd372c0a828decc8fb698a61d1060391ab6db78f4fd23036601ed26`.
* `ExpandedDiskBoundaryCharts.lean`: `c65f7bf01009d50e4ab46588b021281f43b93e4f3e79fc06ea438a564fada009`.

`evidence/verification.json`, `inventory.json`, `cache-reuse.json`, `resolved-header-sources.json`, `hashes-before.json`, `hashes-after.json`, and `AxiomAudit.lean/log` provide the detailed machine record. This reports author PASS, not self independent review. Sources remain frozen pending root's independent review.
